-- Prove2me | solution 1 for PrimeGap186.trialJLambdaH_signed_lower_enclosure
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T11:10:31.990481+00:00
-- url     : https://prove2.me/submissions/9291d0f5-0469-4ba7-893f-30464c74e86c

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace PrimeGap186
namespace CapGrid

private theorem finiteProductLaw (μ : ℤ → Measure (FiniteMeasure ℝ)) :
    IsFiniteMeasure (Measure.infinitePi μ) := by
  by_cases h : ∀ i, IsProbabilityMeasure (μ i)
  · let : ∀ i, IsProbabilityMeasure (μ i) := h
    infer_instance
  · rw [Measure.infinitePi, dif_neg h]
    infer_instance

theorem finiteLaw : IsFiniteMeasure trialPhysicalMeasure := by
  let := finiteProductLaw (fun k : ℤ => finitePoissonLaw (cappedDyadicIntensity (trialLargestCap : ℝ) k))
  unfold trialPhysicalMeasure fragmentLaw
  constructor
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

attribute [local instance] finiteLaw

theorem finiteIntegral {α β : Type} [MeasurableSpace α] [Fintype β]
    (μ : Measure α) [IsFiniteMeasure μ] (q : α → β)
    (hq : ∀ b, MeasurableSet {x | q x = b}) (F : β → ℝ) :
    (∫ x, F (q x) ∂μ) = ∑ b, (μ {x | q x = b}).toReal * F b := by
  classical
  have he : (fun x => F (q x)) =
      fun x => ∑ b, Set.indicator {y | q y = b} (fun _ => F b) x := by
    funext x
    simp [Set.indicator]
  rw [he, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro b _
    rw [integral_indicator (hq b), setIntegral_const, smul_eq_mul]
    rfl
  · exact fun b _ => (integrable_const _).indicator (hq b)

theorem productIntegral {α β : Type} [MeasurableSpace α] [Fintype β] {n : ℕ}
    (μ : Measure α) [IsFiniteMeasure μ] (q : α → β)
    (hq : ∀ b, MeasurableSet {x | q x = b}) (F : (Fin n → β) → ℝ) :
    (∫ X : Fin n → α, F (q ∘ X) ∂Measure.pi (fun _ : Fin n => μ)) =
      ∑ b : Fin n → β, (∏ i, (μ {x | q x = b i}).toReal) * F b := by
  classical
  have box (b : Fin n → β) : {X : Fin n → α | q ∘ X = b} =
      Set.univ.pi (fun i => {x | q x = b i}) := by
    ext X
    simp [Set.pi, funext_iff]
  have hm (b : Fin n → β) : MeasurableSet {X : Fin n → α | q ∘ X = b} := by
    rw [box]
    exact MeasurableSet.pi (Set.to_countable _) (fun i _ => hq _)
  rw [finiteIntegral _ (fun X => q ∘ X) hm F]
  apply Finset.sum_congr rfl
  intro b _
  rw [box, Measure.pi_pi, ENNReal.toReal_prod]

abbrev Atom := FiniteMeasure ℝ
abbrev Cell := Fin 98265 × (Fin 7 → Bool)
def level : Fin 7 → ℕ := ![68225, 49152, 46580, 44781, 35265, 44976, 35419]
def cut (k : Fin 7) := (level k : ℝ) * (trialMesh : ℝ)
def code (x : Atom) : Cell := by
  classical
  exact (⟨min (trialCellIndex x) 98264, by omega⟩,
    fun k => decide ((x : Measure ℝ) (Set.Ioi (cut k)) = 0))

theorem codeMeas (b : Cell) : MeasurableSet {x | code x = b} := by
  classical
  have mass : Measurable (fun x : Atom => (x.mass : ℝ)) := by
    have e : (fun x : Atom => (x.mass : ℝ)) =
        fun x : Atom => ((x : Measure ℝ) Set.univ).toReal := by
      funext x
      rw [← FiniteMeasure.ennreal_mass]
      rfl
    rw [e]
    exact ((Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe).ennreal_toReal
  have hidx : Measurable trialCellIndex :=
    (mass.div_const (trialMesh : ℝ)).nat_floor
  have h1 : MeasurableSet {x : Atom | min (trialCellIndex x) 98264 = b.1.val} :=
    measurableSet_eq_fun (hidx.min measurable_const) measurable_const
  have h2 (k : Fin 7) : MeasurableSet {x : Atom | (code x).2 k = b.2 k} := by
    have hm : MeasurableSet {x : Atom | (x : Measure ℝ) (Set.Ioi (cut k)) = 0} :=
      measurableSet_eq_fun ((Measure.measurable_coe measurableSet_Ioi).comp
        measurable_subtype_coe) measurable_const
    cases e : b.2 k
    · simpa [code, Set.compl_ofPred] using hm.compl
    · simpa [code] using hm
  have E : {x | code x = b} =
      {x : Atom | min (trialCellIndex x) 98264 = b.1.val} ∩
        ⋂ k, {x : Atom | (code x).2 k = b.2 k} := by
    ext x
    simp only [Set.mem_ofPred, Set.mem_inter_iff, Set.mem_iInter, Prod.ext_iff,
      funext_iff, Fin.ext_iff]
    rfl
  rw [E]
  exact h1.inter (MeasurableSet.iInter h2)

def wt (b : Cell) : ℝ := (trialPhysicalMeasure {x | code x = b}).toReal
def total {n} (x : Fin n → Cell) := ∑ i, (x i).1.val
theorem clip {n} (X : Fin n → Atom) (N : ℕ) (hN : N < 98264) :
    (total (code ∘ X) ≤ N ↔ (∑ i, trialCellIndex (X i)) ≤ N) ∧
    (total (code ∘ X) ≤ N → ∀ i, (code (X i)).1.val = trialCellIndex (X i)) := by
  have aux (h : total (code ∘ X) ≤ N) (i : Fin n) :
      (code (X i)).1.val = trialCellIndex (X i) := by
    have hs : (code (X i)).1.val ≤ N :=
      (Finset.single_le_sum (f := fun j => (code (X j)).1.val)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h
    change min (trialCellIndex (X i)) 98264 ≤ N at hs
    change min (trialCellIndex (X i)) 98264 = _
    omega
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, aux⟩
  · simpa only [total, Function.comp_apply, aux h] using h
  · exact (Finset.sum_le_sum (fun i _ => min_le_left (trialCellIndex (X i)) 98264)).trans h

theorem maskCell {n} (x : Fin n → Atom) (N : ℕ) (hN : N < 98264)
    (k : ℕ → Fin 7) :
    ((∑ i, trialCellIndex (x i)) ≤ N ∧ ∀ i, (x i : Measure ℝ)
      (Set.Ioi (cut (k (∑ j, trialCellIndex (x j))))) = 0) ↔
    (total (code ∘ x) ≤ N ∧ ∀ i, (code (x i)).2 (k (total (code ∘ x))) = true) := by
  rw [← (clip x N hN).1]
  apply and_congr_right
  intro h
  have et : total (code ∘ x) = ∑ i, trialCellIndex (x i) :=
    Finset.sum_congr rfl (fun i _ => (clip x N hN).2 h i)
  rw [et]
  simp [code]

def outKey (r : ℕ) : Fin 7 := if r ≤ 89196 then 0 else if r ≤ 95598 then 1 else 2
def baseKey (r : ℕ) : Fin 7 := if r ≤ 84930 then 0 else if r ≤ 87194 then 3 else 4
def bigKey (r : ℕ) : Fin 7 := if r ≤ 85161 then 0 else if r ≤ 87249 then 5 else 6
def gate {n} (N : ℕ) (k : ℕ → Fin 7) (x : Fin n → Cell) : ℝ :=
  if total x ≤ N ∧ ∀ i, (x i).2 (k (total x)) = true then 1 else 0

theorem outerGate (x : Fin 40 → Atom) :
    trialOuterMask x = gate 98263 outKey (code ∘ x) := by
  have h := maskCell x 98263 (by decide) outKey
  have e (r : ℕ) : cut (outKey r) =
      (((if r ≤ 89196 then 68225 else if r ≤ 95598 then 49152 else 46580 : ℕ) : ℝ) * (trialMesh : ℝ)) := by
    unfold outKey
    split_ifs <;> rfl
  simp only [e] at h
  unfold trialOuterMask gate
  simp only [Function.comp_apply, h]

theorem baseGate (x : Fin 39 → Atom) :
    trialBaseMask x = gate 89524 baseKey (code ∘ x) := by
  have h := maskCell x 89524 (by decide) baseKey
  have e (r : ℕ) : cut (baseKey r) =
      (((if r ≤ 84930 then 68225 else if r ≤ 87194 then 44781 else 35265 : ℕ) : ℝ) * (trialMesh : ℝ)) := by
    unfold baseKey
    split_ifs <;> rfl
  simp only [e] at h
  unfold trialBaseMask gate
  simp only [Function.comp_apply, h]

theorem enlargedGate (x : Fin 39 → Atom) :
    trialEnlargedMask x = gate 89914 bigKey (code ∘ x) := by
  have h := maskCell x 89914 (by decide) bigKey
  have e (r : ℕ) : cut (bigKey r) =
      (((if r ≤ 85161 then 68225 else if r ≤ 87249 then 44976 else 35419 : ℕ) : ℝ) * (trialMesh : ℝ)) := by
    unfold bigKey
    split_ifs <;> rfl
  simp only [e] at h
  unfold trialEnlargedMask gate
  simp only [Function.comp_apply, h]

theorem fullGate (x : Fin 39 → Atom) :
    trialFullMask x = gate 98263 (fun _ => 0) (code ∘ x) := by
  have h := maskCell x 98263 (by decide) (fun _ => 0)
  have e : cut 0 = (trialLargestCap : ℝ) := by
    change ((68225 : ℕ) : ℝ) * (trialMesh : ℝ) = _
    norm_num [trialLargestCap]
  simp only [e] at h
  unfold trialFullMask gate
  simp only [Function.comp_apply, h]

end CapGrid
end PrimeGap186
end
open MeasureTheory
noncomputable section
namespace PrimeGap186.CapGrid
attribute [local instance] finiteLaw

def amplitude (j : Fin 40 → ℕ) : ℝ :=
  (∏ i : Fin 40, (trialProfileValue (j i) : ℝ)) *
    ∑ s : Fin 11,
      (trialRadialPolynomial s).eval₂ (Rat.castHom ℝ)
        ((((∑ i, j i : ℕ) : ℝ) + 20) * (trialMesh : ℝ) - 9 / 10) *
      angularMonomial (trialAngularSignature s) (fun i => (trialCellMidpoint (j i) : ℝ))

def step (x : Fin 40 → Cell) : ℝ :=
  gate 98263 outKey x * amplitude (fun i => (x i).1.val)

theorem step_eq (x : Fin 40 → Atom) : trialStepFunction x = step (code ∘ x) := by
  rw [trialStepFunction_eq_cellExpression, outerGate, mul_assoc]
  change gate 98263 outKey (code ∘ x) * amplitude (trialCellIndex ∘ x) = _
  unfold step
  by_cases h : total (code ∘ x) ≤ 98263
  · have eq : trialCellIndex ∘ x = fun i => ((code ∘ x) i).1.val :=
      funext (fun i => ((clip x 98263 (by decide)).2 h i).symm)
    rw [eq]
  · have hz : gate 98263 outKey (code ∘ x) = 0 := by simp [gate, h]
    rw [hz, zero_mul, zero_mul]

def marginal (i : Fin 40) (y : Fin 39 → Cell) : ℝ :=
  ∑ b : Cell, wt b * step (i.insertNth b y)

theorem marginal_eq (i : Fin 40) (y : Fin 39 → Atom) :
    trialMarginal i y = marginal i (code ∘ y) := by
  have he (z : Atom) : trialStepFunction (i.insertNth z y) =
      step (i.insertNth (code z) (code ∘ y)) := by
    rw [step_eq]
    congr 1
    funext j
    refine Fin.succAboveCases i ?_ (fun k => ?_) j
    · simp
    · simp
  unfold trialMarginal
  simp_rw [he]
  exact finiteIntegral trialPhysicalMeasure code codeMeas
    (fun b => step (i.insertNth b (code ∘ y)))

def grid (n : ℕ) (f : (Fin n → Cell) → ℝ) : ℝ :=
  ∑ b : Fin n → Cell, (∏ i, wt (b i)) * f b

theorem grid_eq {n : ℕ} (f : (Fin n → Cell) → ℝ) :
    (∫ x, f (code ∘ x) ∂Measure.pi (fun _ : Fin n => trialPhysicalMeasure)) = grid n f :=
  productIntegral trialPhysicalMeasure code codeMeas f

theorem mass_eq :
    trialIH = grid 40 (fun x => step x ^ 2) / trialPhysicalNormalizer := by
  unfold trialIH
  simp_rw [step_eq]
  rw [← grid_eq]

def jForm (mask : (Fin 39 → Cell) → ℝ) : ℝ :=
  (∑ i : Fin 40, grid 39 (fun y => mask y * marginal i y ^ 2)) / trialPhysicalNormalizer

theorem j0_eq : trialJ0 = jForm (gate 89524 baseKey) := by
  unfold trialJ0 jForm
  simp_rw [baseGate, marginal_eq, ← grid_eq]

theorem jPlus_eq : trialJPlus =
    jForm (fun y => gate 89914 bigKey y * (1 - gate 89524 baseKey y)) := by
  unfold trialJPlus jForm
  simp_rw [enlargedGate, baseGate, marginal_eq, ← grid_eq]

theorem jTail_eq : trialJTail =
    jForm (fun y => gate 98263 (fun _ => 0) y * (1 - gate 89914 bigKey y)) := by
  unfold trialJTail jForm
  simp_rw [fullGate, enlargedGate, marginal_eq, ← grid_eq]

end PrimeGap186.CapGrid
end
open MeasureTheory
noncomputable section
namespace PrimeGap186.CapGrid

abbrev Inner := Fin 39 → Cell
def lowM (l : Cell → ℝ) (i : Fin 40) (y : Inner) :=
  ∑ b, l b * step (i.insertNth b y)
def widthM (l u : Cell → ℝ) (i : Fin 40) (y : Inner) :=
  ∑ b, (u b - l b) * |step (i.insertNth b y)|
def lower (l u : Cell → ℝ) (i : Fin 40) (y : Inner) :=
  max 0 (|lowM l i y| - widthM l u i y)
def upper (l u : Cell → ℝ) (i : Fin 40) (y : Inner) :=
  |lowM l i y| + widthM l u i y

private theorem absInterval (a b e : ℝ) (h : |a - b| ≤ e) :
    max 0 (|b| - e) ≤ |a| ∧ |a| ≤ |b| + e := by
  have ha := abs_sub_abs_le_abs_sub a b
  have hb := abs_sub_abs_le_abs_sub b a
  rw [abs_sub_comm b a] at hb
  exact ⟨max_le (abs_nonneg _) (by linarith), by linarith⟩

theorem marginalInterval (l u : Cell → ℝ) (h : ∀ b, 0 ≤ l b ∧ l b ≤ wt b ∧ wt b ≤ u b)
    (i : Fin 40) (y : Inner) :
    lower l u i y ≤ |marginal i y| ∧ |marginal i y| ≤ upper l u i y := by
  apply absInterval
  unfold marginal lowM widthM
  rw [← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro b _
  rw [← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (h b).2.1)]
  exact mul_le_mul_of_nonneg_right (sub_le_sub (h b).2.2 (le_refl _)) (abs_nonneg _)

def estimate (w : Cell → ℝ) (m : Fin 40 → Inner → ℝ) (mask : Inner → ℝ) :=
  (∑ i : Fin 40, ∑ y : Inner, (∏ j, w (y j)) * (mask y * m i y ^ 2)) / trialPhysicalNormalizer

theorem estimateMono (v w : Cell → ℝ) (m n : Fin 40 → Inner → ℝ)
    (mask : Inner → ℝ) (hv : ∀ b, 0 ≤ v b ∧ v b ≤ w b)
    (hm : ∀ i y, 0 ≤ m i y ∧ m i y ≤ n i y) (hk : ∀ y, 0 ≤ mask y) :
    estimate v m mask ≤ estimate w n mask := by
  unfold estimate
  apply div_le_div_of_nonneg_right _ (by unfold trialPhysicalNormalizer; exact Even.pow_nonneg (by decide : Even 40) _)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro y _
  exact mul_le_mul (Finset.prod_le_prod (fun j _ => (hv (y j)).1) (fun j _ => (hv (y j)).2))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hm i y).1 (hm i y).2 2) (hk y))
    (mul_nonneg (hk y) (sq_nonneg _))
    (Finset.prod_nonneg (fun j _ => (hv (y j)).1.trans (hv (y j)).2))

def base : Inner → ℝ := gate 89524 baseKey
def plus : Inner → ℝ := fun y => gate 89914 bigKey y * (1 - gate 89524 baseKey y)
def tail : Inner → ℝ := fun y => gate 98263 (fun _ => 0) y * (1 - gate 89914 bigKey y)

theorem signedLower (l u : Cell → ℝ) (h : ∀ b, 0 ≤ l b ∧ l b ≤ wt b ∧ wt b ≤ u b) :
    estimate l (lower l u) base + ((2479900401 / 2500000000 : ℝ) + (-843183 / 1000000000 : ℝ)) *
      estimate l (lower l u) plus + (-843183 / 1000000000 : ℝ) * estimate u (upper l u) tail ≤
      trialJLambdaH := by
  let m := fun i y => |marginal i y|
  have e (k : Inner → ℝ) : jForm k = estimate wt m k := by
    simp only [jForm, grid, estimate, m, sq_abs]
  have low (k : Inner → ℝ) (hk : ∀ y, 0 ≤ k y) :
      estimate l (lower l u) k ≤ jForm k := by
    rw [e]
    exact estimateMono _ _ _ _ _ (fun b => ⟨(h b).1, (h b).2.1⟩)
      (fun i y => ⟨le_max_left _ _, (marginalInterval l u h i y).1⟩) hk
  have high : jForm tail ≤ estimate u (upper l u) tail := by
    rw [e]
    exact estimateMono _ _ _ _ _ (fun b => ⟨(h b).1.trans (h b).2.1, (h b).2.2⟩)
      (fun i y => ⟨abs_nonneg _, (marginalInterval l u h i y).2⟩)
      (by intro y; unfold tail gate; split_ifs <;> norm_num)
  rw [trialJLambdaH, j0_eq, jPlus_eq, jTail_eq]
  exact add_le_add (add_le_add (low base (by intro y; unfold base gate; split_ifs <;> norm_num))
    (mul_le_mul_of_nonneg_left (low plus (by intro y; unfold plus gate; split_ifs <;> norm_num))
      (by norm_num))) (mul_le_mul_of_nonpos_left high (by norm_num))
end PrimeGap186.CapGrid
end

open PrimeGap186 PrimeGap186.CapGrid
theorem solution :
    let Cell := Fin 98265 × (Fin 7 → Bool)
    let L : Fin 7 → ℕ := ![68225, 49152, 46580, 44781, 35265, 44976, 35419]
    let q : FiniteMeasure ℝ → Cell := fun x =>
      (⟨min (trialCellIndex x) 98264, by omega⟩,
       fun k => decide ((x : Measure ℝ) (Set.Ioi ((L k : ℝ) * (trialMesh : ℝ))) = 0))
    let w : Cell → ℝ := fun b => (trialPhysicalMeasure {x | q x = b}).toReal
    let mask := fun (n N : ℕ) (k : ℕ → Fin 7) (x : Fin n → Cell) =>
      let r := ∑ i, (x i).1.val
      if r ≤ N ∧ ∀ i, (x i).2 (k r) = true then (1 : ℝ) else 0
    let H := fun x : Fin 40 → Cell =>
      let j := fun i => (x i).1.val
      mask 40 98263 (fun r => if r ≤ 89196 then 0 else if r ≤ 95598 then 1 else 2) x *
      ((∏ i : Fin 40, (trialProfileValue (j i) : ℝ)) *
        ∑ s : Fin 11,
          (trialRadialPolynomial s).eval₂ (Rat.castHom ℝ)
            ((((∑ i, j i : ℕ) : ℝ) + 20) * (trialMesh : ℝ) - 9 / 10) *
          angularMonomial (trialAngularSignature s) (fun i => (trialCellMidpoint (j i) : ℝ)))
    let B := mask 39 89524 (fun r => if r ≤ 84930 then 0 else if r ≤ 87194 then 3 else 4)
    let E := mask 39 89914 (fun r => if r ≤ 85161 then 0 else if r ≤ 87249 then 5 else 6)
    let T := mask 39 98263 (fun _ => 0)
    ∀ l u : Cell → ℝ, (∀ b, 0 ≤ l b ∧ l b ≤ w b ∧ w b ≤ u b) →
      let m := fun (i : Fin 40) (y : Fin 39 → Cell) =>
        ∑ b : Cell, l b * H (i.insertNth b y)
      let err := fun (i : Fin 40) (y : Fin 39 → Cell) =>
        ∑ b : Cell, (u b - l b) * |H (i.insertNth b y)|
      let lo := fun i y => max 0 (|m i y| - err i y)
      let hi := fun i y => |m i y| + err i y
      let F := fun (v : Cell → ℝ) (f : Fin 40 → (Fin 39 → Cell) → ℝ)
          (mask' : (Fin 39 → Cell) → ℝ) =>
        (∑ i : Fin 40, ∑ y : Fin 39 → Cell, (∏ j, v (y j)) * (mask' y * f i y ^ 2)) /
          trialPhysicalNormalizer
      F l lo B + ((2479900401 / 2500000000 : ℝ) + (-843183 / 1000000000 : ℝ)) *
        F l lo (fun y => E y * (1 - B y)) +
        (-843183 / 1000000000 : ℝ) * F u hi (fun y => T y * (1 - E y)) ≤ trialJLambdaH := by
  exact signedLower
