-- Prove2me | solution 1 for PrimeGap186.trial_fragment_cutoff_normalization
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T11:58:08.167642+00:00
-- url     : https://prove2.me/submissions/4ddbaf37-219a-47aa-bf48-398557b10fe6
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_f9.hex_43.Thm_PrimeGap186_renewal_to_dickman
import Theorems.hex_6a.hex_da.Thm_PrimeGap186_trial_fragment_renewal_identity
import Theorems.hex_a9.hex_57.Thm_PrimeGap186_trial_fragment_unit_probability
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

end CapGrid
namespace MeshLaw
attribute [local instance] CapGrid.finiteLaw
abbrev A := FiniteMeasure ℝ
def below (k : ℕ) (u : ℝ) : Set A :=
  {x | (x.mass : ℝ) / (trialMesh : ℝ) < u ∧
        (x : Measure ℝ) (Set.Ioi ((k:ℝ)*(trialMesh:ℝ))) = 0}
def dist (k : ℕ) (u : ℝ) := (trialPhysicalMeasure (below k u)).toReal / (trialMesh:ℝ)
lemma pos : 0 < (trialMesh:ℝ) := by norm_num [trialMesh]
lemma ms (k : ℕ) (u : ℝ) : MeasurableSet (below k u) := by
  have mass : Measurable (fun x : A => (x.mass : ℝ)) := by
    have e : (fun x : A => (x.mass : ℝ)) =
        fun x : A => ((x : Measure ℝ) Set.univ).toReal := by
      funext x
      rw [← FiniteMeasure.ennreal_mass]
      rfl
    rw [e]
    exact ((Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe).ennreal_toReal
  exact (measurableSet_lt (mass.div_const (trialMesh:ℝ)) measurable_const).inter
    (measurableSet_eq_fun ((Measure.measurable_coe measurableSet_Ioi).comp
      measurable_subtype_coe) measurable_const)
lemma sub (k : ℕ) {a b : ℝ} (h : a ≤ b) : below k a ⊆ below k b :=
  fun _ hx => ⟨hx.1.trans_le h, hx.2⟩
lemma mono (k : ℕ) : Monotone (dist k) := by
  intro a b hab
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (sub k hab))) pos.le
lemma zero (k : ℕ) (u : ℝ) (hu : u ≤ 0) : dist k u = 0 := by
  have e : below k u = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    exact (not_lt_of_ge (le_trans hu (div_nonneg (show 0 ≤ (x.mass : ℝ) by positivity) pos.le))) hx.1
  simp [dist,e]
lemma diff (k j : ℕ) :
    (trialPhysicalMeasure {x : A | trialCellIndex x = j ∧
      (x : Measure ℝ) (Set.Ioi ((k:ℝ)*(trialMesh:ℝ))) = 0}).toReal =
    (trialMesh:ℝ) * (dist k ((j:ℝ)+1) - dist k j) := by
  have e : {x : A | trialCellIndex x = j ∧
      (x : Measure ℝ) (Set.Ioi ((k:ℝ)*(trialMesh:ℝ))) = 0} =
      below k ((j:ℝ)+1) \ below k j := by
    ext x
    simp only [Set.mem_setOf, Set.mem_sdiff, below, trialCellIndex,
      Nat.floor_eq_iff (div_nonneg (show 0 ≤ (x.mass:ℝ) by positivity) pos.le)]
    constructor
    · rintro ⟨⟨a,b⟩,c⟩
      exact ⟨⟨b,c⟩,fun h => (not_lt_of_ge a) h.1⟩
    · rintro ⟨⟨a,b⟩,h⟩
      exact ⟨⟨le_of_not_gt (fun hl => h ⟨hl,b⟩),a⟩,b⟩
  rw [e]
  unfold dist
  rw [← sub_div,  mul_div_cancel₀ _ pos.ne']
  exact measureReal_sdiff (sub k (by linarith : (j:ℝ) ≤ j+1)) (ms k _)
end MeshLaw
end PrimeGap186

end
open MeasureTheory
open scoped ENNReal
namespace PrimeGap186
namespace AutoCap
abbrev A := FiniteMeasure ℝ
def safe (c : ℝ) (x : A) :=
  (x : Measure ℝ) (Set.Ioi c) = 0 ∨ ENNReal.ofReal c < (x : Measure ℝ) Set.univ
lemma ms (c : ℝ) : MeasurableSet {x | safe c x} :=
  (measurableSet_eq_fun ((Measure.measurable_coe measurableSet_Ioi).comp
      measurable_subtype_coe) measurable_const).union
    (measurableSet_lt measurable_const ((Measure.measurable_coe MeasurableSet.univ).comp
      measurable_subtype_coe))
lemma emp (c : ℝ) (hc : 0 ≤ c) (n : ℕ) (x : Fin n → ℝ) : safe c (weightedEmpirical n x) := by
  unfold safe weightedEmpirical
  rw [FiniteMeasure.toMeasure_sum]
  simp only [Measure.coe_finsetSum, Finset.sum_apply]
  change (∑ i, ENNReal.ofReal (x i) * Measure.dirac (x i) (Set.Ioi c)) = 0 ∨
    ENNReal.ofReal c < ∑ i, ENNReal.ofReal (x i) * Measure.dirac (x i) Set.univ
  by_cases h : ∃ i, c < x i
  · right
    obtain ⟨i,hi⟩ := h
    apply lt_of_lt_of_le _ (Finset.single_le_sum (fun j _ => bot_le) (Finset.mem_univ i))
    simp [ENNReal.ofReal_lt_ofReal_iff (hc.trans_lt hi)]
    exact hi
  · left
    apply Finset.sum_eq_zero
    intro i _
    have hi : x i ∉ Set.Ioi c := fun ht => h ⟨i,ht⟩
    simp [hi]
lemma liftMap {α : Type} [MeasurableSpace α] (μ : Measure α) (f : α → A)
    (c : ℝ) (h : ∀ᵐ a ∂μ, safe c (f a)) : ∀ᵐ x ∂μ.map f, safe c x := by
  by_cases hf : AEMeasurable f μ
  · exact (ae_map_iff hf (ms c)).mpr h
  · rw [Measure.map_of_not_aemeasurable hf]
    simp
lemma fragments (c : ℝ) (w : ℤ → A) (h : ∀ i, safe c (w i)) :
    safe c (finiteFragments w) := by
  classical
  let ν := Measure.sum (fun i => (w i : Measure ℝ))
  change safe c (if h : IsFiniteMeasure ν then (⟨ν,h⟩ : FiniteMeasure ℝ) else 0)
  classical
  by_cases hh : IsFiniteMeasure ν
  · erw [dif_pos hh]
    change (Measure.sum (fun i => (w i : Measure ℝ))) (Set.Ioi c) = 0 ∨
      ENNReal.ofReal c < (Measure.sum (fun i => (w i : Measure ℝ))) Set.univ
    rw [Measure.sum_apply _ measurableSet_Ioi, Measure.sum_apply _ MeasurableSet.univ]
    by_cases hz : ∀ i, (w i : Measure ℝ) (Set.Ioi c) = 0
    · left
      simp [hz]
    · obtain ⟨i,hi⟩ := not_forall.mp hz
      exact Or.inr (((h i).resolve_left hi).trans_le (ENNReal.le_tsum i))
  · erw [dif_neg hh]
    left
    simp
lemma law (ζ c : ℝ) (hc : 0 ≤ c) : ∀ᵐ x ∂fragmentLaw ζ, safe c x := by
  apply liftMap
  let μ := fun i => finitePoissonLaw (cappedDyadicIntensity ζ i)
  change ∀ᵐ w ∂Measure.infinitePi μ, safe c (finiteFragments w)
  by_cases H : ∀ i, IsProbabilityMeasure (μ i)
  · let := H
    have hall : ∀ᵐ w ∂Measure.infinitePi μ, ∀ i, safe c (w i) := by
      apply ae_all_iff.mpr
      intro i
      have hi : ∀ᵐ x ∂μ i, safe c x := liftMap _ _ c (ae_of_all _ fun p => emp c hc _ _)
      exact (measurePreserving_eval_infinitePi μ i).quasiMeasurePreserving.ae hi
    filter_upwards [hall] with w hw using fragments c w hw
  · rw [Measure.infinitePi, dif_neg H]
    simp
end AutoCap
end PrimeGap186

open MeasureTheory PrimeGap186
namespace PrimeGap186.MeshLaw
lemma uncapped (k : ℕ) (u : ℝ) (hu : u ≤ k) :
    dist k u =
      (trialPhysicalMeasure {x : A | (x.mass : ℝ) < u * (trialMesh:ℝ)}).toReal /
        (trialMesh:ℝ) := by
  unfold dist
  suffices trialPhysicalMeasure (below k u) =
      trialPhysicalMeasure {x : A | (x.mass : ℝ) < u * (trialMesh:ℝ)} by rw [this]
  unfold trialPhysicalMeasure
  rw [Measure.smul_apply, Measure.smul_apply]
  congr 1
  apply measure_congr
  filter_upwards [AutoCap.law (trialLargestCap:ℝ) ((k:ℝ)*(trialMesh:ℝ))
    (mul_nonneg (Nat.cast_nonneg _) pos.le)] with x hx
  apply propext
  change ((x.mass:ℝ) / (trialMesh:ℝ) < u ∧ _) ↔ (x.mass:ℝ) < u * (trialMesh:ℝ)
  rw [div_lt_iff₀ pos]
  refine ⟨And.left,fun h => ⟨h,hx.resolve_right ?_⟩⟩
  have hm := h.le.trans (mul_le_mul_of_nonneg_right hu pos.le)
  rw [← FiniteMeasure.ennreal_mass]
  apply not_lt_of_ge
  simpa using ENNReal.ofReal_le_ofReal hm

lemma normalize (k : ℕ) (hk : 0 < k)
    (hp : (fragmentLaw ((k:ℝ)*(trialMesh:ℝ))
      {x : A | (x.mass:ℝ) < (k:ℝ)*(trialMesh:ℝ)}).toReal =
      Real.exp (-Real.eulerMascheroniConstant))
    (he : (trialLargestCap:ℝ) = (k:ℝ)*(trialMesh:ℝ)) :
    dist k k = k := by
  rw [uncapped k k le_rfl]
  unfold trialPhysicalMeasure
  rw [he, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, hp,
    ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (Nat.cast_nonneg k) pos.le))]
  rw [Real.exp_neg]
  have hm := pos
  have hh := Real.exp_pos Real.eulerMascheroniConstant
  field_simp
end PrimeGap186.MeshLaw

theorem solution :
    let F := fun (k : ℕ) (u : ℝ) =>
      (trialPhysicalMeasure {x : FiniteMeasure ℝ | (x.mass : ℝ) / (trialMesh : ℝ) < u ∧
        (x : Measure ℝ) (Set.Ioi ((k:ℝ)*(trialMesh:ℝ))) = 0}).toReal / (trialMesh:ℝ)
    ∀ k ∈ ({68225,49152,46580} : Finset ℕ), F k k = k := by
  intro F k hk
  let m := 68225
  have he : (trialLargestCap:ℝ) = (m:ℝ)*(trialMesh:ℝ) := by
    norm_num [m,trialLargestCap]
  have hp := trial_fragment_unit_probability
  rw [he] at hp
  have N := MeshLaw.normalize m (by unfold m; decide) hp he
  have hm : m ∈ ({68225,49152,46580} : Finset ℕ) := by simp [m]
  obtain ⟨ρ,_,hb,_,hi⟩ := renewal_to_dickman m
    (by norm_num [m]) (MeshLaw.dist m) (MeshLaw.mono m) (MeshLaw.zero m) N
    (trial_fragment_renewal_identity m hm)
  have h : (k:ℝ) ≤ m := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    exact_mod_cast (show k ≤ m by unfold m; omega)
  have hj : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have E := hi 0 k le_rfl hj
  have I : (∫ u in (0:ℝ)..(k:ℝ), ρ u) = ∫ _u in (0:ℝ)..(k:ℝ), (1:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hj]
    exact fun x hx => hb x (hx.2.trans h)
  rw [MeshLaw.zero m 0 le_rfl, sub_zero, I, intervalIntegral.integral_const] at E
  change MeshLaw.dist k k = k
  rw [MeshLaw.uncapped k k le_rfl, ← MeshLaw.uncapped m k h, E]
  simp
