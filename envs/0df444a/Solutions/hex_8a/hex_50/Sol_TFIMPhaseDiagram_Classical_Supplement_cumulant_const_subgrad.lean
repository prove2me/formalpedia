-- Prove2me | solution 1 for TFIMPhaseDiagram.Classical.Supplement.cumulant_const_subgrad
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T07:18:41.337624+00:00
-- url     : https://prove2.me/submissions/1b0a11b3-8965-4f27-a362-3db3c5e576cd

import Definitions.hex_0e.hex_33.Def_TFIMPhaseDiagram_Classical_Supplement_deviations
import Theorems.hex_59.hex_56.Thm_TFIMPhaseDiagram_Classical_prop_8
import Theorems.hex_64.hex_bb.Thm_TFIMPhaseDiagram_Classical_prop_7

set_option autoImplicit false
open MeasureTheory Filter
open scoped BigOperators ENNReal symmDiff
noncomputable section

namespace TFIMPhaseDiagram.Classical.Supplement.P26A
open TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.Supplement

lemma mem_jumpUpper (τ : PathData) (A : Finset ℕ) (t : ℝ) :
    t ∈ jumpUpper τ A ↔ ∀ k ∈ A, τ.2.2 k ≤ t := by
  simp [jumpUpper]

lemma pv_expand (τ : PathData) (t : ℝ) :
    pathValue τ t = ∑ A ∈ (Finset.range τ.1).powerset,
      (spin τ.2.1 * (-2 : ℝ) ^ A.card) * (jumpUpper τ A).indicator (fun _ => (1:ℝ)) t := by
  unfold pathValue
  set s := Finset.range τ.1
  have h1 : (-1 : ℝ) ^ (s.filter (fun k => τ.2.2 k ≤ t)).card =
      ∏ k ∈ s, ((-2) * (if τ.2.2 k ≤ t then (1:ℝ) else 0) + 1) := by
    have : ∀ k, ((-2) * (if τ.2.2 k ≤ t then (1:ℝ) else 0) + 1) = if τ.2.2 k ≤ t then -1 else 1 := by
      intro k; split_ifs <;> norm_num
    simp only [this]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [h1, Finset.prod_add, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro A hA
  rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const]
  have h2 : ∏ k ∈ A, (if τ.2.2 k ≤ t then (1:ℝ) else 0) =
      (jumpUpper τ A).indicator (fun _ => (1:ℝ)) t := by
    by_cases hall : ∀ k ∈ A, τ.2.2 k ≤ t
    · rw [Finset.prod_eq_one (fun k hk => if_pos (hall k hk)),
        Set.indicator_of_mem ((mem_jumpUpper τ A t).2 hall)]
    · push Not at hall
      obtain ⟨k, hk, hkt⟩ := hall
      rw [Finset.prod_eq_zero hk (if_neg (not_le.2 hkt)),
        Set.indicator_of_notMem (fun h => absurd ((mem_jumpUpper τ A t).1 h k hk) (not_le.2 hkt))]
  rw [h2]; ring


lemma jumpUpper_meas (τ : PathData) (A : Finset ℕ) : MeasurableSet (jumpUpper τ A) :=
  Finset.measurableSet_biInter A (fun _ _ => measurableSet_Ici)

lemma inner_const_ind (r : ℝ) (S : Set ℝ) (hs : MeasurableSet S) (hμs : circleVolume S ≠ ∞) :
    inner ℝ (constL2 r) (indicatorConstLp 2 hs hμs (1 : ℝ)) = r * circleVolume.real S := by
  rw [real_inner_comm, L2.inner_indicatorConstLp_one]
  have hc : (constL2 r : ℝ → ℝ) =ᵐ[circleVolume] fun _ => r := MemLp.coeFn_toLp _
  rw [setIntegral_congr_ae hs (hc.mono (fun x hx _ => hx))]
  rw [setIntegral_const, smul_eq_mul, mul_comm]

lemma inner_path (r : ℝ) (τ : PathData) :
    inner ℝ (constL2 r) (pathL2 τ) = r * ∫ t, pathValue τ t ∂circleVolume := by
  unfold pathL2
  rw [inner_sum]
  simp only [inner_smul_right]
  have hint : ∀ A : Finset ℕ, Integrable ((jumpUpper τ A).indicator (fun _ => (1:ℝ))) circleVolume :=
    fun A => (integrable_const (1:ℝ)).indicator (jumpUpper_meas τ A)
  rw [show (fun t => pathValue τ t) = fun t => ∑ A ∈ (Finset.range τ.1).powerset,
      (spin τ.2.1 * (-2 : ℝ) ^ A.card) * (jumpUpper τ A).indicator (fun _ => (1:ℝ)) t from
      funext (pv_expand τ)]
  rw [integral_finset_sum _ (fun A _ => (hint A).const_mul _), Finset.mul_sum]
  apply Finset.sum_congr rfl; intro A _
  rw [integral_const_mul, integral_indicator_const _ (jumpUpper_meas τ A), smul_eq_mul, mul_one]
  have := inner_const_ind r (jumpUpper τ A) (jumpUpper_meas τ A) (measure_ne_top _ _)
  erw [this]
  ring


open Topology in
lemma symm_tendsto (A : Finset ℕ) (U0 : ℕ → ℝ) :
    Tendsto (fun U : ℕ → ℝ => circleVolume ((⋂ k ∈ A, Set.Ici (U k)) ∆ (⋂ k ∈ A, Set.Ici (U0 k))))
      (𝓝 U0) (𝓝 0) := by
  rcases A.eq_empty_or_nonempty with hA | hA
  · subst hA; simp
  have hset : ∀ U : ℕ → ℝ, (⋂ k ∈ A, Set.Ici (U k)) = Set.Ici (A.sup' hA U) := by
    intro U; ext t; simp [Finset.sup'_le_iff]
  simp only [hset]
  have hbound : ∀ U : ℕ → ℝ, circleVolume (Set.Ici (A.sup' hA U) ∆ Set.Ici (A.sup' hA U0)) ≤
      ENNReal.ofReal |A.sup' hA U - A.sup' hA U0| := by
    intro U
    set a := A.sup' hA U; set a0 := A.sup' hA U0
    have hsub : Set.Ici a ∆ Set.Ici a0 ⊆ Set.Icc (min a a0) (max a a0) := by
      intro t ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [Set.mem_Ici, not_le] at h1 h2
        exact ⟨le_trans (min_le_left _ _) h1, le_trans h2.le (le_max_right _ _)⟩
      · simp only [Set.mem_Ici, not_le] at h1 h2
        exact ⟨le_trans (min_le_right _ _) h1, le_trans h2.le (le_max_left _ _)⟩
    calc circleVolume (Set.Ici a ∆ Set.Ici a0) ≤ volume (Set.Ici a ∆ Set.Ici a0) :=
          Measure.restrict_apply_le _ _
      _ ≤ volume (Set.Icc (min a a0) (max a a0)) := measure_mono hsub
      _ = ENNReal.ofReal |a - a0| := by rw [Real.volume_Icc, max_sub_min_eq_abs, abs_sub_comm]
  have hcont : Tendsto (fun U : ℕ → ℝ => A.sup' hA U) (𝓝 U0) (𝓝 (A.sup' hA U0)) := by
    have := ContinuousAt.finset_sup'_apply (s := A) (f := fun k (U : ℕ → ℝ) => U k) (x := U0) hA
      (fun k _ => (continuous_apply k).continuousAt)
    exact this
  have hlim : Tendsto (fun U : ℕ → ℝ => ENNReal.ofReal |A.sup' hA U - A.sup' hA U0|) (𝓝 U0) (𝓝 0) := by
    have h1 : Tendsto (fun U : ℕ → ℝ => |A.sup' hA U - A.sup' hA U0|) (𝓝 U0) (𝓝 0) := by
      have := (hcont.sub_const (A.sup' hA U0)).abs
      simpa using this
    simpa using (ENNReal.tendsto_ofReal h1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun U => zero_le') hbound

lemma pathL2_cont (d : ℕ) (b : Bool) : Continuous (fun U : ℕ → ℝ => pathL2 (d, b, U)) := by
  unfold pathL2
  dsimp only
  apply continuous_finsetSum _ (fun A _ => ?_)
  have hc : Continuous (fun U : ℕ → ℝ => (indicatorConstLp 2
      (Finset.measurableSet_biInter A (fun _ _ => measurableSet_Ici) : MeasurableSet (⋂ k ∈ A, Set.Ici (U k)))
      (measure_ne_top circleVolume _) (1 : ℝ) : CircleL2)) :=
    continuous_indicatorConstLp_set (μ := circleVolume) (p := 2) ENNReal.ofNat_ne_top
      (fun U0 => symm_tendsto A U0)
  exact (continuous_const (y := (spin b * (-2 : ℝ) ^ A.card))).smul hc

lemma pathL2_meas : Measurable pathL2 := by
  apply measurable_from_prod_countable_right
  intro d
  apply measurable_from_prod_countable_right
  intro b
  exact (pathL2_cont d b).measurable

end TFIMPhaseDiagram.Classical.Supplement.P26A

namespace TFIMPhaseDiagram.Classical.P26M
open TFIMPhaseDiagram.Classical Matrix
open scoped Nat

lemma localZ_eq {n : ℕ} (i : Fin n) :
    localPauli .Z i = diagonal (fun a : Bits n => if a i then (-1 : ℂ) else 1) := by
  ext a b
  simp only [localPauli, pauliString, diagonal_apply]
  by_cases hab : a = b
  · subst hab
    simp only [if_true]
    rw [Finset.prod_eq_single i]
    · simp [pauliEntry, QAlgorithms.pauliZ]
    · intro k _ hk; simp [hk, pauliEntry]
    · simp
  · rw [if_neg hab]
    obtain ⟨k, hk⟩ : ∃ k, a k ≠ b k := by
      by_contra h; push Not at h; exact hab (funext h)
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    by_cases hki : k = i
    · simp [hki, pauliEntry, QAlgorithms.pauliZ, diagonal_apply]
      subst hki; simp [hk]
    · simp [hki, pauliEntry, hk]

def flipAt {n : ℕ} (i : Fin n) (a : Bits n) : Bits n := Function.update a i (!(a i))

lemma flipAt_flipAt {n : ℕ} (i : Fin n) (a : Bits n) : flipAt i (flipAt i a) = a := by
  funext k; unfold flipAt; by_cases h : k = i
  · subst h; simp
  · simp [Function.update_of_ne h]

lemma flipAt_comm {n : ℕ} (i j : Fin n) (a : Bits n) : flipAt i (flipAt j a) = flipAt j (flipAt i a) := by
  funext k; unfold flipAt
  by_cases hi : k = i <;> by_cases hj : k = j
  · subst hi; subst hj; rfl
  · subst hi; simp [Function.update_of_ne hj, Function.update_of_ne (Ne.symm hj)]
  · subst hj; simp [Function.update_of_ne hi, Function.update_of_ne (Ne.symm hi)]
  · simp [Function.update_of_ne hi, Function.update_of_ne hj]

lemma localX_eq {n : ℕ} (i : Fin n) :
    localPauli .X i = Matrix.of (fun a b : Bits n => if b = flipAt i a then (1 : ℂ) else 0) := by
  ext a b
  simp only [localPauli, pauliString, Matrix.of_apply]
  by_cases hb : b = flipAt i a
  · rw [if_pos hb]; subst hb
    apply Finset.prod_eq_one; intro k _
    by_cases hk : k = i
    · subst hk; simp [pauliEntry, QAlgorithms.pauliX, flipAt]
    · simp [hk, pauliEntry, flipAt, Function.update_apply, Matrix.one_apply]
  · rw [if_neg hb]
    have : ∃ k, ¬ (if k = i then a k ≠ b k else a k = b k) := by
      by_contra h; push Not at h; apply hb; funext k
      have := h k
      by_cases hk : k = i
      · subst hk; simp only [if_true] at this; unfold flipAt; simp
        cases ha : a k <;> cases hb' : b k <;> simp_all
      · simp only [hk, if_false] at this; unfold flipAt; rw [Function.update_of_ne hk]; exact this.symm
    obtain ⟨k, hk⟩ := this
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    by_cases hki : k = i
    · subst hki; simp only [if_true, not_not] at hk
      simp [pauliEntry, QAlgorithms.pauliX, hk]
    · simp only [hki, if_false] at hk
      simp [hki, pauliEntry, hk]

lemma perm_mul {n : ℕ} (f g : Bits n → Bits n) :
    (Matrix.of (fun a b : Bits n => if b = f a then (1 : ℂ) else 0)) *
      (Matrix.of (fun a b : Bits n => if b = g a then (1 : ℂ) else 0)) =
      Matrix.of (fun a b : Bits n => if b = g (f a) then (1 : ℂ) else 0) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']; simp

lemma X_comm {n : ℕ} (i j : Fin n) : Commute (localPauli .X i) (localPauli .X j) := by
  unfold Commute SemiconjBy
  rw [localX_eq, localX_eq, perm_mul, perm_mul]
  simp only [flipAt_comm j i]

lemma X_sq {n : ℕ} (i : Fin n) : localPauli .X i * localPauli .X i = 1 := by
  rw [localX_eq, perm_mul]
  ext a b; simp [flipAt_flipAt, Matrix.one_apply, eq_comm]

lemma pow_inv {n : ℕ} (A : QMat n) (hA : A * A = 1) (k : ℕ) : A ^ k = if Even k then 1 else A := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    by_cases hk : Even k
    · rw [if_pos hk, if_neg (by rw [Nat.even_add_one]; exact not_not.2 hk), one_mul]
    · rw [if_neg hk, if_pos (by rw [Nat.even_add_one]; exact hk), hA]

lemma hasSum_even_cosh (t : ℝ) :
    HasSum (fun k : ℕ => if Even k then t ^ k / (k ! : ℝ) else 0) (Real.cosh t) := by
  rw [← (Function.Injective.hasSum_iff (g := fun m : ℕ => 2 * m) (fun a b h => by simpa using h) _)]
  · have e : (fun k : ℕ => if Even k then t ^ k / (k ! : ℝ) else 0) ∘ (fun m : ℕ => 2 * m) =
        fun m => t ^ (2 * m) / ((2 * m) ! : ℝ) := by
      funext m; simp
    rw [e]; exact Real.hasSum_cosh t
  · intro x hx; rw [if_neg]; rintro ⟨m, hm⟩; exact hx ⟨m, by simp only; omega⟩

lemma hasSum_odd_sinh (t : ℝ) :
    HasSum (fun k : ℕ => if Even k then 0 else t ^ k / (k ! : ℝ)) (Real.sinh t) := by
  rw [← (Function.Injective.hasSum_iff (g := fun m : ℕ => 2 * m + 1) (fun a b h => by simpa using h) _)]
  · have e : (fun k : ℕ => if Even k then 0 else t ^ k / (k ! : ℝ)) ∘ (fun m : ℕ => 2 * m + 1) =
        fun m => t ^ (2 * m + 1) / ((2 * m + 1) ! : ℝ) := by
      funext m; simp [Nat.even_add_one]
    rw [e]; exact Real.hasSum_sinh t
  · intro x hx; rw [if_pos]; by_contra h
    obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.1 h
    exact hx ⟨m, by simp only; omega⟩

lemma exp_inv {n : ℕ} (A : QMat n) (hA : A * A = 1) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • A) = ((Real.cosh t : ℝ) : ℂ) • (1 : QMat n) + ((Real.sinh t : ℝ) : ℂ) • A := by
  rw [NormedSpace.exp_eq_tsum ℂ]
  apply HasSum.tsum_eq
  have h1 := (Complex.hasSum_ofReal.2 (hasSum_even_cosh t)).smul_const (1 : QMat n)
  have h2 := (Complex.hasSum_ofReal.2 (hasSum_odd_sinh t)).smul_const A
  have e : (fun k : ℕ => ((k ! : ℂ)⁻¹) • (((t : ℂ) • A) ^ k)) = fun k =>
      ((if Even k then t ^ k / (k ! : ℝ) else 0 : ℝ) : ℂ) • (1 : QMat n) +
        ((if Even k then 0 else t ^ k / (k ! : ℝ) : ℝ) : ℂ) • A := by
    funext k
    rw [smul_pow, pow_inv A hA k, smul_smul]
    by_cases hk : Even k
    · rw [if_pos hk, if_pos hk, if_pos hk]; simp; ring
    · rw [if_neg hk, if_neg hk, if_neg hk]; simp; congr 1; ring
  rw [e]
  exact h1.add h2


instance u01_prob' : IsProbabilityMeasure TFIMPhaseDiagram.Classical.uniform01 :=
  ⟨by simp [TFIMPhaseDiagram.Classical.uniform01]⟩

lemma mass_nonneg (η : ℝ) (hη : 0 ≤ η) (p : Bool) (d : ℕ) : 0 ≤ parityMass η p d := by
  unfold parityMass
  split_ifs <;> try positivity

lemma mass_hasSum (η : ℝ) (hη : 0 ≤ η) (p : Bool) : HasSum (fun d => parityMass η p d) 1 := by
  by_cases h0 : η = 0
  · subst h0
    have : (fun d => parityMass 0 p d) = fun d => if d = (if p then 1 else 0) then 1 else 0 := by
      funext d; simp [parityMass]
    rw [this]
    convert hasSum_ite_eq (if p then 1 else 0) (1:ℝ)
  have hpos : 0 < η := lt_of_le_of_ne hη (Ne.symm h0)
  cases p
  · have hc := (Real.hasSum_cosh η).div_const (Real.cosh η)
    rw [div_self (Real.cosh_pos η).ne'] at hc
    rw [← (Function.Injective.hasSum_iff (g := fun n : ℕ => 2 * n) (fun a b h => by simpa using h) _)]
    · have e : (fun d => parityMass η false d) ∘ (fun n : ℕ => 2 * n) =
          fun i => η ^ (2 * i) / ↑(2 * i)! / Real.cosh η := by
        funext n; simp only [Function.comp, parityMass, h0, if_false, Bool.false_eq_true]
        rw [if_pos (by omega)]; field_simp
      rw [e]; exact hc
    · intro x hx
      simp only [parityMass, h0, if_false, Bool.false_eq_true]
      rw [if_neg]; intro h; exact hx ⟨x / 2, by show 2 * (x / 2) = x; omega⟩
  · have hs : 0 < Real.sinh η := Real.sinh_pos_iff.2 hpos
    have hc := (Real.hasSum_sinh η).div_const (Real.sinh η)
    rw [div_self hs.ne'] at hc
    rw [← (Function.Injective.hasSum_iff (g := fun n : ℕ => 2 * n + 1) (fun a b h => by simpa using h) _)]
    · have e : (fun d => parityMass η true d) ∘ (fun n : ℕ => 2 * n + 1) =
          fun i => η ^ (2 * i + 1) / ↑(2 * i + 1)! / Real.sinh η := by
        funext n; simp only [Function.comp, parityMass, h0, if_false, if_true]
        rw [if_pos (by omega)]; field_simp
      rw [e]; exact hc
    · intro x hx
      simp only [parityMass, h0, if_false, if_true]
      rw [if_neg]; intro h; exact hx ⟨x / 2, by show 2 * (x / 2) + 1 = x; omega⟩

lemma parityLaw_prob (η : ℝ) (hη : 0 ≤ η) (p : Bool) : IsProbabilityMeasure (parityLaw η p) := by
  constructor
  unfold parityLaw
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (mass_nonneg η hη p) (mass_hasSum η hη p).summable,
    (mass_hasSum η hη p).tsum_eq, ENNReal.ofReal_one]

instance bern_prob : IsProbabilityMeasure (finiteLaw (fun _ : Bool => (1/2 : ℝ))) := by
  constructor
  unfold finiteLaw
  simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]; norm_num

lemma pathLaw_prob (η : ℝ) (hη : 0 ≤ η) (p : Bool) : IsProbabilityMeasure (pathLaw η p) := by
  haveI := parityLaw_prob η hη p
  unfold pathLaw; infer_instance


abbrev Zs : QMat 1 := localPauli .Z 0
abbrev Xs : QMat 1 := localPauli .X 0

lemma sum_bits1 (f : Bits 1 → ℂ) : ∑ a, f a = f (fun _ => false) + f (fun _ => true) := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
  simp only [Equiv.funUnique_symm_apply]
  rw [add_comm]; rfl

lemma ZZ : Zs * Zs = 1 := by
  show localPauli .Z 0 * localPauli .Z 0 = 1
  rw [localZ_eq, diagonal_mul_diagonal]
  ext a b; simp only [diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp

lemma ZX_anti : Zs * Xs + Xs * Zs = 0 := by
  show localPauli .Z 0 * localPauli .X 0 + localPauli .X 0 * localPauli .Z 0 = 0
  rw [localZ_eq, localX_eq]
  ext a b
  simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply,
    Matrix.zero_apply]
  by_cases hb : b = flipAt 0 a
  · subst hb; simp only [if_true, mul_one, one_mul]
    simp only [flipAt, Function.update_self]
    cases a 0 <;> simp
  · simp [hb]

lemma tr_Z : Matrix.trace Zs = 0 := by
  show Matrix.trace (localPauli .Z (0 : Fin 1)) = 0
  rw [localZ_eq, trace_diagonal, sum_bits1]; simp

lemma tr_X : Matrix.trace Xs = 0 := by
  show Matrix.trace (localPauli .X (0 : Fin 1)) = 0
  rw [localX_eq]; unfold Matrix.trace; rw [sum_bits1]
  simp only [Matrix.diag, Matrix.of_apply]
  have h1 : (fun _ : Fin 1 => false) ≠ flipAt 0 (fun _ => false) := fun h => by
    have := congrFun h 0; simp [flipAt] at this
  have h2 : (fun _ : Fin 1 => true) ≠ flipAt 0 (fun _ => true) := fun h => by
    have := congrFun h 0; simp [flipAt] at this
  rw [if_neg h1, if_neg h2]; simp

lemma tr_one : Matrix.trace (1 : QMat 1) = 2 := by
  rw [Matrix.trace_one]; simp

lemma sq_AB (a b : ℂ) : (a • Zs + b • Xs) * (a • Zs + b • Xs) = (a ^ 2 + b ^ 2) • (1 : QMat 1) := by
  have e : (a • Zs + b • Xs) * (a • Zs + b • Xs) =
      (a * a) • (Zs * Zs) + (a * b) • (Zs * Xs + Xs * Zs) + (b * b) • (Xs * Xs) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
    rw [mul_comm b a]; abel
  rw [e, ZZ, ZX_anti, X_sq]
  simp only [smul_zero, add_zero]
  rw [← add_smul]; ring_nf

lemma tr_exp_A (r η : ℝ) (hη : 0 < η) :
    Matrix.trace (NormedSpace.exp ((r : ℂ) • Zs + (η : ℂ) • Xs)) =
      ((2 * Real.cosh (Real.sqrt (η ^ 2 + r ^ 2)) : ℝ) : ℂ) := by
  set R := Real.sqrt (η ^ 2 + r ^ 2)
  have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
  set A := (r : ℂ) • Zs + (η : ℂ) • Xs
  set B := ((1 / R : ℝ) : ℂ) • A
  have hB : B * B = 1 := by
    simp only [B, A]
    rw [smul_mul_smul_comm, sq_AB, smul_smul]
    have : ((1 / R : ℝ) : ℂ) * ((1 / R : ℝ) : ℂ) * ((r : ℂ) ^ 2 + (η : ℂ) ^ 2) = 1 := by
      have hR2 : R ^ 2 = η ^ 2 + r ^ 2 := Real.sq_sqrt (by positivity)
      have : ((r : ℂ) ^ 2 + (η : ℂ) ^ 2) = ((R ^ 2 : ℝ) : ℂ) := by rw [hR2]; push_cast; ring
      rw [this]; push_cast
      have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
      field_simp
    rw [this, one_smul]
  have hA : A = (R : ℂ) • B := by
    simp only [B]; rw [smul_smul]; push_cast
    rw [mul_one_div_cancel (by exact_mod_cast hR.ne'), one_smul]
  rw [hA, exp_inv B hB R, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, tr_one]
  have htB : Matrix.trace B = 0 := by
    simp only [B, A]; rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      tr_Z, tr_X]; simp
  rw [htB]; push_cast; ring

lemma tr_exp_X (η : ℝ) :
    Matrix.trace (NormedSpace.exp ((η : ℂ) • Xs)) = ((2 * Real.cosh η : ℝ) : ℂ) := by
  rw [exp_inv Xs (X_sq 0) η, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, tr_one, tr_X]
  push_cast; ring

end TFIMPhaseDiagram.Classical.P26M


namespace TFIMPhaseDiagram.Classical.P26Aux

lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have hc := Real.cosh_pos x
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc.ne'
  have e : Real.sinh / Real.cosh = Real.tanh := by
    funext y; simp [Real.tanh_eq_sinh_div_cosh]
  rw [e] at h
  have h1 : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    have := Real.cosh_sq_sub_sinh_sq x; nlinarith
  rw [h1] at h
  exact h

def gq (x : ℝ) : ℝ := Real.tanh x / x

lemma gq_strictAnti : StrictAntiOn gq (Set.Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · intro x hx
    exact (((hasDerivAt_tanh x).continuousAt).div continuousAt_id (ne_of_gt hx)).continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx0 : (0:ℝ) < x := hx
    have hd : HasDerivAt gq ((1 / Real.cosh x ^ 2 * x - Real.tanh x * 1) / x ^ 2) x :=
      (hasDerivAt_tanh x).div (hasDerivAt_id x) hx0.ne'
    rw [hd.deriv]
    apply div_neg_of_neg_of_pos _ (by positivity)
    have hc := Real.cosh_pos x
    have hs : 2 * x < Real.sinh (2 * x) := Real.self_lt_sinh_iff.2 (by linarith)
    rw [Real.sinh_two_mul] at hs
    rw [Real.tanh_eq_sinh_div_cosh]
    have : 1 / Real.cosh x ^ 2 * x - Real.sinh x / Real.cosh x * 1 =
        (x - Real.sinh x * Real.cosh x) / Real.cosh x ^ 2 := by field_simp
    rw [this]
    apply div_neg_of_neg_of_pos _ (by positivity)
    linarith

def rad (η r : ℝ) : ℝ := Real.sqrt (η ^ 2 + r ^ 2)

lemma rad_pos (η r : ℝ) (hη : 0 < η) : 0 < rad η r := Real.sqrt_pos.2 (by positivity)

lemma rad_sq (η r : ℝ) : rad η r ^ 2 = η ^ 2 + r ^ 2 := Real.sq_sqrt (by positivity)

lemma rad_ge (η r : ℝ) (hη : 0 ≤ η) : η ≤ rad η r :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg r])

lemma rad_strictMono (η b : ℝ) (hb : 0 < b) : StrictMonoOn (fun m => rad η (b * m)) (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [rad]
  apply Real.sqrt_lt_sqrt (by positivity)
  have hx0 : 0 ≤ x := hx
  have hxy' : 0 < y + x := by linarith
  nlinarith [mul_pos (mul_pos hb hb) (mul_pos (sub_pos.2 hxy) hxy')]

lemma hasDerivAt_rad (η r : ℝ) (hη : 0 < η) : HasDerivAt (rad η) (r / rad η r) r := by
  have h := (hasDerivAt_pow 2 r).const_add (η ^ 2)
  have h2 := h.sqrt (by nlinarith [sq_nonneg r, sq_pos_of_pos hη] : (0:ℝ) < η ^ 2 + r ^ 2).ne'
  have e : r / rad η r = (2:ℕ) * r ^ (2 - 1) / (2 * Real.sqrt (η ^ 2 + r ^ 2)) := by
    unfold rad; push_cast; field_simp
  rw [e]; exact h2

def phiS (b η r : ℝ) : ℝ := Real.log (Real.cosh (rad η r) / Real.cosh η) - r ^ 2 / (2 * b)

lemma hasDerivAt_phiS (b η r : ℝ) (hη : 0 < η) :
    HasDerivAt (phiS b η) (r * (Real.tanh (rad η r) / rad η r - 1 / b)) r := by
  have hR := rad_pos η r hη
  have h1 : HasDerivAt (fun r => Real.cosh (rad η r) / Real.cosh η)
      (Real.sinh (rad η r) * (r / rad η r) / Real.cosh η) r :=
    ((Real.hasDerivAt_cosh _).comp r (hasDerivAt_rad η r hη)).div_const _
  have h2 := h1.log (by positivity)
  have h3 : HasDerivAt (fun r : ℝ => r ^ 2 / (2 * b)) (2 * r / (2 * b)) r := by
    have := ((hasDerivAt_id r).pow 2).div_const (2 * b); simpa using this
  have h4 := h2.sub h3
  have e : r * (Real.tanh (rad η r) / rad η r - 1 / b) =
      Real.sinh (rad η r) * (r / rad η r) / Real.cosh η / (Real.cosh (rad η r) / Real.cosh η) -
        2 * r / (2 * b) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have := Real.cosh_pos (rad η r); have := Real.cosh_pos η
    by_cases hb : b = 0
    · subst hb; simp; field_simp
    · field_simp
  rw [e]
  exact h4


lemma gq_cont (x : ℝ) (hx : 0 < x) : ContinuousAt gq x :=
  ((hasDerivAt_tanh x).continuousAt).div continuousAt_id (ne_of_gt hx)

lemma rad_cont (η : ℝ) : Continuous (rad η) := by
  unfold rad; fun_prop

lemma rad_zero (η : ℝ) (hη : 0 ≤ η) : rad η 0 = η := by
  unfold rad; simp [Real.sqrt_sq hη]

lemma tanh_lt_one' (x : ℝ) : Real.tanh x < 1 := Real.tanh_lt_one x

theorem exists_unique_mag (b η : ℝ) (hb : 0 < b) (hη : 0 < η) (hsup : 1 < b / η * Real.tanh η) :
    ∃! m : ℝ, 0 < m ∧ m < 1 ∧ gq (rad η (b * m)) = 1 / b := by
  set F : ℝ → ℝ := fun m => gq (rad η (b * m))
  have hF0 : 1 / b < F 0 := by
    simp only [F, mul_zero, rad_zero η hη.le, gq]
    rw [div_lt_div_iff₀ hb hη]
    have : b / η * Real.tanh η * η = b * Real.tanh η := by field_simp
    nlinarith
  have hF1 : F 1 < 1 / b := by
    simp only [F, mul_one]
    have h1 : b < rad η b := by
      unfold rad
      rw [show b = Real.sqrt (b ^ 2) from (Real.sqrt_sq hb.le).symm]
      apply Real.sqrt_lt_sqrt (by positivity)
      rw [Real.sq_sqrt (by positivity)]; nlinarith
    have h2 : gq (rad η b) < gq b := gq_strictAnti (show (0:ℝ) < b from hb)
      (show (0:ℝ) < rad η b from rad_pos η b hη) h1
    have h3 : gq b < 1 / b := by
      unfold gq; exact div_lt_div_of_pos_right (tanh_lt_one' b) hb
    linarith
  have hcont : ContinuousOn F (Set.Icc 0 1) := by
    intro m hm
    have h1 : ContinuousAt (fun m : ℝ => rad η (b * m)) m :=
      ((rad_cont η).comp (continuous_const.mul continuous_id)).continuousAt
    exact (ContinuousAt.comp (f := fun m : ℝ => rad η (b * m)) (gq_cont _ (rad_pos η _ hη)) h1).continuousWithinAt
  have hanti : StrictAntiOn F (Set.Ici 0) := by
    intro x hx y hy hxy
    exact gq_strictAnti (rad_pos η _ hη) (rad_pos η _ hη) (rad_strictMono η b hb hx hy hxy)
  obtain ⟨m, hm, hFm⟩ := intermediate_value_Ioo' (zero_le_one) hcont ⟨hF1, hF0⟩
  refine ⟨m, ⟨hm.1, hm.2, hFm⟩, ?_⟩
  rintro m' ⟨h1, h2, h3⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := hanti (show (0:ℝ) ≤ m' from h1.le) (show (0:ℝ) ≤ m from hm.1.le) hlt
    have hFm' : gq (rad η (b * m)) = 1 / b := hFm
    simp only [F] at this; rw [h3, hFm'] at this; exact lt_irrefl _ this
  · have := hanti (show (0:ℝ) ≤ m from hm.1.le) (show (0:ℝ) ≤ m' from h1.le) hlt
    have hFm' : gq (rad η (b * m)) = 1 / b := hFm
    simp only [F] at this; rw [h3, hFm'] at this; exact lt_irrefl _ this


def psiF (b η t : ℝ) : ℝ := Real.log (Real.cosh t / Real.cosh η) - (t ^ 2 - η ^ 2) / (2 * b)
def GF (b t : ℝ) : ℝ := Real.tanh t - t / b

lemma phiS_eq (b η r : ℝ) : phiS b η r = psiF b η (rad η r) := by
  unfold phiS psiF; rw [rad_sq]; ring_nf

lemma hasDerivAt_psiF (b η t : ℝ) : HasDerivAt (psiF b η) (GF b t) t := by
  have h1 : HasDerivAt (fun t => Real.cosh t / Real.cosh η) (Real.sinh t / Real.cosh η) t :=
    (Real.hasDerivAt_cosh t).div_const _
  have h2 := h1.log (by have := Real.cosh_pos t; have := Real.cosh_pos η; positivity)
  have h3 : HasDerivAt (fun t : ℝ => (t ^ 2 - η ^ 2) / (2 * b)) (2 * t / (2 * b)) t := by
    have := (((hasDerivAt_pow 2 t)).sub_const (η ^ 2)).div_const (2 * b)
    simpa using this
  have h4 := h2.sub h3
  have e : GF b t = Real.sinh t / Real.cosh η / (Real.cosh t / Real.cosh η) - 2 * t / (2 * b) := by
    unfold GF; rw [Real.tanh_eq_sinh_div_cosh]
    have := Real.cosh_pos t; have := Real.cosh_pos η
    by_cases hb : b = 0
    · subst hb; simp; field_simp
    · field_simp
  rw [e]; exact h4

lemma GF_concave (b : ℝ) (hb : 0 < b) : ConcaveOn ℝ (Set.Ici 0) (GF b) := by
  have hd : ∀ t, HasDerivAt (GF b) (1 / Real.cosh t ^ 2 - 1 / b) t := by
    intro t; unfold GF
    exact (hasDerivAt_tanh t).sub ((hasDerivAt_id' t).div_const b)
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici 0)
  · exact fun t _ => (hd t).continuousAt.continuousWithinAt
  · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro s hs t ht hst
    rw [(hd s).deriv, (hd t).deriv]
    have hs0 : (0:ℝ) < s := hs
    have hc : Real.cosh s ≤ Real.cosh t := Real.cosh_le_cosh.2 (by
      rw [abs_of_pos hs0, abs_of_pos (lt_of_lt_of_le hs0 hst)]; exact hst)
    have hcs := Real.cosh_pos s
    have : 1 / Real.cosh t ^ 2 ≤ 1 / Real.cosh s ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hcs.le hc 2)
    linarith

theorem quad_gap (b η : ℝ) (hb : 0 < b) (hη : 0 < η) (hsup : 1 < b / η * Real.tanh η)
    (ms : ℝ) (hms0 : 0 < ms) (hmsG : gq (rad η (b * ms)) = 1 / b) (m : ℝ) (hm : 0 ≤ m) :
    η * (b / η * Real.tanh η - 1) / 8 * (m - ms) ^ 2 ≤ phiS b η (b * ms) - phiS b η (b * m) := by
  set Rs := rad η (b * ms)
  set R := rad η (b * m)
  have hRs0 : 0 < Rs := rad_pos η _ hη
  have hR0 : 0 < R := rad_pos η _ hη
  have hRsη : η < Rs := by
    have h1 : Rs ^ 2 = η ^ 2 + (b * ms) ^ 2 := rad_sq η _
    have : η ^ 2 < Rs ^ 2 := by rw [h1]; have := mul_pos hb hms0; nlinarith
    nlinarith
  have hRη : η ≤ R := rad_ge η _ hη.le
  have hGRs : GF b Rs = 0 := by
    unfold GF; unfold gq at hmsG
    rw [div_eq_div_iff hRs0.ne' hb.ne'] at hmsG
    field_simp; linarith
  have hGη : 0 < GF b η := by
    unfold GF
    have : b / η * Real.tanh η * η = b * Real.tanh η := by field_simp
    rw [sub_pos, div_lt_iff₀ hb]; nlinarith
  have hRsb : Rs ^ 2 ≤ b * (Rs + η) := by
    have ht : Real.tanh Rs < 1 := Real.tanh_lt_one Rs
    have hRseq : Rs = b * Real.tanh Rs := by
      have h := hGRs; unfold GF at h
      have : Rs / b = Real.tanh Rs := by linarith
      rw [div_eq_iff hb.ne'] at this; linarith
    have h1 : b * Real.tanh Rs < b * 1 := mul_lt_mul_of_pos_left ht hb
    have h2 : Rs < b := by linarith
    have h3 : Rs * Rs < b * Rs := mul_lt_mul_of_pos_right h2 hRs0
    have h4 : 0 ≤ b * η := mul_nonneg hb.le hη.le
    nlinarith
  set c0 := GF b η / (Rs - η)
  have hc0 : 0 < c0 := div_pos hGη (by linarith)
  have hconc := GF_concave b hb
  have lin_below : ∀ t, η ≤ t → t ≤ Rs → c0 * (Rs - t) ≤ GF b t := by
    intro t h1 h2
    have hd : 0 < Rs - η := by linarith
    have ha : 0 ≤ (Rs - t) / (Rs - η) := div_nonneg (by linarith) hd.le
    have hb' : 0 ≤ (t - η) / (Rs - η) := div_nonneg (by linarith) hd.le
    have hab : (Rs - t) / (Rs - η) + (t - η) / (Rs - η) = 1 := by field_simp; ring
    have := hconc.2 (show η ∈ Set.Ici (0:ℝ) from hη.le) (show Rs ∈ Set.Ici (0:ℝ) from hRs0.le) ha hb' hab
    simp only [smul_eq_mul, hGRs, mul_zero, add_zero] at this
    have e : (Rs - t) / (Rs - η) * η + (t - η) / (Rs - η) * Rs = t := by field_simp; ring
    rw [e] at this
    calc c0 * (Rs - t) = (Rs - t) / (Rs - η) * GF b η := by simp only [c0]; field_simp
      _ ≤ GF b t := this
  have lin_above : ∀ t, Rs ≤ t → GF b t ≤ -(c0 * (t - Rs)) := by
    intro t ht
    rcases eq_or_lt_of_le ht with h | h
    · rw [← h, hGRs, sub_self, mul_zero, neg_zero]
    have hd : 0 < t - η := by linarith
    have hd' : 0 < Rs - η := by linarith
    have ha : 0 ≤ (t - Rs) / (t - η) := div_nonneg (by linarith) hd.le
    have hb' : 0 ≤ (Rs - η) / (t - η) := div_nonneg (by linarith) hd.le
    have hab : (t - Rs) / (t - η) + (Rs - η) / (t - η) = 1 := by field_simp; ring
    have := hconc.2 (show η ∈ Set.Ici (0:ℝ) from hη.le) (show t ∈ Set.Ici (0:ℝ) by
      show (0:ℝ) ≤ t; linarith) ha hb' hab
    simp only [smul_eq_mul] at this
    have e : (t - Rs) / (t - η) * η + (Rs - η) / (t - η) * t = Rs := by field_simp; ring
    rw [e, hGRs] at this
    have k2 : (t - Rs) * GF b η + (Rs - η) * GF b t ≤ 0 := by
      have e2 : (t - Rs) * GF b η + (Rs - η) * GF b t =
          (t - η) * ((t - Rs) / (t - η) * GF b η + (Rs - η) / (t - η) * GF b t) := by
        field_simp
      rw [e2]; exact mul_nonpos_of_nonneg_of_nonpos hd.le this
    have e3 : -(c0 * (t - Rs)) = -(GF b η * (t - Rs)) / (Rs - η) := by
      simp only [c0]; field_simp
    rw [e3, le_div_iff₀ hd']
    linarith
  -- integrated gap for psi
  have gap_psi : c0 / 2 * (R - Rs) ^ 2 ≤ psiF b η Rs - psiF b η R := by
    set K : ℝ → ℝ := fun t => psiF b η t + c0 / 2 * (t - Rs) ^ 2
    have hK : ∀ t, HasDerivAt K (GF b t + c0 * (t - Rs)) t := by
      intro t
      have h1 := (hasDerivAt_psiF b η t).add ((((hasDerivAt_id' t).sub_const Rs).pow 2).const_mul (c0 / 2))
      have e : GF b t + c0 * (t - Rs) = GF b t + c0 / 2 * (((2:ℕ):ℝ) * (t - Rs) ^ (2 - 1) * 1) := by
        norm_num; ring
      rw [e]; exact h1
    have hKc : Continuous K := continuous_iff_continuousAt.2 (fun t => (hK t).continuousAt)
    have hKd : Differentiable ℝ K := fun t => (hK t).differentiableAt
    have hKR : K R ≤ K Rs := by
      rcases le_total R Rs with hle | hle
      · have hmono := monotoneOn_of_deriv_nonneg (convex_Icc R Rs) hKc.continuousOn
          hKd.differentiableOn (fun t ht => by
            rw [interior_Icc] at ht
            rw [(hK t).deriv]
            have := lin_below t (by linarith [ht.1]) ht.2.le
            linarith)
        exact hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      · have hanti := antitoneOn_of_deriv_nonpos (convex_Icc Rs R) hKc.continuousOn
          hKd.differentiableOn (fun t ht => by
            rw [interior_Icc] at ht
            rw [(hK t).deriv]
            have := lin_above t ht.1.le
            linarith)
        exact hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    have : K Rs = psiF b η Rs := by simp [K]
    rw [this] at hKR
    simp only [K] at hKR
    linarith
  -- distance bound
  set u := b * ms
  set x := b * m
  have hu0 : 0 < u := mul_pos hb hms0
  have hx0 : 0 ≤ x := mul_nonneg hb.le hm
  have hRsq : R ^ 2 = η ^ 2 + x ^ 2 := rad_sq η _
  have hRssq : Rs ^ 2 = η ^ 2 + u ^ 2 := rad_sq η _
  have hRle : R ≤ η + x := by
    show Real.sqrt (η ^ 2 + x ^ 2) ≤ η + x
    rw [show η + x = Real.sqrt ((η + x) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have huRs : u ≤ Rs := by
    show u ≤ Real.sqrt (η ^ 2 + u ^ 2)
    rw [show u = Real.sqrt (u ^ 2) from (Real.sqrt_sq hu0.le).symm]
    apply Real.sqrt_le_sqrt
    rw [Real.sq_sqrt (sq_nonneg u)]; nlinarith
  have hsum : 0 < R + Rs := by linarith
  have hfac : (R - Rs) * (R + Rs) = (x - u) * (x + u) := by
    have : R ^ 2 - Rs ^ 2 = x ^ 2 - u ^ 2 := by rw [hRsq, hRssq]; ring
    linear_combination this
  have hkey : u * (R + Rs) ≤ 2 * Rs * (x + u) := by
    have h1 : u * R ≤ u * (η + x) := mul_le_mul_of_nonneg_left hRle hu0.le
    have h2 : u * η ≤ u * Rs := mul_le_mul_of_nonneg_left hRsη.le hu0.le
    have h3 : u * x ≤ Rs * x := mul_le_mul_of_nonneg_right huRs hx0
    have h4 : u * Rs ≤ Rs * Rs := mul_le_mul_of_nonneg_right huRs hRs0.le
    nlinarith
  have hdist : (x - u) ^ 2 * u ^ 2 / (4 * Rs ^ 2) ≤ (R - Rs) ^ 2 := by
    have h4R : (0:ℝ) < 4 * Rs ^ 2 := by positivity
    rw [div_le_iff₀ h4R]
    have hk2 : (u * (R + Rs)) ^ 2 ≤ (2 * Rs * (x + u)) ^ 2 := pow_le_pow_left₀ (by positivity) hkey 2
    have hsq : (R - Rs) ^ 2 * (R + Rs) ^ 2 = (x - u) ^ 2 * (x + u) ^ 2 := by
      rw [← mul_pow, ← mul_pow, hfac]
    have hpos : 0 < (R + Rs) ^ 2 := by positivity
    have : (x - u) ^ 2 * u ^ 2 * (R + Rs) ^ 2 ≤ (R - Rs) ^ 2 * (4 * Rs ^ 2) * (R + Rs) ^ 2 := by
      calc (x - u) ^ 2 * u ^ 2 * (R + Rs) ^ 2 = (x - u) ^ 2 * (u * (R + Rs)) ^ 2 := by ring
        _ ≤ (x - u) ^ 2 * (2 * Rs * (x + u)) ^ 2 := mul_le_mul_of_nonneg_left hk2 (sq_nonneg _)
        _ = 4 * Rs ^ 2 * ((x - u) ^ 2 * (x + u) ^ 2) := by ring
        _ = (R - Rs) ^ 2 * (4 * Rs ^ 2) * (R + Rs) ^ 2 := by rw [← hsq]; ring
    exact le_of_mul_le_mul_right this hpos
  have hxu : (x - u) ^ 2 = b ^ 2 * (m - ms) ^ 2 := by simp only [x, u]; ring
  -- constant comparison
  have hgap : η * (b / η * Real.tanh η - 1) / 8 = b * GF b η / 8 := by
    unfold GF; field_simp
  rw [phiS_eq, phiS_eq, hgap]
  have hd' : 0 < Rs - η := by linarith
  have hconst : b * GF b η / 8 ≤ c0 / 2 * (b ^ 2 * u ^ 2 / (4 * Rs ^ 2)) := by
    have e : c0 / 2 * (b ^ 2 * u ^ 2 / (4 * Rs ^ 2)) =
        b * GF b η / 8 * (b * u ^ 2 / (Rs ^ 2 * (Rs - η))) := by
      simp only [c0]; field_simp; norm_num
    rw [e]
    apply le_mul_of_one_le_right (by positivity)
    rw [one_le_div (by positivity)]
    have hu2 : u ^ 2 = (Rs - η) * (Rs + η) := by
      rw [show (Rs - η) * (Rs + η) = Rs ^ 2 - η ^ 2 by ring, hRssq]; ring
    calc Rs ^ 2 * (Rs - η) ≤ b * (Rs + η) * (Rs - η) := mul_le_mul_of_nonneg_right hRsb hd'.le
      _ = b * u ^ 2 := by rw [hu2]; ring
  calc b * GF b η / 8 * (m - ms) ^ 2 ≤ c0 / 2 * (b ^ 2 * u ^ 2 / (4 * Rs ^ 2)) * (m - ms) ^ 2 :=
        mul_le_mul_of_nonneg_right hconst (sq_nonneg _)
    _ = c0 / 2 * ((x - u) ^ 2 * u ^ 2 / (4 * Rs ^ 2)) := by rw [hxu]; ring
    _ ≤ c0 / 2 * (R - Rs) ^ 2 := mul_le_mul_of_nonneg_left hdist (by positivity)
    _ ≤ psiF b η Rs - psiF b η R := gap_psi

end TFIMPhaseDiagram.Classical.P26Aux

namespace TFIMPhaseDiagram.Classical.Supplement.P26F
open TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.Supplement
  TFIMPhaseDiagram.Classical.Supplement.P26A TFIMPhaseDiagram.Classical.P26M
  TFIMPhaseDiagram.Classical.P26Aux MeasureTheory

lemma pauli_all_I : pauliString (fun _ : Fin 1 => Pauli.I) = 1 := by
  ext a b
  simp only [pauliString, pauliEntry, Matrix.one_apply]
  rw [Fin.prod_univ_one]
  by_cases h : a = b
  · subst h; simp
  · have : a 0 ≠ b 0 := fun e => h (funext (fun k => by rw [Subsingleton.elim k 0]; exact e))
    simp [h, this]

lemma ham_eq (r η : ℝ) : hamiltonian (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => r) (fun _ => η) =
    (r : ℂ) • Zs + (η : ℂ) • Xs := by
  unfold hamiltonian hz hx
  simp [Fin.sum_univ_one]

lemma hx_eq (η : ℝ) : hx (fun _ : Fin 1 => η) = (η : ℂ) • Xs := by
  unfold hx; simp [Fin.sum_univ_one]

lemma pathValue_joint : Measurable (fun q : PathData × ℝ => pathValue q.1 q.2) := by
  have e : (fun q : PathData × ℝ => pathValue q.1 q.2) =
      (fun r : ℕ × ((Bool × (ℕ → ℝ)) × ℝ) => spin r.2.1.1 *
        (-1 : ℝ) ^ ((Finset.range r.1).filter (fun j => r.2.1.2 j ≤ r.2.2)).card) ∘
        (MeasurableEquiv.prodAssoc : (ℕ × (Bool × (ℕ → ℝ))) × ℝ ≃ᵐ ℕ × ((Bool × (ℕ → ℝ)) × ℝ)) := by
    funext q; rfl
  rw [e]
  refine Measurable.comp ?_ MeasurableEquiv.prodAssoc.measurable
  apply measurable_from_prod_countable_right
  intro d
  simp only
  apply Measurable.mul
  · exact (measurable_of_countable (fun b : Bool => spin b)).comp (measurable_fst.comp measurable_fst)
  · apply (measurable_of_countable (fun n : ℕ => (-1 : ℝ) ^ n)).comp
    have : (fun y : (Bool × (ℕ → ℝ)) × ℝ => ((Finset.range d).filter (fun j => y.1.2 j ≤ y.2)).card) =
        fun y => ∑ j ∈ Finset.range d, (if y.1.2 j ≤ y.2 then 1 else 0) := by
      funext y; rw [Finset.card_filter]
    rw [this]
    exact Finset.measurable_sum _ (fun j _ => Measurable.ite
      (measurableSet_le ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)) measurable_snd)
      measurable_const measurable_const)

lemma pv_int_meas : Measurable (fun τ : PathData => ∫ t, pathValue τ t ∂circleVolume) := by
  have hF : StronglyMeasurable (fun q : PathData × ℝ => pathValue q.1 q.2) :=
    pathValue_joint.stronglyMeasurable
  exact (hF.integral_prod_right (ν := circleVolume)).measurable

theorem expect_eq (r η : ℝ) (hη : 0 < η) :
    ∫ τ, Real.exp (r * ∫ t, pathValue τ t ∂circleVolume) ∂pathLaw η false =
      Real.cosh (Real.sqrt (η ^ 2 + r ^ 2)) / Real.cosh η := by
  set P1 : Fin 1 → Pauli := fun _ => .I
  obtain ⟨-, -, -, -, hid, -, -⟩ := TFIMPhaseDiagram.Classical.prop_8 (n := 1) one_pos
    (0 : Matrix (Fin 1) (Fin 1) ℝ) (by simp [Matrix.IsSymm]) (fun _ => r) (fun _ => η)
    (fun _ => hη.le) P1 3 le_rfl
  have hy : yCount P1 = 0 := by simp [yCount, P1]
  have hps : ∀ σ, pathSign P1 σ = 1 := by intro σ; simp [pathSign, P1]
  have hflip : flipSet P1 = ∅ := by simp [flipSet, P1, hasFlip]
  have hxs : xSubset (∅ : Finset (Fin 1)) = 1 := by
    rw [show xSubset (∅ : Finset (Fin 1)) = pauliString (fun _ : Fin 1 => Pauli.I) by
      unfold xSubset; congr 1]
    exact pauli_all_I
  simp only [hy, pow_zero, one_mul, hps, mul_one, hflip, hxs] at hid
  rw [show pauliString P1 = 1 from pauli_all_I, one_mul] at hid
  unfold matrixExp at hid
  rw [ham_eq, tr_exp_A r η hη, hx_eq, tr_exp_X] at hid
  -- identify the integral
  haveI : IsProbabilityMeasure (pathLaw η false) := pathLaw_prob η hη.le false
  have hint : ∫ σ, Real.exp (pathPotential (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => r) σ) ∂nu (fun _ => η) P1 =
      ∫ τ, Real.exp (r * ∫ t, pathValue τ t ∂circleVolume) ∂pathLaw η false := by
    have hnu : nu (fun _ => η) P1 = Measure.pi (fun _ : Fin 1 => pathLaw η false) := by
      unfold nu; rfl
    rw [hnu]
    have hmp := measurePreserving_eval (fun _ : Fin 1 => pathLaw η false) 0
    have hpot : ∀ σ : Fin 1 → PathData, pathPotential (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => r) σ =
        r * ∫ t, pathValue (σ 0) t ∂circleVolume := by
      intro σ
      unfold pathPotential potential circleVolume
      simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, zero_add,
        Fin.sum_univ_one]
      rw [integral_Icc_eq_integral_Ico, integral_const_mul]
    simp only [hpot]
    conv_rhs => rw [← hmp.map_eq]
    rw [integral_map (measurable_pi_apply 0).aemeasurable
      (Real.measurable_exp.comp (pv_int_meas.const_mul r)).aestronglyMeasurable]
  rw [hint] at hid
  have hc : (0:ℝ) < Real.cosh η := Real.cosh_pos η
  have h2 : ((2 * Real.cosh (Real.sqrt (η ^ 2 + r ^ 2)) : ℝ) : ℂ) =
      ((2 * Real.cosh η * ∫ τ, Real.exp (r * ∫ t, pathValue τ t ∂circleVolume) ∂pathLaw η false : ℝ) : ℂ) := by
    rw [hid]; push_cast; ring
  have h3 := Complex.ofReal_injective h2
  field_simp
  linarith


lemma cumulant_const (r η : ℝ) (hη : 0 < η) :
    cumulant η (constL2 r) = Real.log (Real.cosh (Real.sqrt (η ^ 2 + r ^ 2)) / Real.cosh η) := by
  unfold cumulant nuL2
  have hm : AEStronglyMeasurable (fun σ : CircleL2 => Real.exp (inner ℝ (constL2 r) σ))
      (Measure.map pathL2 (pathLaw η false)) :=
    (Real.continuous_exp.comp (continuous_const.inner continuous_id)).aestronglyMeasurable
  rw [integral_map P26A.pathL2_meas.aemeasurable hm]
  simp only [P26A.inner_path]
  rw [expect_eq r η hη]

lemma circleVolume_univ : circleVolume.real Set.univ = 1 := by
  unfold circleVolume
  simp [Measure.real]

lemma norm_constL2_sq (r : ℝ) : ‖constL2 r‖ ^ 2 = r ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  have hc : (constL2 r : ℝ → ℝ) =ᵐ[circleVolume] fun _ => r := MemLp.coeFn_toLp _
  have h2 : (fun a => inner ℝ ((constL2 r : ℝ → ℝ) a) ((constL2 r : ℝ → ℝ) a))
      =ᵐ[circleVolume] fun _ => r * r :=
    hc.mono (fun x hx => by simp only [hx, RCLike.inner_apply, conj_trivial])
  rw [integral_congr_ae h2, integral_const, smul_eq_mul, circleVolume_univ]
  ring

lemma scalarPhi_eq (b η r : ℝ) (hη : 0 < η) : scalarPhi b η r = P26Aux.phiS b η r := by
  unfold scalarPhi phi P26Aux.phiS P26Aux.rad
  rw [cumulant_const r η hη, norm_constL2_sq]

end TFIMPhaseDiagram.Classical.Supplement.P26F

set_option linter.unusedSectionVars false
section P30Msec
open scoped Nat
namespace TFIMPhaseDiagram.Classical.P30M

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ν : Measure ℝ} [IsFiniteMeasure ν]

/-- `X g ω = ∫ g(t) w(ω,t) dν(t)`. -/
def X (ν : Measure ℝ) (w : Ω → ℝ → ℝ) (g : ℝ → ℝ) (ω : Ω) : ℝ := ∫ t, g t * w ω t ∂ν

lemma X_bound (w : Ω → ℝ → ℝ) (hw : ∀ ω t, |w ω t| ≤ 1) (g : ℝ → ℝ) (hg : Integrable g ν)
    (ω : Ω) : |X ν w g ω| ≤ ∫ t, |g t| ∂ν := by
  unfold X
  refine (abs_integral_le_integral_abs).trans ?_
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => abs_nonneg _) hg.abs
  exact Filter.Eventually.of_forall fun t => by
    show |g t * w ω t| ≤ |g t|
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hw ω t)

lemma X_meas (w : Ω → ℝ → ℝ) (hw : Measurable (Function.uncurry w)) (g : ℝ → ℝ)
    (hg : Measurable g) : Measurable (X ν w g) := by
  have h : StronglyMeasurable (fun p : Ω × ℝ => g p.2 * w p.1 p.2) :=
    ((hg.comp measurable_snd).mul hw).stronglyMeasurable
  exact (h.integral_prod_right (ν := ν)).measurable

/-- Moment identity: `E[X^n] = ∫ ∏ g(t_i) · c(t) d(ν^n)` with `c(t) = E ∏ w(·,t_i)`. -/
lemma moment_eq (w : Ω → ℝ → ℝ) (hw : ∀ ω t, |w ω t| ≤ 1) (hwm : Measurable (Function.uncurry w))
    (g : ℝ → ℝ) (hg : Integrable g ν) (hgm : Measurable g) (n : ℕ) :
    ∫ ω, X ν w g ω ^ n ∂μ =
      ∫ t : Fin n → ℝ, (∏ i, g (t i)) * ∫ ω, ∏ i, w ω (t i) ∂μ ∂(Measure.pi fun _ => ν) := by
  have hpow : ∀ ω, X ν w g ω ^ n =
      ∫ t : Fin n → ℝ, ∏ i, (g (t i) * w ω (t i)) ∂(Measure.pi fun _ => ν) := by
    intro ω
    rw [integral_fintype_prod_eq_prod (fun (_ : Fin n) (s : ℝ) => g s * w ω s)]
    simp [X]
  simp_rw [hpow]
  have hint : Integrable (Function.uncurry fun (ω : Ω) (t : Fin n → ℝ) => ∏ i, (g (t i) * w ω (t i)))
      (μ.prod (Measure.pi fun _ => ν)) := by
    have hbound : Integrable (fun p : Ω × (Fin n → ℝ) => ∏ i, |g (p.2 i)|)
        (μ.prod (Measure.pi fun _ => ν)) := by
      have : Integrable (fun t : Fin n → ℝ => ∏ i, |g (t i)|) (Measure.pi fun _ => ν) :=
        Integrable.fintype_prod (f := fun (_ : Fin n) (s : ℝ) => |g s|) (fun _ => hg.abs)
      exact this.comp_snd μ
    refine hbound.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · apply Measurable.aestronglyMeasurable
      apply Finset.measurable_prod
      intro i _
      exact (hgm.comp ((measurable_pi_apply i).comp measurable_snd)).mul
        (hwm.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
    · simp only [Function.uncurry, Real.norm_eq_abs, Finset.abs_prod]
      apply Finset.prod_le_prod (fun i _ => abs_nonneg _)
      intro i _
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hw _ _)
  rw [integral_integral_swap hint]
  congr 1; funext t
  simp_rw [Finset.prod_mul_distrib]
  rw [integral_const_mul]


lemma moment_le (w : Ω → ℝ → ℝ) (hw : ∀ ω t, |w ω t| ≤ 1) (hwm : Measurable (Function.uncurry w))
    (hc : ∀ (m : ℕ) (t : Fin m → ℝ), 0 ≤ ∫ ω, ∏ i, w ω (t i) ∂μ)
    (g : ℝ → ℝ) (hg : Integrable g ν) (hgm : Measurable g) (n : ℕ) :
    ∫ ω, X ν w g ω ^ n ∂μ ≤ ∫ ω, X ν w (fun t => |g t|) ω ^ n ∂μ := by
  rw [moment_eq w hw hwm g hg hgm n, moment_eq w hw hwm _ hg.abs hgm.abs n]
  have hcm : Measurable (fun t : Fin n → ℝ => ∫ ω, ∏ i, w ω (t i) ∂μ) := by
    have h : StronglyMeasurable (fun p : (Fin n → ℝ) × Ω => ∏ i, w p.2 (p.1 i)) := by
      apply Measurable.stronglyMeasurable
      apply Finset.measurable_prod
      intro i _
      exact hwm.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))
    exact (h.integral_prod_right (ν := μ)).measurable
  have hcb : ∀ t : Fin n → ℝ, |∫ ω, ∏ i, w ω (t i) ∂μ| ≤ 1 := by
    intro t
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ ω, |∏ i, w ω (t i)| ∂μ ≤ ∫ _ω, (1:ℝ) ∂μ := by
          apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            (integrable_const _)
          exact Filter.Eventually.of_forall fun ω => by
            show |∏ i, w ω (t i)| ≤ 1
            rw [Finset.abs_prod]
            exact Finset.prod_le_one (fun i _ => abs_nonneg _) (fun i _ => hw _ _)
      _ = 1 := by simp
  have hP : Integrable (fun t : Fin n → ℝ => ∏ i, |g (t i)|) (Measure.pi fun _ => ν) :=
    Integrable.fintype_prod (f := fun (_ : Fin n) (s : ℝ) => |g s|) (fun _ => hg.abs)
  have hgP : Measurable (fun t : Fin n → ℝ => ∏ i, g (t i)) :=
    Finset.measurable_prod _ (fun i _ => hgm.comp (measurable_pi_apply i))
  have hgaP : Measurable (fun t : Fin n → ℝ => ∏ i, |g (t i)|) :=
    Finset.measurable_prod _ (fun i _ => hgm.abs.comp (measurable_pi_apply i))
  have hint : ∀ G : (Fin n → ℝ) → ℝ, Measurable G → (∀ t, |G t| ≤ ∏ i, |g (t i)|) →
      Integrable (fun t => G t * ∫ ω, ∏ i, w ω (t i) ∂μ) (Measure.pi fun _ => ν) := by
    intro G hG hGb
    refine hP.mono' (hG.mul hcm).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |G t| * |∫ ω, ∏ i, w ω (t i) ∂μ| ≤ (∏ i, |g (t i)|) * 1 :=
          mul_le_mul (hGb t) (hcb t) (abs_nonneg _) (Finset.prod_nonneg fun i _ => abs_nonneg _)
      _ = _ := mul_one _
  apply integral_mono (hint _ hgP (fun t => by rw [Finset.abs_prod]))
    (hint _ hgaP (fun t => by rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => abs_nonneg _)]))
  intro t
  apply mul_le_mul_of_nonneg_right _ (hc n t)
  rw [← Finset.abs_prod]; exact le_abs_self _

lemma cosh_le (w : Ω → ℝ → ℝ) (hw : ∀ ω t, |w ω t| ≤ 1) (hwm : Measurable (Function.uncurry w))
    (hc : ∀ (m : ℕ) (t : Fin m → ℝ), 0 ≤ ∫ ω, ∏ i, w ω (t i) ∂μ)
    (g : ℝ → ℝ) (hg : Integrable g ν) (hgm : Measurable g) :
    ∫ ω, Real.cosh (X ν w g ω) ∂μ ≤ ∫ ω, Real.cosh (X ν w (fun t => |g t|) ω) ∂μ := by
  set L := ∫ t, |g t| ∂ν
  have hcs : ∀ x : ℝ, Real.cosh x = ∑' m : ℕ, x ^ (2 * m) / ((2 * m)! : ℝ) :=
    fun x => (Real.hasSum_cosh x).tsum_eq.symm
  have hLs : Summable (fun m : ℕ => L ^ (2 * m) / ((2 * m)! : ℝ)) := (Real.hasSum_cosh L).summable
  have key : ∀ h : ℝ → ℝ, Integrable h ν → Measurable h → (∫ t, |h t| ∂ν) = L →
      (∀ m : ℕ, Integrable (fun ω => X ν w h ω ^ (2 * m) / ((2 * m)! : ℝ)) μ) ∧
      Summable (fun m : ℕ => ∫ ω, ‖X ν w h ω ^ (2 * m) / ((2 * m)! : ℝ)‖ ∂μ) ∧
      ∫ ω, Real.cosh (X ν w h ω) ∂μ = ∑' m : ℕ, ∫ ω, X ν w h ω ^ (2 * m) / ((2 * m)! : ℝ) ∂μ := by
    intro h hh hhm hL
    have hb : ∀ ω, |X ν w h ω| ≤ L := fun ω => hL ▸ X_bound w hw h hh ω
    have hm : Measurable (X ν w h) := X_meas w hwm h hhm
    have hpt : ∀ (m : ℕ) ω, ‖X ν w h ω ^ (2 * m) / ((2 * m)! : ℝ)‖ ≤ L ^ (2 * m) / ((2 * m)! : ℝ) := by
      intro m ω
      rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
      gcongr
      exact hb ω
    have hI : ∀ m : ℕ, Integrable (fun ω => X ν w h ω ^ (2 * m) / ((2 * m)! : ℝ)) μ := fun m =>
      Integrable.of_bound ((hm.pow_const _).div_const _).aestronglyMeasurable _
        (Filter.Eventually.of_forall (hpt m))
    have hS : Summable (fun m : ℕ => ∫ ω, ‖X ν w h ω ^ (2 * m) / ((2 * m)! : ℝ)‖ ∂μ) := by
      refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _) (fun m => ?_) hLs
      calc ∫ ω, ‖X ν w h ω ^ (2 * m) / ((2 * m)! : ℝ)‖ ∂μ ≤ ∫ _ω, L ^ (2 * m) / ((2 * m)! : ℝ) ∂μ :=
            integral_mono (hI m).norm (integrable_const _) (hpt m)
        _ = _ := by simp
    refine ⟨hI, hS, ?_⟩
    simp_rw [hcs]
    exact (integral_tsum_of_summable_integral_norm hI hS).symm
  obtain ⟨hI1, hS1, he1⟩ := key g hg hgm rfl
  obtain ⟨hI2, hS2, he2⟩ := key (fun t => |g t|) hg.abs hgm.abs (by simp [L])
  rw [he1, he2]
  refine Summable.tsum_le_tsum (fun m => ?_) (Summable.of_norm_bounded hS1 (fun m => norm_integral_le_integral_norm _))
    (Summable.of_norm_bounded hS2 (fun m => norm_integral_le_integral_norm _))
  rw [integral_div, integral_div]
  exact div_le_div_of_nonneg_right (moment_le w hw hwm hc g hg hgm (2 * m)) (by positivity)

end TFIMPhaseDiagram.Classical.P30M

end P30Msec

namespace TFIMPhaseDiagram.Classical.Supplement.P30
open TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.Supplement

lemma pathValue_abs (σ : PathData) (t : ℝ) : |pathValue σ t| = 1 := by
  unfold pathValue spin
  rcases neg_one_pow_eq_or ℝ ((Finset.range σ.1).filter (fun k => σ.2.2 k ≤ t)).card with h | h <;>
    split_ifs <;> simp [h]


abbrev μU : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => uniform01)

def wd (d : ℕ) (U : ℕ → ℝ) (t : ℝ) : ℝ := pathValue (d, false, U) t

lemma wd_meas (d : ℕ) : Measurable (Function.uncurry (wd d)) := by
  have : Function.uncurry (wd d) = (fun q : PathData × ℝ => pathValue q.1 q.2) ∘
      (fun p : (ℕ → ℝ) × ℝ => (((d, false, p.1) : PathData), p.2)) := by
    funext p; rfl
  rw [this]
  refine P26F.pathValue_joint.comp ?_
  exact (measurable_const.prodMk (measurable_const.prodMk measurable_fst)).prodMk measurable_snd

lemma wd_abs (d : ℕ) (U : ℕ → ℝ) (t : ℝ) : |wd d U t| ≤ 1 := (pathValue_abs _ t).le

lemma wd_eq_prod (d : ℕ) (U : ℕ → ℝ) (t : ℝ) :
    wd d U t = ∏ k ∈ Finset.range d, (if U k ≤ t then (-1 : ℝ) else 1) := by
  unfold wd pathValue
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  simp [spin]

lemma int_prod_range (d : ℕ) (h : ℝ → ℝ) (hm : Measurable h) :
    ∫ U, ∏ k ∈ Finset.range d, h (U k) ∂μU = (∫ u, h u ∂uniform01) ^ d := by
  set I := Finset.range d
  have e : (fun U : ℕ → ℝ => ∏ k ∈ I, h (U k)) =
      (fun x : I → ℝ => ∏ k : I, h (x k)) ∘ I.restrict := by
    funext U; simp only [Function.comp, Finset.restrict]
    exact (Finset.prod_coe_sort I (fun k => h (U k))).symm
  rw [e]
  have hmap := integral_map (μ := μU) (φ := (I.restrict : (ℕ → ℝ) → (I → ℝ)))
    (Finset.measurable_restrict _).aemeasurable
    (f := fun x : I → ℝ => ∏ k : I, h (x k))
    (Finset.measurable_prod _ (fun k _ => hm.comp (measurable_pi_apply k))).aestronglyMeasurable
  rw [Function.comp_def, ← hmap]
  rw [Measure.infinitePi_map_restrict,
    integral_fintype_prod_eq_prod (fun (_ : I) (u : ℝ) => h u)]
  simp [I]

lemma corr_nonneg (d : ℕ) (hd : Even d) (m : ℕ) (t : Fin m → ℝ) :
    0 ≤ ∫ U, ∏ i, wd d U (t i) ∂μU := by
  have e : (fun U : ℕ → ℝ => ∏ i, wd d U (t i)) = fun U => ∏ k ∈ Finset.range d,
      (fun u : ℝ => ∏ i, (if u ≤ t i then (-1 : ℝ) else 1)) (U k) := by
    funext U
    simp only [wd_eq_prod]
    exact Finset.prod_comm
  have hmeas : Measurable (fun u : ℝ => ∏ i, (if u ≤ t i then (-1 : ℝ) else 1)) :=
    Finset.measurable_prod _ (fun i _ => Measurable.ite measurableSet_Iic measurable_const
      measurable_const)
  rw [e, int_prod_range d (fun u : ℝ => ∏ i, (if u ≤ t i then (-1 : ℝ) else 1)) hmeas]
  exact hd.pow_nonneg _


lemma cosh_cmp (d : ℕ) (hd : Even d) (g : ℝ → ℝ) (hg : Integrable g circleVolume) (hgm : Measurable g) :
    ∫ U, Real.cosh (P30M.X circleVolume (wd d) g U) ∂μU ≤
      ∫ U, Real.cosh (P30M.X circleVolume (wd d) (fun t => |g t|) U) ∂μU :=
  P30M.cosh_le (wd d) (wd_abs d) (wd_meas d) (corr_nonneg d hd) g hg hgm

lemma f_int (f : CircleL2) : Integrable (fun t => f t) circleVolume :=
  (Lp.memLp f).integrable (by norm_num)

lemma ind_mul (f : ℝ → ℝ) (S : Set ℝ) :
    (fun t => f t * S.indicator (fun _ => (1:ℝ)) t) = S.indicator f := by
  funext t
  by_cases h : t ∈ S
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]

lemma inner_ind_gen (f : CircleL2) (S : Set ℝ) (hs : MeasurableSet S) (hμs : circleVolume S ≠ ⊤) :
    inner ℝ (indicatorConstLp 2 hs hμs (1:ℝ)) f = ∫ t, f t * S.indicator (fun _ => (1:ℝ)) t ∂circleVolume := by
  rw [L2.inner_indicatorConstLp_one, ind_mul, integral_indicator hs]

lemma inner_gen (f : CircleL2) (τ : PathData) :
    inner ℝ f (pathL2 τ) = ∫ t, f t * pathValue τ t ∂circleVolume := by
  unfold pathL2
  rw [inner_sum]
  simp only [inner_smul_right]
  have hint : ∀ A : Finset ℕ, Integrable (fun t => f t * (jumpUpper τ A).indicator (fun _ => (1:ℝ)) t)
      circleVolume := fun A => by
    rw [ind_mul (fun t => f t)]; exact (f_int f).indicator (P26A.jumpUpper_meas τ A)
  rw [show (fun t => f t * pathValue τ t) = fun t => ∑ A ∈ (Finset.range τ.1).powerset,
      (spin τ.2.1 * (-2 : ℝ) ^ A.card) * (f t * (jumpUpper τ A).indicator (fun _ => (1:ℝ)) t) from
      funext fun t => by rw [P26A.pv_expand, Finset.mul_sum]; congr 1; funext A; ring]
  rw [integral_finsetSum _ (fun A _ => (hint A).const_mul _)]
  apply Finset.sum_congr rfl; intro A _
  rw [integral_const_mul]
  congr 1
  rw [real_inner_comm]
  erw [inner_ind_gen f (jumpUpper τ A) (P26A.jumpUpper_meas τ A) (measure_ne_top _ _)]


lemma bern_int (H : Bool → ℝ) :
    ∫ b, H b ∂(finiteLaw (fun _ : Bool => (1/2 : ℝ))) = (1/2) * H false + (1/2) * H true := by
  unfold finiteLaw
  rw [integral_finsetSum_measure (fun i _ =>
    (Integrable.of_finite (μ := Measure.dirac i)).smul_measure ENNReal.ofReal_ne_top)]
  simp [integral_smul_measure]
  ring

lemma pathLaw_decomp (η : ℝ) (hη : 0 < η) (G : PathData → ℝ) (hG : Measurable G) (C : ℝ)
    (hb : ∀ τ, |G τ| ≤ C) :
    HasSum (fun d => parityMass η false d *
        ((1/2) * ∫ U, G (d, false, U) ∂μU + (1/2) * ∫ U, G (d, true, U) ∂μU))
      (∫ τ, G τ ∂pathLaw η false) := by
  haveI := P26M.parityLaw_prob η hη.le false
  haveI := P26M.pathLaw_prob η hη.le false
  have hbnd : ∀ τ, ‖G τ‖ ≤ C := fun τ => by rw [Real.norm_eq_abs]; exact hb τ
  have hInt : Integrable G (pathLaw η false) :=
    Integrable.of_bound hG.aestronglyMeasurable C (Filter.Eventually.of_forall hbnd)
  unfold pathLaw at hInt ⊢
  rw [integral_prod _ hInt]
  have hinner : ∀ d : ℕ, ∫ q, G (d, q) ∂((finiteLaw (fun _ : Bool => (1/2 : ℝ))).prod μU) =
      (1/2) * ∫ U, G (d, false, U) ∂μU + (1/2) * ∫ U, G (d, true, U) ∂μU := by
    intro d
    have hm : Measurable (fun q : Bool × (ℕ → ℝ) => G (d, q)) := hG.comp measurable_prodMk_left
    have hI : Integrable (fun q : Bool × (ℕ → ℝ) => G (d, q))
        ((finiteLaw (fun _ : Bool => (1/2 : ℝ))).prod μU) :=
      Integrable.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall fun q => hbnd _)
    rw [integral_prod _ hI, bern_int]
  simp_rw [hinner]
  have hF : Integrable (fun d : ℕ => (1/2) * ∫ U, G (d, false, U) ∂μU +
      (1/2) * ∫ U, G (d, true, U) ∂μU) (parityLaw η false) := by
    refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun d => ?_)
    have h1 : ‖∫ U, G (d, false, U) ∂μU‖ ≤ C := norm_integral_le_of_norm_le_const
      (Filter.Eventually.of_forall fun U => hbnd _) |>.trans (by simp)
    have h2 : ‖∫ U, G (d, true, U) ∂μU‖ ≤ C := norm_integral_le_of_norm_le_const
      (Filter.Eventually.of_forall fun U => hbnd _) |>.trans (by simp)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have : ‖(1/2 : ℝ)‖ = 1/2 := by norm_num
    rw [this]; linarith
  unfold parityLaw at hF ⊢
  have hs := hasSum_integral_measure hF
  refine hs.congr_fun ?_
  intro d
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (P26M.mass_nonneg η hη.le false d),
    smul_eq_mul]


def Fg (g : ℝ → ℝ) (τ : PathData) : ℝ := ∫ t, g t * pathValue τ t ∂circleVolume

lemma Fg_false (g : ℝ → ℝ) (d : ℕ) (U : ℕ → ℝ) : Fg g (d, false, U) = P30M.X circleVolume (wd d) g U := rfl

lemma Fg_true (g : ℝ → ℝ) (d : ℕ) (U : ℕ → ℝ) : Fg g (d, true, U) = - Fg g (d, false, U) := by
  unfold Fg
  rw [← integral_neg]
  congr 1; funext t
  simp [pathValue, spin]

lemma Fg_bound (g : ℝ → ℝ) (hg : Integrable g circleVolume) (τ : PathData) :
    |Fg g τ| ≤ ∫ t, |g t| ∂circleVolume := by
  unfold Fg
  refine (abs_integral_le_integral_abs).trans ?_
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => abs_nonneg _) hg.abs
  exact Filter.Eventually.of_forall fun t => by
    show |g t * pathValue τ t| ≤ |g t|
    rw [abs_mul, pathValue_abs, mul_one]

lemma Fg_meas (g : ℝ → ℝ) (hgm : Measurable g) : Measurable (Fg g) := by
  have h : StronglyMeasurable (fun q : PathData × ℝ => g q.2 * pathValue q.1 q.2) :=
    ((hgm.comp measurable_snd).mul P26F.pathValue_joint).stronglyMeasurable
  exact (h.integral_prod_right (ν := circleVolume)).measurable

lemma Fg_zero (g : ℝ → ℝ) (U : ℕ → ℝ) : Fg g (0, false, U) = ∫ t, g t ∂circleVolume := by
  unfold Fg; congr 1; funext t; simp [pathValue, spin]

lemma mass_zero (η : ℝ) (hη : 0 < η) : parityMass η false 0 = 1 / Real.cosh η := by
  simp [parityMass, hη.ne']

lemma mass_odd (η : ℝ) (d : ℕ) (hd : parityMass η false d ≠ 0) (hη : 0 < η) : Even d := by
  unfold parityMass at hd
  rw [if_neg hη.ne'] at hd
  simp only [Bool.false_eq_true, if_false] at hd
  split_ifs at hd with h
  · exact Nat.even_iff.2 h
  · exact absurd rfl hd

theorem AB_ineq (η : ℝ) (hη : 0 < η) (g : ℝ → ℝ) (hg : Integrable g circleVolume) (hgm : Measurable g) :
    (1 / Real.cosh η) * (Real.cosh (∫ t, |g t| ∂circleVolume) - Real.cosh (∫ t, g t ∂circleVolume)) ≤
      ∫ τ, Real.exp (Fg (fun t => |g t|) τ) ∂pathLaw η false - ∫ τ, Real.exp (Fg g τ) ∂pathLaw η false := by
  haveI := P26M.pathLaw_prob η hη.le false
  set L := ∫ t, |g t| ∂circleVolume
  have hgam : Measurable (fun t => |g t|) := hgm.abs
  have hb1 : ∀ τ, |Fg (fun t => |g t|) τ| ≤ L := fun τ => by
    have := Fg_bound _ hg.abs τ; simpa [L] using this
  have hb2 : ∀ τ, |Fg g τ| ≤ L := Fg_bound g hg
  have hE : ∀ (h : ℝ → ℝ), (∀ τ, |Fg h τ| ≤ L) → ∀ τ, |Real.exp (Fg h τ)| ≤ Real.exp L := by
    intro h hh τ
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (le_of_abs_le (hh τ))
  set G : PathData → ℝ := fun τ => Real.exp (Fg (fun t => |g t|) τ) - Real.exp (Fg g τ)
  have hGm : Measurable G :=
    (Real.measurable_exp.comp (Fg_meas _ hgam)).sub (Real.measurable_exp.comp (Fg_meas _ hgm))
  have hGb : ∀ τ, |G τ| ≤ 2 * Real.exp L := fun τ => by
    refine (abs_sub _ _).trans ?_
    linarith [hE _ hb1 τ, hE _ hb2 τ]
  have hint : ∀ h : ℝ → ℝ, Measurable h → (∀ τ, |Fg h τ| ≤ L) →
      Integrable (fun τ => Real.exp (Fg h τ)) (pathLaw η false) := fun h hm hh =>
    Integrable.of_bound (Real.measurable_exp.comp (Fg_meas _ hm)).aestronglyMeasurable (Real.exp L)
      (Filter.Eventually.of_forall fun τ => by rw [Real.norm_eq_abs]; exact hE h hh τ)
  rw [← integral_sub (hint _ hgam hb1) (hint _ hgm hb2)]
  have hsum := pathLaw_decomp η hη G hGm _ hGb
  -- each term equals mass * (E cosh X_|g| - E cosh X_g)
  have hUint : ∀ (h : ℝ → ℝ) (d : ℕ) (b : Bool), Measurable h → (∀ τ, |Fg h τ| ≤ L) →
      Integrable (fun U => Real.exp (Fg h (d, b, U))) μU := fun h d b hm hh =>
    Integrable.of_bound ((Real.measurable_exp.comp (Fg_meas _ hm)).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable (Real.exp L)
      (Filter.Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact hE h hh _)
  have hterm : ∀ d : ℕ, (1/2) * ∫ U, G (d, false, U) ∂μU + (1/2) * ∫ U, G (d, true, U) ∂μU =
      ∫ U, Real.cosh (P30M.X circleVolume (wd d) (fun t => |g t|) U) ∂μU -
        ∫ U, Real.cosh (P30M.X circleVolume (wd d) g U) ∂μU := by
    intro d
    have i1 := hUint _ d false hgam hb1
    have i2 := hUint _ d false hgm hb2
    have i3 := hUint _ d true hgam hb1
    have i4 := hUint _ d true hgm hb2
    simp only [Fg_true] at i3 i4
    have c1 : ∫ U, Real.cosh (P30M.X circleVolume (wd d) (fun t => |g t|) U) ∂μU =
        ((∫ U, Real.exp (Fg (fun t => |g t|) (d, false, U)) ∂μU) +
          ∫ U, Real.exp (-Fg (fun t => |g t|) (d, false, U)) ∂μU) / 2 := by
      simp_rw [Real.cosh_eq, ← Fg_false]
      rw [integral_div, integral_add i1 i3]
    have c2 : ∫ U, Real.cosh (P30M.X circleVolume (wd d) g U) ∂μU =
        ((∫ U, Real.exp (Fg g (d, false, U)) ∂μU) +
          ∫ U, Real.exp (-Fg g (d, false, U)) ∂μU) / 2 := by
      simp_rw [Real.cosh_eq, ← Fg_false]
      rw [integral_div, integral_add i2 i4]
    rw [c1, c2]
    simp only [G, Fg_true]
    rw [integral_sub i1 i2, integral_sub i3 i4]
    ring
  simp_rw [hterm] at hsum
  have h0 := le_hasSum hsum 0 (fun d hd => by
    by_cases hm : parityMass η false d = 0
    · rw [hm, zero_mul]
    · have hev := mass_odd η d hm hη
      exact mul_nonneg (P26M.mass_nonneg η hη.le false d)
        (sub_nonneg.2 (cosh_cmp d hev g hg hgm)))
  refine le_trans (le_of_eq ?_) h0
  rw [mass_zero η hη]
  congr 1
  have e1 : ∀ U : ℕ → ℝ, P30M.X circleVolume (wd 0) (fun t => |g t|) U = L := fun U => by
    rw [← Fg_false, Fg_zero]
  have e2 : ∀ U : ℕ → ℝ, P30M.X circleVolume (wd 0) g U = ∫ t, g t ∂circleVolume := fun U => by
    rw [← Fg_false, Fg_zero]
  simp [e1, e2]


lemma cumulant_eq (η : ℝ) (g : CircleL2) :
    cumulant η g = Real.log (∫ τ, Real.exp (Fg (fun t => g t) τ) ∂pathLaw η false) := by
  unfold cumulant nuL2
  have hm : AEStronglyMeasurable (fun σ : CircleL2 => Real.exp (inner ℝ g σ))
      (Measure.map pathL2 (pathLaw η false)) :=
    (Real.continuous_exp.comp (continuous_const.inner continuous_id)).aestronglyMeasurable
  rw [integral_map P26A.pathL2_meas.aemeasurable hm]
  simp only [inner_gen, Fg]

lemma circleMean_eq (f : CircleL2) : circleMean f = ∫ t, f t ∂circleVolume := by
  unfold circleMean
  rw [L2.inner_def]
  have hc : ((constL2 1 : CircleL2) : ℝ → ℝ) =ᵐ[circleVolume] fun _ => (1:ℝ) := MemLp.coeFn_toLp _
  refine integral_congr_ae (hc.mono fun t ht => ?_)
  simp only [ht]
  simp

lemma log_sub_ge (A B : ℝ) (hA : 0 < A) (hB : 0 < B) : (A - B) / A ≤ Real.log A - Real.log B := by
  have := Real.log_le_sub_one_of_pos (div_pos hB hA)
  rw [Real.log_div hB.ne' hA.ne'] at this
  rw [sub_div, div_self hA.ne']
  linarith

lemma cosh_identity (l v : ℝ) :
    Real.exp (-l) * (Real.cosh l - Real.cosh v) =
      (1 - Real.exp (v - l)) * (1 - Real.exp (-v - l)) / 2 := by
  rw [Real.cosh_eq, Real.cosh_eq, sub_eq_add_neg v l, sub_eq_add_neg (-v) l, Real.exp_add, Real.exp_add]
  have h1 : Real.exp (-l) * Real.exp l = 1 := by rw [← Real.exp_add]; simp
  have h3 : Real.exp v * Real.exp (-v) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (1/2 : ℝ) * h1 - (1/2 : ℝ) * Real.exp (-l) ^ 2 * h3

end TFIMPhaseDiagram.Classical.Supplement.P30


section K57sec
open scoped Matrix.Norms.L2Operator


namespace TFIMPhaseDiagram.Classical.K57

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

lemma det_sub_smul (P : M2) (x : ℂ) :
    (P - x • (1 : M2)).det = x ^ 2 - P.trace * x + P.det := by
  rw [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp [Matrix.one_apply]
  ring

lemma mem_spec (P : M2) (x : ℂ) (hx : x ^ 2 - P.trace * x + P.det = 0) : x ∈ spectrum ℂ P := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
  have : (algebraMap ℂ M2 x - P).det = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, ← neg_sub, Matrix.det_neg, det_sub_smul, hx]
    simp
  rw [this]; exact not_isUnit_zero

lemma xinv_le (x N : ℝ) (hx : 0 < x) (h1 : x ≤ N) (h2 : x⁻¹ ≤ N) : x + x⁻¹ ≤ N + N⁻¹ := by
  have hN : 0 < N := lt_of_lt_of_le hx h1
  have hxN : 1 ≤ x * N := by
    have := mul_le_mul_of_nonneg_left h2 hx.le
    rw [mul_inv_cancel₀ hx.ne'] at this; linarith
  rw [← sub_nonneg]
  have e : N + N⁻¹ - (x + x⁻¹) = (N - x) * (x * N - 1) / (x * N) := by
    field_simp; ring
  rw [e]
  apply div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)

/-- For a 2×2 matrix of determinant one, `|tr P| ≤ ‖P‖ + ‖P‖⁻¹`, and `1 ≤ ‖P‖`. -/
theorem trace_le_det1 (P : M2) (hdet : P.det = 1) :
    1 ≤ ‖P‖ ∧ ‖P.trace‖ ≤ ‖P‖ + ‖P‖⁻¹ := by
  set T := P.trace
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = T ^ 2 - 4 := IsAlgClosed.exists_pow_nat_eq _ two_pos
  set l := (T + s) / 2
  set l' := (T - s) / 2
  have hll : l * l' = 1 := by simp only [l, l']; ring_nf; rw [hs]; ring
  have hsum : l + l' = T := by simp only [l, l']; ring
  have hl : l ^ 2 - T * l + P.det = 0 := by
    rw [hdet, ← hsum]; linear_combination -hll
  have hl' : l' ^ 2 - T * l' + P.det = 0 := by
    rw [hdet, ← hsum]; linear_combination -hll
  have n1 : ‖l‖ ≤ ‖P‖ := spectrum.norm_le_norm_of_mem (mem_spec P l hl)
  have n2 : ‖l'‖ ≤ ‖P‖ := spectrum.norm_le_norm_of_mem (mem_spec P l' hl')
  have hl0 : l ≠ 0 := by intro h; rw [h, zero_mul] at hll; exact zero_ne_one hll
  have hlpos : 0 < ‖l‖ := norm_pos_iff.2 hl0
  have hl'eq : ‖l'‖ = ‖l‖⁻¹ := by
    have := congrArg norm hll; rw [norm_mul, norm_one] at this
    field_simp; linarith
  rw [hl'eq] at n2
  have hP1 : 1 ≤ ‖P‖ := by
    by_contra hc; push Not at hc
    have h1 : ‖l‖ < 1 := lt_of_le_of_lt n1 hc
    have h2 : ‖l‖⁻¹ < 1 := lt_of_le_of_lt n2 hc
    have := one_lt_inv_iff₀.2 ⟨hlpos, h1⟩
    linarith
  refine ⟨hP1, ?_⟩
  calc ‖T‖ = ‖l + l'‖ := by rw [hsum]
    _ ≤ ‖l‖ + ‖l'‖ := norm_add_le _ _
    _ = ‖l‖ + ‖l‖⁻¹ := by rw [hl'eq]
    _ ≤ ‖P‖ + ‖P‖⁻¹ := xinv_le _ _ hlpos n1 n2


lemma spec_root (P : M2) (x : ℂ) (hx : x ∈ spectrum ℂ P) : x ^ 2 - P.trace * x + P.det = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hx
  rw [Algebra.algebraMap_eq_smul_one, ← neg_sub, Matrix.det_neg, det_sub_smul] at hx
  simpa using hx

theorem norm_herm_le (S : M2) (hS : IsSelfAdjoint S) (hdet : S.det = 1) (μ : ℝ) (hμ : 1 ≤ μ)
    (htr : S.trace = (μ : ℂ) + (μ : ℂ)⁻¹) : ‖S‖ ≤ μ := by
  have hμ0 : 0 < μ := by linarith
  have h1 : (‖S‖₊ : ENNReal) ≤ ENNReal.ofReal μ := by
    rw [← hS.spectralRadius_eq_nnnorm]
    apply iSup₂_le
    intro x hx
    have hr := spec_root S x hx
    rw [htr, hdet] at hr
    have hf : (x - μ) * (x - (μ : ℂ)⁻¹) = 0 := by
      have : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ0.ne'
      have h' : (μ : ℂ) * (μ : ℂ)⁻¹ = 1 := mul_inv_cancel₀ this
      linear_combination hr + h'
    rcases mul_eq_zero.1 hf with h | h
    · rw [sub_eq_zero.1 h, ← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
      exact ENNReal.ofReal_le_ofReal (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ0])
    · rw [sub_eq_zero.1 h]
      have : ‖((μ : ℂ)⁻¹)‖ ≤ μ := by
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ0]
        exact (inv_le_one_of_one_le₀ hμ).trans hμ
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
      exact ENNReal.ofReal_le_ofReal this
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hμ0.le).1 h1

lemma cayley (S : M2) (hdet : S.det = 1) : S * S = S.trace • S - 1 := by
  ext i j
  rw [Matrix.det_fin_two] at hdet
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two] <;>
    first | ring1 | linear_combination hdet | linear_combination (-1 : ℂ) * hdet

theorem trace_pow (S : M2) (hdet : S.det = 1) (μ : ℂ) (hμ : μ ≠ 0) (htr : S.trace = μ + μ⁻¹) (n : ℕ) :
    (S ^ n).trace = μ ^ n + μ⁻¹ ^ n := by
  have hc := cayley S hdet
  have key : ∀ n : ℕ, (S ^ n).trace = μ ^ n + μ⁻¹ ^ n ∧ (S ^ (n+1)).trace = μ ^ (n+1) + μ⁻¹ ^ (n+1) := by
    intro n
    induction n with
    | zero => simp [htr]; norm_num
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have e : S ^ (n + 2) = S.trace • S ^ (n + 1) - S ^ n := by
        rw [pow_succ, pow_succ, mul_assoc, hc, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← pow_succ]
      rw [show n + 1 + 1 = n + 2 by ring, e, Matrix.trace_sub, Matrix.trace_smul, ih.1, ih.2, htr,
        smul_eq_mul]
      have hm : μ * μ⁻¹ = 1 := mul_inv_cancel₀ hμ
      linear_combination (μ ^ n + μ⁻¹ ^ n) * hm
  exact (key n).1


lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have hc := Real.cosh_pos x
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc.ne'
  have e : Real.sinh / Real.cosh = Real.tanh := by
    funext y; simp [Real.tanh_eq_sinh_div_cosh]
  rw [e] at h
  have h1 : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    have := Real.cosh_sq_sub_sinh_sq x; nlinarith
  rw [h1] at h
  exact h

lemma lc_deriv (x : ℝ) : HasDerivAt (fun y => Real.log (2 * Real.cosh y)) (Real.tanh x) x := by
  have h := ((Real.hasDerivAt_cosh x).const_mul 2).log (by have := Real.cosh_pos x; positivity)
  convert h using 1
  rw [Real.tanh_eq_sinh_div_cosh]; field_simp

lemma lc_convex : ConvexOn ℝ Set.univ (fun y => Real.log (2 * Real.cosh y)) := by
  have hd : deriv (fun y => Real.log (2 * Real.cosh y)) = Real.tanh := funext fun x => (lc_deriv x).deriv
  apply MonotoneOn.convexOn_of_deriv convex_univ
  · exact fun x _ => (lc_deriv x).continuousAt.continuousWithinAt
  · exact fun x _ => (lc_deriv x).differentiableAt.differentiableWithinAt
  · rw [hd]
    have hm : Monotone Real.tanh := monotone_of_deriv_nonneg
      (fun x => (hasDerivAt_tanh x).differentiableAt)
      (fun x => by rw [(hasDerivAt_tanh x).deriv]; positivity)
    exact hm.monotoneOn _

lemma jensen_lc (m : ℕ) (hm : 0 < m) (x : Fin m → ℝ) :
    Real.log (2 * Real.cosh (∑ k, x k)) ≤ (1 / m) * ∑ k, Real.log (2 * Real.cosh (m * x k)) := by
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have h := lc_convex.map_sum_le (t := Finset.univ) (w := fun _ : Fin m => (1 / (m:ℝ)))
    (p := fun k => (m:ℝ) * x k) (fun _ _ => by positivity) (by simp; field_simp) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  have e1 : ∑ i, 1 / (m:ℝ) * ((m:ℝ) * x i) = ∑ k, x k := by
    apply Finset.sum_congr rfl; intro k _
    rw [← mul_assoc, one_div_mul_cancel hmr.ne', one_mul]
  rw [e1, ← Finset.mul_sum] at h
  exact h

theorem holder2 (m : ℕ) (hm : 0 < m) (S : Fin m → M2) (μ : Fin m → ℝ) (hμ : ∀ k, 1 ≤ μ k)
    (hsa : ∀ k, IsSelfAdjoint (S k)) (hdet : ∀ k, (S k).det = 1)
    (htr : ∀ k, (S k).trace = (μ k : ℂ) + (μ k : ℂ)⁻¹) :
    ‖((List.ofFn S).prod).trace‖ ≤
      Real.exp ((1 / m) * ∑ k, Real.log (μ k ^ m + (μ k)⁻¹ ^ m)) := by
  set P := (List.ofFn S).prod
  have hP : P.det = 1 := by
    simp only [P]
    rw [← Matrix.coe_detMonoidHom, map_list_prod]
    apply List.prod_eq_one
    intro x hx
    simp only [List.map_ofFn, List.mem_ofFn, Function.comp_apply, Matrix.coe_detMonoidHom] at hx
    obtain ⟨k, rfl⟩ := hx
    exact hdet k
  obtain ⟨hP1, htrP⟩ := trace_le_det1 P hP
  have hμ0 : ∀ k, 0 < μ k := fun k => lt_of_lt_of_le one_pos (hμ k)
  set U := ∏ k, μ k
  have hU1 : 1 ≤ U := by
    have := Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin m => (1:ℝ)) (fun _ _ => zero_le_one)
      (fun k _ => hμ k)
    simpa using this
  have hPU : ‖P‖ ≤ U := by
    refine (List.norm_prod_le _).trans ?_
    rw [List.map_ofFn, List.prod_ofFn]
    exact Finset.prod_le_prod (fun k _ => norm_nonneg _)
      (fun k _ => norm_herm_le (S k) (hsa k) (hdet k) (μ k) (hμ k) (htr k))
  have h1 : ‖P.trace‖ ≤ U + U⁻¹ := by
    refine htrP.trans (xinv_le _ _ (by linarith) hPU ?_)
    exact (inv_le_one_of_one_le₀ hP1).trans hU1
  refine h1.trans ?_
  set x : Fin m → ℝ := fun k => Real.log (μ k)
  have hU : U = Real.exp (∑ k, x k) := by
    rw [Real.exp_sum]; exact Finset.prod_congr rfl (fun k _ => (Real.exp_log (hμ0 k)).symm)
  have h2 : U + U⁻¹ = Real.exp (Real.log (2 * Real.cosh (∑ k, x k))) := by
    rw [Real.exp_log (by have := Real.cosh_pos (∑ k, x k); positivity), Real.cosh_eq, hU, Real.exp_neg]
    ring
  rw [h2]
  apply Real.exp_le_exp.2
  refine (jensen_lc m hm x).trans (le_of_eq ?_)
  congr 1; apply Finset.sum_congr rfl; intro k _
  congr 1
  simp only [x]
  have ea : Real.exp ((m:ℝ) * Real.log (μ k)) = μ k ^ m := by
    rw [← Real.log_pow, Real.exp_log (by have := hμ0 k; positivity)]
  have eb : Real.exp (-((m:ℝ) * Real.log (μ k))) = (μ k)⁻¹ ^ m := by
    rw [Real.exp_neg, ea, inv_pow]
  rw [Real.cosh_eq, ea, eb]; ring


section Transfer
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma prod_expand (m : ℕ) (A : Fin m → Matrix ι ι ℂ) (a c : ι) :
    ((List.ofFn A).prod) a c = ∑ x : Fin m → ι, (∏ k : Fin m,
      A k ((Fin.cons a x : Fin (m+1) → ι) k.castSucc) ((Fin.cons a x : Fin (m+1) → ι) k.succ)) *
        (if (Fin.cons a x : Fin (m+1) → ι) (Fin.last m) = c then 1 else 0) := by
  induction m generalizing a with
  | zero => simp [Matrix.one_apply]
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    simp_rw [ih (fun i => A i.succ)]
    rw [← (Fin.consEquiv (fun _ : Fin (m+1) => ι)).sum_comp]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.castSucc_zero, Fin.cons_succ,
      ← Fin.succ_castSucc]
    rw [← Fin.succ_last, Fin.cons_succ, Fin.consEquiv_apply]
    ring


lemma rot_castSucc (n : ℕ) (j : Fin n) : finRotate (n+1) j.castSucc = j.succ := by
  ext; rw [finRotate_of_lt (by simp)]; simp

lemma cons_rot (n : ℕ) (x : Fin (n+1) → ι) (k : Fin (n+1)) :
    (Fin.cons (x (Fin.last n)) x : Fin (n+2) → ι) k.castSucc = x ((finRotate (n+1)).symm k) := by
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [Fin.castSucc_zero, Fin.cons_zero]
    congr 1
    first | done | (rw [Equiv.eq_symm_apply]; exact finRotate_last)
  · rw [← Fin.succ_castSucc, Fin.cons_succ]
    congr 1; rw [Equiv.eq_symm_apply]; exact rot_castSucc n j

theorem trace_cyc (n : ℕ) (A : Fin (n+1) → Matrix ι ι ℂ) :
    Matrix.trace (List.ofFn A).prod =
      ∑ s : Fin (n+1) → ι, ∏ k, A k (s k) (s (finRotate (n+1) k)) := by
  unfold Matrix.trace
  simp only [Matrix.diag, prod_expand]
  rw [Finset.sum_comm]
  have h1 : ∀ x : Fin (n+1) → ι, (∑ a : ι, (∏ k : Fin (n+1),
      A k ((Fin.cons a x : Fin (n+2) → ι) k.castSucc) ((Fin.cons a x : Fin (n+2) → ι) k.succ)) *
        (if (Fin.cons a x : Fin (n+2) → ι) (Fin.last (n+1)) = a then 1 else 0)) =
      ∏ k : Fin (n+1), A k (x ((finRotate (n+1)).symm k)) (x k) := by
    intro x
    rw [Finset.sum_eq_single (x (Fin.last n))]
    · rw [← Fin.succ_last, Fin.cons_succ, if_pos rfl, mul_one]
      apply Finset.prod_congr rfl; intro k _
      rw [cons_rot, Fin.cons_succ]
    · intro b _ hb
      rw [← Fin.succ_last, Fin.cons_succ, if_neg (Ne.symm hb), mul_zero]
    · simp
  simp_rw [h1]
  let e : (Fin (n+1) → ι) ≃ (Fin (n+1) → ι) :=
    { toFun := fun x => x ∘ (finRotate (n+1)).symm
      invFun := fun s => s ∘ (finRotate (n+1))
      left_inv := fun x => by funext k; simp
      right_inv := fun s => by funext k; simp }
  conv_rhs => rw [← e.sum_comp]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.prod_congr rfl; intro k _
  simp [e]

end Transfer


def sp (i : Fin 2) : ℝ := if i = 0 then 1 else -1

lemma sp_sq (i : Fin 2) : sp i * sp i = 1 := by unfold sp; split_ifs <;> norm_num

def Tm (K : ℝ) : M2 := Matrix.of fun i j => ((Real.exp (K * sp i * sp j) : ℝ) : ℂ)
def Dm (c : ℝ) : M2 := Matrix.diagonal fun i => ((Real.exp (c * sp i) : ℝ) : ℂ)

def Zr (K : ℝ) (n : ℕ) (a : Fin (n+1) → ℝ) : ℝ :=
  ∑ s : Fin (n+1) → Fin 2, Real.exp (∑ k, K * sp (s k) * sp (s (finRotate (n+1) k)) + ∑ k, a k * sp (s k))

lemma DT_apply (c K : ℝ) (i j : Fin 2) :
    (Dm c * Tm K) i j = ((Real.exp (c * sp i) * Real.exp (K * sp i * sp j) : ℝ) : ℂ) := by
  simp only [Dm, Tm, Matrix.diagonal_mul, Matrix.of_apply]; push_cast; ring

lemma Zr_trace (K : ℝ) (n : ℕ) (a : Fin (n+1) → ℝ) :
    ((Zr K n a : ℝ) : ℂ) = Matrix.trace (List.ofFn (fun k => Dm (a k) * Tm K)).prod := by
  rw [trace_cyc]
  unfold Zr
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl; intro s _
  simp_rw [DT_apply]
  rw [← Complex.ofReal_prod]
  congr 1
  rw [Real.exp_add, Real.exp_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro k _
  ring

def al (K : ℝ) : ℝ := (Real.sqrt (2 * Real.cosh K) + Real.sqrt (2 * Real.sinh K)) / 2
def be (K : ℝ) : ℝ := (Real.sqrt (2 * Real.cosh K) - Real.sqrt (2 * Real.sinh K)) / 2

lemma al_be (K : ℝ) (hK : 0 ≤ K) :
    al K ^ 2 + be K ^ 2 = Real.exp K ∧ 2 * al K * be K = Real.exp (-K) ∧
      al K ^ 2 - be K ^ 2 = Real.sqrt (2 * Real.cosh K) * Real.sqrt (2 * Real.sinh K) := by
  have hc : 0 ≤ 2 * Real.cosh K := by have := Real.cosh_pos K; positivity
  have hs : 0 ≤ 2 * Real.sinh K := by have := Real.sinh_nonneg_iff.2 hK; positivity
  have h1 := Real.sq_sqrt hc
  have h2 := Real.sq_sqrt hs
  unfold al be
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [Real.cosh_add_sinh K]
  · have : Real.exp (-K) = Real.cosh K - Real.sinh K := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    rw [this]; nlinarith
  · ring

def tm (K : ℝ) : M2 := Matrix.of fun i j => if i = j then ((al K : ℝ) : ℂ) else ((be K : ℝ) : ℂ)

lemma tm_sq (K : ℝ) (hK : 0 ≤ K) : tm K * tm K = Tm K := by
  obtain ⟨h1, h2, -⟩ := al_be K hK
  have h1c : ((al K : ℝ) : ℂ) ^ 2 + ((be K : ℝ) : ℂ) ^ 2 = Complex.exp K := by
    rw [← Complex.ofReal_exp, ← h1]; push_cast; ring
  have h2c : 2 * ((al K : ℝ) : ℂ) * ((be K : ℝ) : ℂ) = Complex.exp (-K) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← h2]; push_cast; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tm, Tm, Matrix.mul_apply, Fin.sum_univ_two, sp] <;> push_cast <;>
    first | linear_combination h1c | linear_combination h2c


def Sm (K c : ℝ) : M2 := tm K * Dm c * tm K

def dl (K : ℝ) : ℝ := 4 * Real.cosh K * Real.sinh K

lemma dl_pos (K : ℝ) (hK : 0 < K) : 0 < dl K := by
  unfold dl; have := Real.cosh_pos K; have := Real.sinh_pos_iff.2 hK; positivity

lemma det_tm (K : ℝ) : (tm K).det = ((al K ^ 2 - be K ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]; simp [tm]; push_cast; ring

lemma det_Sm (K c : ℝ) (hK : 0 ≤ K) : (Sm K c).det = ((dl K : ℝ) : ℂ) := by
  obtain ⟨-, -, h3⟩ := al_be K hK
  have hc : 0 ≤ 2 * Real.cosh K := by have := Real.cosh_pos K; positivity
  have hs : 0 ≤ 2 * Real.sinh K := by have := Real.sinh_nonneg_iff.2 hK; positivity
  unfold Sm
  rw [Matrix.det_mul, Matrix.det_mul, det_tm]
  have hD : (Dm c).det = 1 := by
    simp only [Dm, Matrix.det_diagonal, Fin.prod_univ_two, sp]
    simp only [if_pos rfl, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, if_false]
    rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
  rw [hD, h3]
  unfold dl
  have e : (Real.sqrt (2 * Real.cosh K) * Real.sqrt (2 * Real.sinh K)) ^ 2 = 4 * Real.cosh K * Real.sinh K := by
    rw [mul_pow, Real.sq_sqrt hc, Real.sq_sqrt hs]; ring
  rw [← e]; push_cast; ring

lemma trace_Sm (K c : ℝ) (hK : 0 ≤ K) :
    (Sm K c).trace = ((Real.exp K * (Real.exp c + Real.exp (-c)) : ℝ) : ℂ) := by
  obtain ⟨h1, -, -⟩ := al_be K hK
  have h1c : ((al K : ℝ) : ℂ) ^ 2 + ((be K : ℝ) : ℂ) ^ 2 = Complex.exp K := by
    rw [← Complex.ofReal_exp, ← h1]; push_cast; ring
  rw [Matrix.trace_fin_two]
  simp [Sm, tm, Dm, Matrix.mul_apply, Fin.sum_univ_two, sp]
  linear_combination (Complex.exp c + Complex.exp (-c)) * h1c

lemma sa_Sm (K c : ℝ) : IsSelfAdjoint (Sm K c) := by
  have htm : IsSelfAdjoint (tm K) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [tm, Matrix.star_apply]
  have hD : IsSelfAdjoint (Dm c) := by
    unfold Dm
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    ext i; simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  unfold Sm
  have := hD.conjugate (tm K)
  rwa [htm.star_eq] at this


lemma conj_list (K : ℝ) (hK : 0 ≤ K) (l : List ℝ) :
    tm K * (l.map (fun c => Dm c * Tm K)).prod = (l.map (fun c => Sm K c)).prod * tm K := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← tm_sq K hK]
    calc tm K * (Dm c * (tm K * tm K) * (List.map (fun c => Dm c * (tm K * tm K)) l).prod)
        = (tm K * Dm c * tm K) * (tm K * (List.map (fun c => Dm c * (tm K * tm K)) l).prod) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [tm_sq K hK, ih]; unfold Sm; simp only [Matrix.mul_assoc]

lemma trace_conj (K : ℝ) (hK : 0 < K) (l : List ℝ) :
    Matrix.trace (l.map (fun c => Dm c * Tm K)).prod = Matrix.trace (l.map (fun c => Sm K c)).prod := by
  have hdet : IsUnit (tm K).det := by
    rw [det_tm, isUnit_iff_ne_zero]
    obtain ⟨-, -, h3⟩ := al_be K hK.le
    rw [h3]
    have hc : 0 < 2 * Real.cosh K := by have := Real.cosh_pos K; positivity
    have hs : 0 < 2 * Real.sinh K := by have := Real.sinh_pos_iff.2 hK; positivity
    exact_mod_cast (mul_pos (Real.sqrt_pos.2 hc) (Real.sqrt_pos.2 hs)).ne'
  set PW := (l.map (fun c => Dm c * Tm K)).prod
  set PS := (l.map (fun c => Sm K c)).prod
  have h := conj_list K hK.le l
  have e : PW = (tm K)⁻¹ * (PS * tm K) := by
    rw [← h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  rw [e, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

lemma prod_smul (r : ℂ) (l : List M2) :
    (l.map (fun X => r • X)).prod = r ^ l.length • l.prod := by
  induction l with
  | nil => simp
  | cons X l ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.length_cons, pow_succ]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]


def rr (K : ℝ) : ℝ := Real.sqrt (dl K)
def Sh (K c : ℝ) : M2 := (((rr K)⁻¹ : ℝ) : ℂ) • Sm K c
def tau (K c : ℝ) : ℝ := Real.exp K * (Real.exp c + Real.exp (-c)) / rr K
def mu (K c : ℝ) : ℝ := (tau K c + Real.sqrt (tau K c ^ 2 - 4)) / 2

lemma rr_pos (K : ℝ) (hK : 0 < K) : 0 < rr K := Real.sqrt_pos.2 (dl_pos K hK)

lemma Sm_eq (K c : ℝ) (hK : 0 < K) : Sm K c = ((rr K : ℝ) : ℂ) • Sh K c := by
  unfold Sh; rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (rr_pos K hK).ne', Complex.ofReal_one,
    one_smul]

lemma det_Sh (K c : ℝ) (hK : 0 < K) : (Sh K c).det = 1 := by
  unfold Sh
  rw [Matrix.det_smul, det_Sm K c hK.le, Fintype.card_fin]
  have h := Real.sq_sqrt (dl_pos K hK).le
  have hr := rr_pos K hK
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
  norm_cast
  unfold rr at hr ⊢
  rw [inv_pow, h, inv_mul_cancel₀ (dl_pos K hK).ne']

lemma tau_ge (K c : ℝ) (hK : 0 < K) : 2 ≤ tau K c := by
  unfold tau
  have hr := rr_pos K hK
  rw [le_div_iff₀ hr]
  have h1 : 2 ≤ Real.exp c + Real.exp (-c) := by
    have := Real.cosh_eq c; have := Real.one_le_cosh c; linarith
  have h2 : rr K ≤ Real.exp K := by
    unfold rr
    rw [Real.sqrt_le_left (Real.exp_pos K).le]
    unfold dl
    have e : 4 * Real.cosh K * Real.sinh K = Real.exp K ^ 2 - Real.exp (-K) ^ 2 := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    rw [e]; nlinarith [Real.exp_pos (-K)]
  nlinarith [Real.exp_pos K]

lemma mu_props (K c : ℝ) (hK : 0 < K) : 1 ≤ mu K c ∧ mu K c + (mu K c)⁻¹ = tau K c := by
  have ht := tau_ge K c hK
  have hs := Real.sq_sqrt (show 0 ≤ tau K c ^ 2 - 4 by nlinarith)
  have hs0 := Real.sqrt_nonneg (tau K c ^ 2 - 4)
  unfold mu
  have hpos : 0 < (tau K c + Real.sqrt (tau K c ^ 2 - 4)) / 2 := by linarith
  refine ⟨by linarith, ?_⟩
  have hinv : ((tau K c + Real.sqrt (tau K c ^ 2 - 4)) / 2)⁻¹ = (tau K c - Real.sqrt (tau K c ^ 2 - 4)) / 2 := by
    apply inv_eq_of_mul_eq_one_right
    nlinarith
  rw [hinv]; ring

lemma trace_Sh (K c : ℝ) (hK : 0 < K) :
    (Sh K c).trace = ((mu K c : ℝ) : ℂ) + ((mu K c : ℝ) : ℂ)⁻¹ := by
  have h := (mu_props K c hK).2
  have e : (Sh K c).trace = ((tau K c : ℝ) : ℂ) := by
    unfold Sh tau
    rw [Matrix.trace_smul, trace_Sm K c hK.le, smul_eq_mul, ← Complex.ofReal_mul]
    congr 1; field_simp
  rw [e, ← h]; push_cast; ring


lemma Zr_eq_Sh (K : ℝ) (hK : 0 < K) (n : ℕ) (a : Fin (n+1) → ℝ) :
    ((Zr K n a : ℝ) : ℂ) = ((rr K ^ (n+1) : ℝ) : ℂ) *
      Matrix.trace (List.ofFn (fun k => Sh K (a k))).prod := by
  rw [Zr_trace]
  have e1 : List.ofFn (fun k => Dm (a k) * Tm K) = (List.ofFn a).map (fun c => Dm c * Tm K) := by
    rw [List.map_ofFn]; rfl
  rw [e1, trace_conj K hK]
  have e2 : (List.ofFn a).map (fun c => Sm K c) =
      (List.ofFn (fun k => Sh K (a k))).map (fun X => ((rr K : ℝ) : ℂ) • X) := by
    rw [List.map_ofFn, List.map_ofFn]; congr 1; funext k; simp [Function.comp, Sm_eq K _ hK]
  rw [e2, prod_smul, Matrix.trace_smul, List.length_ofFn, smul_eq_mul]
  push_cast; ring

lemma Zr_const (K : ℝ) (hK : 0 < K) (n : ℕ) (c : ℝ) :
    Zr K n (fun _ => c) = rr K ^ (n+1) * (mu K c ^ (n+1) + (mu K c)⁻¹ ^ (n+1)) := by
  have h := Zr_eq_Sh K hK n (fun _ => c)
  have e : (List.ofFn (fun _ : Fin (n+1) => Sh K c)).prod = Sh K c ^ (n+1) := by
    rw [List.ofFn_const, List.prod_replicate]
  rw [e, trace_pow (Sh K c) (det_Sh K c hK) _ (by
      have := (mu_props K c hK).1; exact_mod_cast (show mu K c ≠ 0 by linarith)) (trace_Sh K c hK)] at h
  apply Complex.ofReal_injective
  rw [h]; push_cast; ring

theorem discrete_holder (K : ℝ) (hK : 0 < K) (n : ℕ) (a : Fin (n+1) → ℝ) :
    Zr K n a ≤ Real.exp ((1 / ((n+1 : ℕ) : ℝ)) * ∑ k, Real.log (Zr K n (fun _ => a k))) := by
  have hm : 0 < n + 1 := Nat.succ_pos n
  have hr := rr_pos K hK
  have hZ := Zr_eq_Sh K hK n a
  have hH := holder2 (n+1) hm (fun k => Sh K (a k)) (fun k => mu K (a k)) (fun k => (mu_props K _ hK).1)
    (fun k => by
      unfold Sh; exact IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) (sa_Sm K _))
    (fun k => det_Sh K _ hK) (fun k => trace_Sh K _ hK)
  have hZle : Zr K n a ≤ rr K ^ (n+1) * ‖Matrix.trace (List.ofFn (fun k => Sh K (a k))).prod‖ := by
    have := congrArg norm hZ
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (pow_pos hr _)] at this
    rw [← this]; exact le_abs_self _
  refine hZle.trans ?_
  have hlog : ∀ k, Real.log (Zr K n (fun _ => a k)) =
      ((n+1 : ℕ) : ℝ) * Real.log (rr K) + Real.log (mu K (a k) ^ (n+1) + (mu K (a k))⁻¹ ^ (n+1)) := by
    intro k
    rw [Zr_const K hK n, Real.log_mul (pow_pos hr _).ne' (by
      have := (mu_props K (a k) hK).1; positivity), Real.log_pow]
  simp_rw [hlog]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_add, ← mul_assoc, one_div_mul_cancel (by positivity : ((n+1 : ℕ) : ℝ) ≠ 0), one_mul, Real.exp_add]
  rw [show Real.exp (((n+1 : ℕ) : ℝ) * Real.log (rr K)) = rr K ^ (n+1) by
    rw [← Real.log_pow, Real.exp_log (pow_pos hr _)]]
  exact mul_le_mul_of_nonneg_left hH (pow_pos hr _).le

end TFIMPhaseDiagram.Classical.K57

namespace TFIMPhaseDiagram.Classical.K57B
open TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.K57 MeasureTheory

lemma neg_one_pow_pm (c : ℕ) : (-1 : ℝ) ^ c = 1 ∨ (-1 : ℝ) ^ c = -1 := by
  rcases Nat.even_or_odd c with h | h
  · left; exact h.neg_one_pow
  · right; exact h.neg_one_pow

lemma pathValue_spin (σ : PathData) (t : ℝ) : pathValue σ t = spin (pathBits σ t) := by
  unfold pathBits pathValue
  rcases neg_one_pow_pm ((Finset.range σ.1).filter (fun k => σ.2.2 k ≤ t)).card with h | h <;>
    rw [h] <;> cases σ.2.1 <;> simp [spin] <;> norm_num

lemma meas_card' {ι : Type} (s : Finset ι) (t : ℝ) :
    Measurable (fun u : ι → ℝ => (s.filter (fun j => u j ≤ t)).card) := by
  have : (fun u : ι → ℝ => (s.filter (fun j => u j ≤ t)).card) =
      fun u => ∑ j ∈ s, (if u j ≤ t then 1 else 0) := by
    funext u; rw [Finset.card_filter]
  rw [this]
  exact Finset.measurable_sum _ (fun j _ => Measurable.ite
    (measurableSet_le (measurable_pi_apply j) measurable_const) measurable_const measurable_const)

lemma pathValue_meas' (t : ℝ) : Measurable (fun σ : PathData => pathValue σ t) := by
  apply measurable_from_prod_countable_right
  intro d
  unfold pathValue
  simp only
  apply Measurable.mul
  · exact (measurable_of_countable (fun b : Bool => spin b)).comp measurable_fst
  · exact (measurable_of_countable (fun n : ℕ => (-1 : ℝ) ^ n)).comp
      ((meas_card' (Finset.range d) t).comp measurable_snd)

lemma discretize_meas' (M : ℕ) : Measurable (discretize M) := by
  apply measurable_pi_lambda
  intro k
  apply measurable_to_bool
  have : (fun σ : PathData => discretize M σ k) ⁻¹' {true} = {σ | pathValue σ (k.val / (M:ℝ)) < 0} := by
    ext σ; simp [discretize, pathBits]
  rw [this]
  exact measurableSet_lt (pathValue_meas' _) measurable_const


lemma spin_eq (b : Bool) : spin b = sp (finTwoEquiv.symm b) := by
  cases b
  · have : finTwoEquiv.symm false = 0 := by decide
    rw [this]; simp [spin, sp]
  · have : finTwoEquiv.symm true = 1 := by decide
    rw [this]; simp [spin, sp]

lemma next_eq (n : ℕ) (k : Fin (n+1)) : next k = finRotate (n+1) k := by
  ext; simp [next, finRotate_apply, Fin.val_add]

def Zb (K : ℝ) (n : ℕ) (a : Fin (n+1) → ℝ) : ℝ :=
  ∑ s : Fin (n+1) → Bool, Real.exp (∑ k, K * spin (s k) * spin (s (next k)) + ∑ k, a k * spin (s k))

lemma Zb_eq (K : ℝ) (n : ℕ) (a : Fin (n+1) → ℝ) : Zb K n a = Zr K n a := by
  unfold Zb Zr
  let e : (Fin (n+1) → Bool) ≃ (Fin (n+1) → Fin 2) := Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl; intro s _
  simp only [e, Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Function.comp, id]
  simp_rw [spin_eq, next_eq]


lemma finiteLaw_int {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : A → ℝ) (hp : ∀ x, 0 ≤ p x) (G : A → ℝ) :
    ∫ x, G x ∂(finiteLaw p) = ∑ x, p x * G x := by
  unfold finiteLaw
  rw [integral_finsetSum_measure (fun i _ =>
    (Integrable.of_finite (μ := Measure.dirac i)).smul_measure ENNReal.ofReal_ne_top)]
  apply Finset.sum_congr rfl; intro x _
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp x), smul_eq_mul]

lemma pcw_eq (η : ℝ) (hη : η ≠ 0) (n : ℕ) (s : Spins (n+1)) :
    pathCycleWeight η false (fun _ => Field.finite 0) s =
      Real.exp (∑ k, coupling (n+1) η * spin (s k) * spin (s (next k))) := by
  unfold pathCycleWeight
  rw [if_neg hη]
  unfold cycleWeight
  rw [if_pos (show compatible (fun _ => Field.finite 0) s from fun k => trivial)]
  unfold cycleEnergy fieldEnergy signedCoupling
  simp

theorem disc_expect (η : ℝ) (hη : 0 < η) (n : ℕ) (hn : 2 ≤ n) (a : Fin (n+1) → ℝ) :
    ∫ σ, Real.exp (∑ k : Fin (n+1), a k * pathValue σ ((k : ℕ) / ((n+1 : ℕ) : ℝ))) ∂pathLaw η false =
      Zr (coupling (n+1) η) n a / Zr (coupling (n+1) η) n 0 := by
  set G : Spins (n+1) → ℝ := fun s => Real.exp (∑ k, a k * spin (s k))
  have hG : (fun σ => Real.exp (∑ k : Fin (n+1), a k * pathValue σ ((k : ℕ) / ((n+1 : ℕ) : ℝ)))) =
      G ∘ discretize (n+1) := by
    funext σ; simp only [G, Function.comp, discretize, pathValue_spin]
  rw [hG]
  show ∫ σ, G (discretize (n+1) σ) ∂pathLaw η false = _
  rw [← integral_map (discretize_meas' _).aemeasurable
    (measurable_of_finite G).aestronglyMeasurable, prop_7 (n+1) (by omega) η hη.le false]
  unfold pathCycleLaw pathCycleProb normalize
  have hW : ∀ s, pathCycleWeight η false (fun _ => Field.finite 0) s =
      Real.exp (∑ k, coupling (n+1) η * spin (s k) * spin (s (next k))) := pcw_eq η hη.ne' n
  simp_rw [hW]
  rw [finiteLaw_int _ (fun x => div_nonneg (Real.exp_pos _).le
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le))]
  rw [← Zb_eq, ← Zb_eq]
  unfold Zb
  simp only [G, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl; intro s _
  rw [Real.exp_add]; ring


lemma coupling_pos (M : ℕ) (hM : 0 < M) (η : ℝ) (hη : 0 < η) : 0 < coupling M η := by
  unfold coupling
  have hx : 0 < η / M := div_pos hη (by exact_mod_cast hM)
  have hs := Real.sinh_pos_iff.2 hx
  have hlt : Real.sinh (η / M) < Real.cosh (η / M) := Real.sinh_lt_cosh _
  have : 1 < Real.cosh (η / M) / Real.sinh (η / M) := by rw [one_lt_div hs]; exact hlt
  have := Real.log_pos this
  linarith

lemma Zr_pos (K : ℝ) (n : ℕ) (a : Fin (n+1) → ℝ) : 0 < Zr K n a :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem disc_ineq (η : ℝ) (hη : 0 < η) (n : ℕ) (hn : 2 ≤ n) (a : Fin (n+1) → ℝ) :
    Real.log (∫ σ, Real.exp (∑ k : Fin (n+1), a k * pathValue σ ((k : ℕ) / ((n+1 : ℕ) : ℝ))) ∂pathLaw η false) ≤
      (1 / ((n+1 : ℕ) : ℝ)) * ∑ k : Fin (n+1), Real.log (∫ σ, Real.exp (∑ j : Fin (n+1),
        a k * pathValue σ ((j : ℕ) / ((n+1 : ℕ) : ℝ))) ∂pathLaw η false) := by
  set K := coupling (n+1) η
  have hK : 0 < K := coupling_pos (n+1) (Nat.succ_pos n) η hη
  rw [disc_expect η hη n hn a]
  have hc : ∀ k : Fin (n+1), ∫ σ, Real.exp (∑ j : Fin (n+1), a k * pathValue σ ((j : ℕ) / ((n+1 : ℕ) : ℝ)))
      ∂pathLaw η false = Zr K n (fun _ => a k) / Zr K n 0 := fun k => disc_expect η hη n hn (fun _ => a k)
  simp_rw [hc]
  have h0 := Zr_pos K n 0
  rw [Real.log_div (Zr_pos K n a).ne' h0.ne']
  simp_rw [Real.log_div (Zr_pos K n _).ne' h0.ne']
  have hd := discrete_holder K hK n a
  have hl := Real.log_le_log (Zr_pos K n a) hd
  rw [Real.log_exp] at hl
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_sub, ← mul_assoc, one_div_mul_cancel (by positivity : ((n+1 : ℕ) : ℝ) ≠ 0), one_mul]
  linarith

end TFIMPhaseDiagram.Classical.K57B

end K57sec

namespace TFIMPhaseDiagram.Classical.K57C
open TFIMPhaseDiagram.Classical MeasureTheory Filter Topology

def stepf (f : ℝ → ℝ) (M : ℕ) (t : ℝ) : ℝ := f ((⌊t * M⌋ : ℝ) / M)

lemma floor_eq_on (M : ℕ) (hM : 0 < M) (k : ℕ) (t : ℝ)
    (ht : t ∈ Set.Ico ((k : ℝ) / M) (((k : ℝ) + 1) / M)) : ⌊t * M⌋ = (k : ℤ) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  rw [Int.floor_eq_iff]
  obtain ⟨h1, h2⟩ := ht
  rw [div_le_iff₀ hMr] at h1
  rw [lt_div_iff₀ hMr] at h2
  push_cast; constructor <;> linarith

lemma Ico_union (M : ℕ) (hM : 0 < M) :
    Set.Ico (0 : ℝ) 1 = ⋃ k ∈ (Finset.range M), Set.Ico ((k : ℝ) / M) (((k : ℝ) + 1) / M) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  ext t
  simp only [Set.mem_Ico, Set.mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨⌊t * M⌋₊, ?_, ?_, ?_⟩
    · have : t * M < M := by nlinarith
      exact_mod_cast (Nat.floor_lt (by positivity)).2 (by exact_mod_cast this)
    · rw [div_le_iff₀ hMr]; exact Nat.floor_le (by positivity)
    · rw [lt_div_iff₀ hMr]; exact Nat.lt_floor_add_one _
  · rintro ⟨k, hk, h1, h2⟩
    have hk' : (k : ℝ) + 1 ≤ M := by exact_mod_cast hk
    constructor
    · exact le_trans (by positivity) h1
    · calc t < ((k : ℝ) + 1) / M := h2
        _ ≤ 1 := by rw [div_le_one hMr]; exact hk'

lemma riemann_eq (f : ℝ → ℝ) (B : ℝ) (hB : ∀ t, |f t| ≤ B) (hf : Measurable f) (M : ℕ) (hM : 0 < M) :
    (1 / (M : ℝ)) * ∑ k : Fin M, f (k.val / M) = ∫ t in Set.Icc (0 : ℝ) 1, stepf f M t := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hmeas : Measurable (stepf f M) := by
    unfold stepf
    exact hf.comp (((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
      (Int.measurable_floor.comp (measurable_id.mul_const _))).div_const _)
  rw [integral_Icc_eq_integral_Ico, Ico_union M hM]
  rw [integral_biUnion_finset]
  · rw [Fin.sum_univ_eq_sum_range (fun k => f (k / M)), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [setIntegral_congr_fun measurableSet_Ico (g := fun _ => f (k / M)) (fun t ht => by
      simp only [stepf]; rw [floor_eq_on M hM k t ht]; simp)]
    rw [setIntegral_const, Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (by
      rw [sub_nonneg]; gcongr; linarith), smul_eq_mul]
    congr 1; field_simp; ring
  · intro k _; exact measurableSet_Ico
  · intro k _ j _ hkj
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    intro t h1 h2
    have := floor_eq_on M hM k t h1
    rw [floor_eq_on M hM j t h2] at this
    exact hkj (by exact_mod_cast this.symm)
  · intro k _
    refine Measure.integrableOn_of_bounded (M := B) ?_ hmeas.aestronglyMeasurable ?_
    · simp
    · exact Eventually.of_forall (fun t => by rw [Real.norm_eq_abs]; exact hB _)



theorem riemann_lc (f : ℝ → ℝ) (B : ℝ) (hB : ∀ t, |f t| ≤ B) (hf : Measurable f) (S : Finset ℝ)
    (hlc : ∀ t, 0 ≤ t → t < 1 → t ∉ S → ContinuousWithinAt f (Set.Iic t) t) :
    Tendsto (fun M : ℕ => (1 / (M : ℝ)) * ∑ k : Fin M, f (k.val / M)) atTop
      (𝓝 (∫ t in Set.Icc (0 : ℝ) 1, f t)) := by
  have hmeas : ∀ M : ℕ, Measurable (stepf f M) := fun M => by
    unfold stepf
    exact hf.comp (((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
      (Int.measurable_floor.comp (measurable_id.mul_const _))).div_const _)
  have heq : (fun M : ℕ => ∫ t in Set.Icc (0 : ℝ) 1, stepf f M t) =ᶠ[atTop]
      (fun M : ℕ => (1 / (M : ℝ)) * ∑ k : Fin M, f (k.val / M)) := by
    filter_upwards [eventually_ge_atTop 1] with M hM
    exact (riemann_eq f B hB hf M hM).symm
  refine Tendsto.congr' heq ?_
  apply tendsto_integral_of_dominated_convergence (fun _ => B)
  · intro M; exact (hmeas M).aestronglyMeasurable
  · exact integrable_const B
  · intro M; exact Eventually.of_forall (fun t => by rw [Real.norm_eq_abs]; exact hB _)
  · have hnull : volume ((S : Set ℝ) ∪ {1}) = 0 :=
      ((S.finite_toSet).union (Set.finite_singleton 1)).measure_zero volume
    have hae : ∀ᵐ t ∂volume, t ∉ (S : Set ℝ) ∪ {1} := measure_eq_zero_iff_ae_notMem.1 hnull
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hae] with t ht hIcc
    simp only [Set.mem_union, Finset.mem_coe, Set.mem_singleton_iff, not_or] at ht
    have ht1 : t < 1 := lt_of_le_of_ne hIcc.2 ht.2
    have hg : Tendsto (fun M : ℕ => (⌊t * M⌋ : ℝ) / M) atTop (𝓝[≤] t) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have hlo : Tendsto (fun M : ℕ => t - 1 / (M : ℝ)) atTop (𝓝 t) := by
          have h0 : Tendsto (fun M : ℕ => 1 / (M : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
          have := (tendsto_const_nhds (x := t)).sub h0
          simpa using this
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
        · filter_upwards [eventually_ge_atTop 1] with M hM
          have hMr : (0 : ℝ) < M := by exact_mod_cast hM
          rw [le_div_iff₀ hMr]
          have := Int.sub_one_lt_floor (t * M)
          have e : (t - 1 / (M:ℝ)) * M = t * M - 1 := by field_simp
          rw [e]; linarith
        · filter_upwards [eventually_ge_atTop 1] with M hM
          have hMr : (0 : ℝ) < M := by exact_mod_cast hM
          rw [div_le_iff₀ hMr]; exact Int.floor_le _
      · filter_upwards [eventually_ge_atTop 1] with M hM
        have hMr : (0 : ℝ) < M := by exact_mod_cast hM
        show (⌊t * M⌋ : ℝ) / M ≤ t
        rw [div_le_iff₀ hMr]; exact Int.floor_le _
    exact (hlc t hIcc.1 ht1 ht.1).tendsto.comp hg


lemma pv_left_const (σ : PathData) (t : ℝ) (ht : t ∉ (Finset.range σ.1).image σ.2.2) :
    ∀ᶠ s in 𝓝[≤] t, pathValue σ s = pathValue σ t := by
  have hk : ∀ k ∈ Finset.range σ.1, ∀ᶠ s in 𝓝[≤] t, (σ.2.2 k ≤ s ↔ σ.2.2 k ≤ t) := by
    intro k hkr
    have hne : σ.2.2 k ≠ t := fun h => ht (Finset.mem_image.2 ⟨k, hkr, h⟩)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ∀ᶠ s in 𝓝[≤] t, σ.2.2 k < s :=
        (eventually_gt_nhds hlt).filter_mono nhdsWithin_le_nhds
      filter_upwards [this] with s hs
      exact ⟨fun _ => hlt.le, fun _ => hs.le⟩
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ⟨fun h => absurd (h.trans hs) (not_le.2 hgt), fun h => absurd h (not_le.2 hgt)⟩
  have hall := (Finset.eventually_all (Finset.range σ.1)).2 hk
  filter_upwards [hall] with s hs
  unfold pathValue
  rw [Finset.filter_congr (fun k hkr => hs k hkr)]

lemma pv_bound (σ : PathData) (t : ℝ) : |pathValue σ t| ≤ 1 := (Supplement.P30.pathValue_abs σ t).le

lemma riemann_path (h : ℝ → ℝ) (hc : Continuous h) (B : ℝ) (hB : ∀ t, |h t| ≤ B) (σ : PathData) :
    Tendsto (fun M : ℕ => (1 / (M : ℝ)) * ∑ k : Fin M, h (k.val / M) * pathValue σ (k.val / M)) atTop
      (𝓝 (∫ t in Set.Icc (0 : ℝ) 1, h t * pathValue σ t)) := by
  apply riemann_lc (fun t => h t * pathValue σ t) B _ _ ((Finset.range σ.1).image σ.2.2)
  · intro t _ _ ht
    apply ContinuousWithinAt.mul hc.continuousWithinAt
    exact tendsto_const_nhds.congr' ((pv_left_const σ t ht).mono fun s hs => hs.symm)
  · intro t; rw [abs_mul]
    have h1 := pv_bound σ t
    have h2 := hB t
    nlinarith [abs_nonneg (h t), abs_nonneg (pathValue σ t)]
  · exact hc.measurable.mul (Supplement.P26F.pathValue_joint.comp (measurable_const.prodMk measurable_id))


lemma exp_lip (u v B : ℝ) (hu : u ≤ B) (hv : v ≤ B) : |Real.exp u - Real.exp v| ≤ Real.exp B * |u - v| := by
  wlog huv : v ≤ u generalizing u v
  · rw [abs_sub_comm, abs_sub_comm u]; exact this v u hv hu (le_of_not_ge huv)
  rw [abs_of_nonneg (by linarith [Real.exp_le_exp.2 huv]), abs_of_nonneg (by linarith)]
  have h1 : Real.exp u - Real.exp v = Real.exp u * (1 - Real.exp (v - u)) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
  have h2 : 1 - Real.exp (v - u) ≤ u - v := by linarith [Real.add_one_le_exp (v - u)]
  have h3 : 0 ≤ 1 - Real.exp (v - u) := by
    have := Real.exp_le_one_iff.2 (show v - u ≤ 0 by linarith); linarith
  rw [h1]
  calc Real.exp u * (1 - Real.exp (v - u)) ≤ Real.exp B * (1 - Real.exp (v - u)) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hu) h3
    _ ≤ Real.exp B * (u - v) := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le

lemma log_lip (x y B : ℝ) (hx : Real.exp (-B) ≤ x) (hy : Real.exp (-B) ≤ y) :
    |Real.log x - Real.log y| ≤ Real.exp B * |x - y| := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos _) hy
  have key : ∀ a b : ℝ, Real.exp (-B) ≤ a → 0 < a → 0 < b → Real.log b - Real.log a ≤ Real.exp B * |b - a| := by
    intro a b ha ha0 hb0
    have := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    rw [Real.log_div hb0.ne' ha0.ne'] at this
    have e : b / a - 1 = (b - a) / a := by field_simp
    rw [e] at this
    have hinv : 1 / a ≤ Real.exp B := by
      rw [div_le_iff₀ ha0]
      have := mul_le_mul_of_nonneg_left ha (Real.exp_pos B).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this; linarith
    calc Real.log b - Real.log a ≤ (b - a) / a := this
      _ ≤ |b - a| / a := div_le_div_of_nonneg_right (le_abs_self _) ha0.le
      _ = |b - a| * (1 / a) := by ring
      _ ≤ |b - a| * Real.exp B := mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
      _ = _ := by ring
  rw [abs_le]; constructor
  · have := key x y hx hx0 hy0; rw [abs_sub_comm] at this; linarith
  · exact key y x hy hy0 hx0


def RS (h : ℝ → ℝ) (M : ℕ) (σ : PathData) : ℝ :=
  (1 / (M : ℝ)) * ∑ k : Fin M, h (k.val / M) * pathValue σ (k.val / M)

def IF (h : ℝ → ℝ) (σ : PathData) : ℝ := ∫ t in Set.Icc (0:ℝ) 1, h t * pathValue σ t

def lam (η c : ℝ) : ℝ := Real.log (Real.cosh (Real.sqrt (η ^ 2 + c ^ 2)) / Real.cosh η)

lemma RS_meas (h : ℝ → ℝ) (M : ℕ) : Measurable (RS h M) := by
  unfold RS
  exact measurable_const.mul (Finset.measurable_sum _ fun k _ =>
    measurable_const.mul (K57B.pathValue_meas' _))

lemma RS_bound (h : ℝ → ℝ) (B : ℝ) (hB : ∀ t, |h t| ≤ B) (M : ℕ) (σ : PathData) : |RS h M σ| ≤ B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  unfold RS
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM; simp [hB0]
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  rw [abs_mul, abs_of_pos (by positivity)]
  have : |∑ k : Fin M, h (k.val / M) * pathValue σ (k.val / M)| ≤ M * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k : Fin M, |h (k.val / M) * pathValue σ (k.val / M)| ≤ ∑ _k : Fin M, B :=
          Finset.sum_le_sum fun k _ => by
            rw [abs_mul]; nlinarith [hB (k.val / M), pv_bound σ (k.val / M), abs_nonneg (h (k.val / M))]
      _ = M * B := by simp
  calc 1 / (M:ℝ) * |∑ k : Fin M, h (k.val / M) * pathValue σ (k.val / M)| ≤ 1 / M * (M * B) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = B := by field_simp

lemma IF_meas (h : ℝ → ℝ) (hm : Measurable h) : Measurable (IF h) := by
  have hj : StronglyMeasurable (fun q : PathData × ℝ => h q.2 * pathValue q.1 q.2) :=
    ((hm.comp measurable_snd).mul Supplement.P26F.pathValue_joint).stronglyMeasurable
  exact (hj.integral_prod_right (ν := volume.restrict (Set.Icc (0:ℝ) 1))).measurable

lemma IF_bound (h : ℝ → ℝ) (B : ℝ) (hB : ∀ t, |h t| ≤ B) (σ : PathData) : |IF h σ| ≤ B := by
  unfold IF
  haveI : IsFiniteMeasure (volume.restrict (Set.Icc (0:ℝ) 1)) := by infer_instance
  have hb : ∀ t, ‖h t * pathValue σ t‖ ≤ B := fun t => by
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [hB t, pv_bound σ t, abs_nonneg (h t)]
  have := norm_integral_le_of_norm_le_const (μ := volume.restrict (Set.Icc (0:ℝ) 1))
    (f := fun t => h t * pathValue σ t) (C := B) (Filter.Eventually.of_forall hb)
  rw [Real.norm_eq_abs] at this
  refine this.trans (le_of_eq ?_)
  simp [Measure.real]


lemma IF_one (σ : PathData) : IF (fun _ => 1) σ = ∫ t, pathValue σ t ∂Supplement.circleVolume := by
  unfold IF Supplement.circleVolume
  simp only [one_mul]
  exact integral_Icc_eq_integral_Ico

lemma lam_eq (η : ℝ) (hη : 0 < η) (c : ℝ) :
    Real.log (∫ σ, Real.exp (c * IF (fun _ => 1) σ) ∂pathLaw η false) = lam η c := by
  simp_rw [IF_one]
  rw [Supplement.P26F.expect_eq c η hη]; rfl

lemma lam_cont (η : ℝ) : Continuous (lam η) := by
  unfold lam
  apply Continuous.log (by fun_prop)
  intro r; exact (div_pos (Real.cosh_pos _) (Real.cosh_pos _)).ne'

lemma lam_bound (η : ℝ) (hη : 0 < η) (c : ℝ) : |lam η c| ≤ |c| := by
  have h := Supplement.P26F.cumulant_const c η hη
  unfold lam
  set R := Real.sqrt (η ^ 2 + c ^ 2)
  have hR1 : η ≤ R := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg c])
  have hR2 : R ≤ η + |c| := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_abs c, abs_nonneg c]
  have hcη := Real.cosh_pos η
  have h0 : 0 ≤ Real.log (Real.cosh R / Real.cosh η) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hcη, one_mul]
    exact Real.cosh_le_cosh.2 (by rw [abs_of_pos hη, abs_of_nonneg (hη.le.trans hR1)]; exact hR1)
  rw [abs_of_nonneg h0]
  rw [Real.log_le_iff_le_exp (div_pos (Real.cosh_pos _) hcη), div_le_iff₀ hcη]
  have h1 : Real.cosh R ≤ Real.cosh (η + |c|) :=
    Real.cosh_le_cosh.2 (by rw [abs_of_nonneg (hη.le.trans hR1), abs_of_nonneg (by positivity)]; exact hR2)
  have h2 : Real.cosh (η + |c|) ≤ Real.exp |c| * Real.cosh η := by
    rw [Real.cosh_add]
    have hs : Real.sinh η ≤ Real.cosh η := (Real.sinh_lt_cosh η).le
    have hsr : 0 ≤ Real.sinh |c| := Real.sinh_nonneg_iff.2 (abs_nonneg c)
    have he : Real.exp |c| = Real.cosh |c| + Real.sinh |c| := (Real.cosh_add_sinh _).symm
    rw [he]; nlinarith
  linarith

theorem bcf_case (η : ℝ) (hη : 0 < η) (h : ℝ → ℝ) (hc : Continuous h) (B : ℝ) (hB : ∀ t, |h t| ≤ B) :
    Real.log (∫ σ, Real.exp (IF h σ) ∂pathLaw η false) ≤ ∫ t in Set.Icc (0:ℝ) 1, lam η (h t) := by
  haveI := P26M.pathLaw_prob η hη.le false
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set ν := pathLaw η false
  -- pointwise exp bounds
  have hexpb : ∀ x : ℝ, |x| ≤ B → Real.exp (-B) ≤ Real.exp x ∧ Real.exp x ≤ Real.exp B := fun x hx =>
    ⟨Real.exp_le_exp.2 (by linarith [neg_abs_le x]), Real.exp_le_exp.2 (le_of_abs_le hx)⟩
  have hintb : ∀ f : PathData → ℝ, Measurable f → (∀ σ, |f σ| ≤ B) →
      Integrable (fun σ => Real.exp (f σ)) ν ∧ Real.exp (-B) ≤ ∫ σ, Real.exp (f σ) ∂ν := by
    intro f hf hfb
    have hI : Integrable (fun σ => Real.exp (f σ)) ν :=
      Integrable.of_bound (Real.measurable_exp.comp hf).aestronglyMeasurable (Real.exp B)
        (Filter.Eventually.of_forall fun σ => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact (hexpb _ (hfb σ)).2)
    refine ⟨hI, ?_⟩
    calc Real.exp (-B) = ∫ _σ, Real.exp (-B) ∂ν := by simp
      _ ≤ _ := integral_mono (integrable_const _) hI (fun σ => (hexpb _ (hfb σ)).1)
  -- L1 : left side converges
  have hL1 : Tendsto (fun M : ℕ => ∫ σ, Real.exp (RS h M σ) ∂ν) atTop (𝓝 (∫ σ, Real.exp (IF h σ) ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => Real.exp B)
    · intro M; exact (Real.measurable_exp.comp (RS_meas h M)).aestronglyMeasurable
    · exact integrable_const _
    · intro M; exact Filter.Eventually.of_forall fun σ => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact (hexpb _ (RS_bound h B hB M σ)).2
    · exact Filter.Eventually.of_forall fun σ =>
        (Real.continuous_exp.tendsto _).comp (by simpa [RS, IF] using riemann_path h hc B hB σ)
  have hlpos : 0 < ∫ σ, Real.exp (IF h σ) ∂ν :=
    lt_of_lt_of_le (Real.exp_pos _) (hintb _ (IF_meas h hc.measurable) (IF_bound h B hB)).2
  have hLHS := ((Real.continuousAt_log hlpos.ne').tendsto).comp hL1
  -- the constant-field discretization error
  set h1 : ℝ → ℝ := fun _ => 1 with hh1
  have hb1 : ∀ t, |h1 t| ≤ 1 := fun t => by simp [h1]
  have hdm : ∀ M, Measurable (fun σ => |RS h1 M σ - IF h1 σ|) := fun M =>
    ((RS_meas h1 M).sub (IF_meas h1 measurable_const)).abs
  have hdb : ∀ M σ, |RS h1 M σ - IF h1 σ| ≤ 2 := fun M σ => by
    have := RS_bound h1 1 hb1 M σ; have := IF_bound h1 1 hb1 σ
    have := abs_sub (RS h1 M σ) (IF h1 σ); linarith
  set δ : ℕ → ℝ := fun M => ∫ σ, |RS h1 M σ - IF h1 σ| ∂ν with hδdef
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := ν) (F := fun M σ => |RS h1 M σ - IF h1 σ|)
      (f := fun _ => (0:ℝ)) (fun _ => (2:ℝ)) (fun M => (hdm M).aestronglyMeasurable) (integrable_const _)
      (fun M => Filter.Eventually.of_forall fun σ => by rw [Real.norm_eq_abs, abs_abs]; exact hdb M σ)
      (Filter.Eventually.of_forall fun σ => by
        have hr : Tendsto (fun M => RS h1 M σ) atTop (𝓝 (IF h1 σ)) := by
          simpa [RS, IF] using riemann_path h1 continuous_const 1 hb1 σ
        have := (hr.sub_const (IF h1 σ)).abs
        simpa using this)
    simpa using this
  have hδ0 : ∀ M, 0 ≤ δ M := fun M => integral_nonneg fun σ => abs_nonneg _
  have hunif : ∀ (M : ℕ) (c : ℝ), |c| ≤ B →
      |Real.log (∫ σ, Real.exp (c * RS h1 M σ) ∂ν) - lam η c| ≤ Real.exp B * (Real.exp B * B * δ M) := by
    intro M c hcB
    rw [← lam_eq η hη c]
    have hf1 : ∀ σ, |c * RS h1 M σ| ≤ B := fun σ => by
      rw [abs_mul]; nlinarith [RS_bound h1 1 hb1 M σ, abs_nonneg c, abs_nonneg (RS h1 M σ)]
    have hf2 : ∀ σ, |c * IF h1 σ| ≤ B := fun σ => by
      rw [abs_mul]; nlinarith [IF_bound h1 1 hb1 σ, abs_nonneg c, abs_nonneg (IF h1 σ)]
    obtain ⟨i1, l1⟩ := hintb _ (measurable_const.mul (RS_meas h1 M)) hf1
    obtain ⟨i2, l2⟩ := hintb _ (measurable_const.mul (IF_meas h1 measurable_const)) hf2
    refine (log_lip _ _ B l1 l2).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    rw [← integral_sub i1 i2]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ σ, |Real.exp (c * RS h1 M σ) - Real.exp (c * IF h1 σ)| ∂ν
        ≤ ∫ σ, Real.exp B * B * |RS h1 M σ - IF h1 σ| ∂ν := by
          apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          · exact (integrable_const (Real.exp B * B * 2)).mono' ((hdm M).const_mul _).aestronglyMeasurable
              (Filter.Eventually.of_forall fun σ => by
                rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos B).le hB0)
                  (abs_nonneg _))]
                exact mul_le_mul_of_nonneg_left (hdb M σ) (mul_nonneg (Real.exp_pos B).le hB0))
          · exact Filter.Eventually.of_forall fun σ => by
              show _ ≤ Real.exp B * B * |RS h1 M σ - IF h1 σ|
              refine (exp_lip _ _ B (le_of_abs_le (hf1 σ)) (le_of_abs_le (hf2 σ))).trans ?_
              rw [← mul_sub, abs_mul, mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcB (abs_nonneg _))
                (Real.exp_pos _).le
      _ = Real.exp B * B * δ M := by rw [integral_const_mul]
  -- Riemann sums of lam ∘ h
  have hR : Tendsto (fun M : ℕ => (1 / (M : ℝ)) * ∑ k : Fin M, lam η (h (k.val / M))) atTop
      (𝓝 (∫ t in Set.Icc (0:ℝ) 1, lam η (h t))) :=
    riemann_lc (fun t => lam η (h t)) B (fun t => (lam_bound η hη _).trans (hB t))
      ((lam_cont η).comp hc).measurable ∅
      (fun t _ _ _ => ((lam_cont η).comp hc).continuousAt.continuousWithinAt)
  set RHS : ℕ → ℝ := fun M => (1 / (M : ℝ)) * ∑ k : Fin M,
    Real.log (∫ σ, Real.exp (h (k.val / M) * RS h1 M σ) ∂ν) with hRHSdef
  have hdiff : ∀ M : ℕ, |RHS M - (1 / (M : ℝ)) * ∑ k : Fin M, lam η (h (k.val / M))| ≤
      Real.exp B * (Real.exp B * B * δ M) := by
    intro M
    have hE : 0 ≤ Real.exp B * (Real.exp B * B * δ M) :=
      mul_nonneg (Real.exp_pos B).le (mul_nonneg (mul_nonneg (Real.exp_pos B).le hB0) (hδ0 M))
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM; simp [RHS, hE]
    have hMr : (0:ℝ) < M := by exact_mod_cast hM
    simp only [RHS]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity)]
    calc 1 / (M:ℝ) * |∑ k : Fin M, (Real.log (∫ σ, Real.exp (h (k.val / M) * RS h1 M σ) ∂ν) -
          lam η (h (k.val / M)))| ≤ 1 / (M:ℝ) * ∑ _k : Fin M, Real.exp B * (Real.exp B * B * δ M) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k _ => hunif M _ (hB _))) (by positivity)
      _ = _ := by first | (simp; done) | (simp; field_simp)
  have hgap : Tendsto (fun M => RHS M - (1 / (M : ℝ)) * ∑ k : Fin M, lam η (h (k.val / M))) atTop (𝓝 0) := by
    have := ((hδ.const_mul (Real.exp B * B)).const_mul (Real.exp B))
    simp only [mul_zero] at this
    exact squeeze_zero_norm (fun M => by rw [Real.norm_eq_abs]; exact hdiff M) this
  have hRHS : Tendsto RHS atTop (𝓝 (∫ t in Set.Icc (0:ℝ) 1, lam η (h t))) := by
    have := hgap.add hR
    simpa using this
  -- the discrete inequality
  have hineq : ∀ᶠ M : ℕ in atTop, Real.log (∫ σ, Real.exp (RS h M σ) ∂ν) ≤ RHS M := by
    filter_upwards [eventually_ge_atTop 3] with M hM
    obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
    have hd := K57B.disc_ineq η hη n (by omega) (fun k => h ((k : ℕ) / ((n+1 : ℕ) : ℝ)) / ((n+1 : ℕ) : ℝ))
    have e1 : ∀ σ, (∑ k : Fin (n+1), h ((k : ℕ) / ((n+1 : ℕ) : ℝ)) / ((n+1 : ℕ) : ℝ) *
        pathValue σ ((k : ℕ) / ((n+1 : ℕ) : ℝ))) = RS h (n+1) σ := by
      intro σ; unfold RS; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _; ring
    have e2 : ∀ (k : Fin (n+1)) σ, (∑ j : Fin (n+1), h ((k : ℕ) / ((n+1 : ℕ) : ℝ)) / ((n+1 : ℕ) : ℝ) *
        pathValue σ ((j : ℕ) / ((n+1 : ℕ) : ℝ))) = h ((k : ℕ) / ((n+1 : ℕ) : ℝ)) * RS h1 (n+1) σ := by
      intro k σ; unfold RS; simp only [h1, one_mul]; rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    simp_rw [e1, e2] at hd
    exact hd
  exact le_of_tendsto_of_tendsto hLHS hRHS hineq

end TFIMPhaseDiagram.Classical.K57C

namespace TFIMPhaseDiagram.Classical.K57D
open TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.Supplement TFIMPhaseDiagram.Classical.K57C
  MeasureTheory Filter Topology

lemma lam_deriv (η : ℝ) (hη : 0 < η) (c : ℝ) :
    HasDerivAt (lam η) (Real.tanh (P26Aux.rad η c) * (c / P26Aux.rad η c)) c := by
  have hR := P26Aux.rad_pos η c hη
  have h1 : HasDerivAt (fun r => Real.cosh (P26Aux.rad η r) / Real.cosh η)
      (Real.sinh (P26Aux.rad η c) * (c / P26Aux.rad η c) / Real.cosh η) c :=
    ((Real.hasDerivAt_cosh _).comp c (P26Aux.hasDerivAt_rad η c hη)).div_const _
  have h2 := h1.log (by have := Real.cosh_pos (P26Aux.rad η c); have := Real.cosh_pos η; positivity)
  have e : lam η = fun r => Real.log (Real.cosh (P26Aux.rad η r) / Real.cosh η) := rfl
  rw [e]
  convert h2 using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  have := Real.cosh_pos η; have := Real.cosh_pos (P26Aux.rad η c)
  field_simp

lemma lam_lip (η : ℝ) (hη : 0 < η) (a b : ℝ) : |lam η a - lam η b| ≤ |a - b| := by
  have hd : ∀ x, |Real.tanh (P26Aux.rad η x) * (x / P26Aux.rad η x)| ≤ 1 := by
    intro x
    have hR := P26Aux.rad_pos η x hη
    have hxR : |x| ≤ P26Aux.rad η x := by
      unfold P26Aux.rad; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg η])
    rw [abs_mul, abs_div, abs_of_pos hR]
    have ht : |Real.tanh (P26Aux.rad η x)| ≤ 1 := by
      rw [abs_le]; exact ⟨(Real.neg_one_lt_tanh _).le, (Real.tanh_lt_one _).le⟩
    have : |x| / P26Aux.rad η x ≤ 1 := by rw [div_le_one hR]; exact hxR
    nlinarith [abs_nonneg (Real.tanh (P26Aux.rad η x)), abs_nonneg x, div_nonneg (abs_nonneg x) hR.le]
  have hdiff : Differentiable ℝ (lam η) := fun x => (lam_deriv η hη x).differentiableAt
  have hup : ∀ x y, x ≤ y → lam η y - lam η x ≤ 1 * (y - x) := fun x y hxy =>
    image_sub_le_mul_sub_of_deriv_le hdiff (fun t => by
      rw [(lam_deriv η hη t).deriv]; exact (le_abs_self _).trans (hd t)) hxy
  have hlo : ∀ x y, x ≤ y → -(1 * (y - x)) ≤ lam η y - lam η x := fun x y hxy => by
    have := image_sub_le_mul_sub_of_deriv_le (f := fun t => -lam η t) (hdiff.neg) (C := 1) (fun t => by
      have hn : HasDerivAt (fun t => -lam η t) (-(Real.tanh (P26Aux.rad η t) * (t / P26Aux.rad η t))) t :=
        (lam_deriv η hη t).neg
      rw [hn.deriv]; exact (neg_le_abs _).trans (hd t)) hxy
    linarith
  rcases le_total a b with hab | hab
  · have h1 := hup a b hab; have h2 := hlo a b hab
    rw [abs_le]; constructor <;> [skip; skip] <;> rw [abs_of_nonpos (by linarith)] <;> linarith
  · have h1 := hup b a hab; have h2 := hlo b a hab
    rw [abs_le]; constructor <;> rw [abs_of_nonneg (by linarith)] <;> linarith


lemma normsq (g : CircleL2) : ‖g‖ ^ 2 = ∫ t, (g t) ^ 2 ∂circleVolume := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1; funext t; simp [sq]

lemma l1_le_l2 (u : CircleL2) : ∫ t, |u t| ∂circleVolume ≤ ‖u‖ := by
  have hi := (P30.f_int u).abs
  have hi2 : Integrable (fun t => (|u t|) ^ 2) circleVolume := by
    simp only [sq_abs]; exact (Lp.memLp u).integrable_sq
  set c := ∫ t, |u t| ∂circleVolume
  have h0 : 0 ≤ ∫ t, (|u t| - c) ^ 2 ∂circleVolume := integral_nonneg fun t => sq_nonneg _
  have e : (fun t => (|u t| - c) ^ 2) = fun t => ((|u t|) ^ 2 - 2 * c * |u t|) + c ^ 2 := by
    funext t; ring
  have h1 : Integrable (fun t => (|u t|) ^ 2 - 2 * c * |u t|) circleVolume := hi2.sub (hi.const_mul _)
  rw [e, integral_add h1 (integrable_const _), integral_sub hi2 (hi.const_mul _), integral_const_mul] at h0
  simp only [sq_abs, integral_const, P26F.circleVolume_univ, smul_eq_mul, one_mul] at h0
  rw [← normsq] at h0
  have hc0 : 0 ≤ c := integral_nonneg fun t => abs_nonneg _
  nlinarith [norm_nonneg u]

lemma diff_l1 (g g' : CircleL2) :
    ∫ t, |g t - g' t| ∂circleVolume ≤ ‖g - g'‖ := by
  refine le_trans (le_of_eq ?_) (l1_le_l2 (g - g'))
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub g g'] with t ht
  rw [ht, Pi.sub_apply]

lemma F1_lip (η : ℝ) (hη : 0 < η) (g g' : CircleL2) :
    cumulant η g - cumulant η g' ≤ ‖g - g'‖ := by
  haveI := P26M.pathLaw_prob η hη.le false
  rw [P30.cumulant_eq, P30.cumulant_eq]
  set d := ∫ t, |g t - g' t| ∂circleVolume
  have hgi := P30.f_int g
  have hg'i := P30.f_int g'
  have hgm : Measurable (fun t => g t) := (Lp.stronglyMeasurable g).measurable
  have hg'm : Measurable (fun t => g' t) := (Lp.stronglyMeasurable g').measurable
  have hI : ∀ (u : ℝ → ℝ) (τ : PathData), Integrable u circleVolume → Measurable u →
      Integrable (fun t => u t * pathValue τ t) circleVolume := fun u τ hu hm =>
    hu.abs.mono' (hm.mul (P26F.pathValue_joint.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_mul, P30.pathValue_abs, mul_one])
  have hF : ∀ τ, P30.Fg (fun t => g t) τ ≤ d + P30.Fg (fun t => g' t) τ := by
    intro τ
    unfold P30.Fg
    rw [← sub_le_iff_le_add, ← integral_sub (hI _ τ hgi hgm) (hI _ τ hg'i hg'm)]
    · refine (le_abs_self _).trans ((abs_integral_le_integral_abs).trans ?_)
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (hgi.sub hg'i).abs
      exact Filter.Eventually.of_forall fun t => by
        show |g t * pathValue τ t - g' t * pathValue τ t| ≤ |g t - g' t|
        rw [← sub_mul, abs_mul, P30.pathValue_abs, mul_one]
  have hint : ∀ (u : ℝ → ℝ), Integrable u circleVolume → Measurable u →
      Integrable (fun τ => Real.exp (P30.Fg u τ)) (pathLaw η false) := fun u hu hm =>
    Integrable.of_bound (Real.measurable_exp.comp (P30.Fg_meas _ hm)).aestronglyMeasurable
      (Real.exp (∫ t, |u t| ∂circleVolume)) (Filter.Eventually.of_forall fun τ => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 (le_of_abs_le (P30.Fg_bound u hu τ)))
  have hA := integral_exp_pos (hint _ hgi hgm)
  have hB := integral_exp_pos (hint _ hg'i hg'm)
  have hle : ∫ τ, Real.exp (P30.Fg (fun t => g t) τ) ∂pathLaw η false ≤
      Real.exp d * ∫ τ, Real.exp (P30.Fg (fun t => g' t) τ) ∂pathLaw η false := by
    rw [← integral_const_mul]
    exact integral_mono (hint _ hgi hgm) ((hint _ hg'i hg'm).const_mul _) (fun τ => by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (hF τ))
  have hl := Real.log_le_log hA hle
  rw [Real.log_mul (Real.exp_pos _).ne' hB.ne', Real.log_exp] at hl
  have := diff_l1 g g'
  linarith


lemma F2_eq (η : ℝ) (hη : 0 < η) (g : CircleL2) :
    ∫ t, cumulant η (constL2 (g t)) ∂circleVolume = ∫ t, lam η (g t) ∂circleVolume := by
  congr 1; funext t; rw [P26F.cumulant_const _ η hη]; rfl

lemma lamg_int (η : ℝ) (hη : 0 < η) (g : CircleL2) : Integrable (fun t => lam η (g t)) circleVolume :=
  (P30.f_int g).abs.mono' ((lam_cont η).measurable.comp (Lp.stronglyMeasurable g).measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact lam_bound η hη _)

lemma F2_lip (η : ℝ) (hη : 0 < η) (g g' : CircleL2) :
    ∫ t, cumulant η (constL2 (g t)) ∂circleVolume - ∫ t, cumulant η (constL2 (g' t)) ∂circleVolume ≤ ‖g - g'‖ := by
  rw [F2_eq η hη, F2_eq η hη, ← integral_sub (lamg_int η hη g) (lamg_int η hη g')]
  refine (le_abs_self _).trans ((abs_integral_le_integral_abs).trans ?_)
  refine le_trans ?_ (diff_l1 g g')
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    ((P30.f_int g).sub (P30.f_int g')).abs
  exact Filter.Eventually.of_forall fun t => lam_lip η hη _ _

lemma bcf_lp (η : ℝ) (hη : 0 < η) (f : BoundedContinuousFunction ℝ ℝ) :
    cumulant η (BoundedContinuousFunction.toLp (E := ℝ) 2 circleVolume ℝ f) ≤
      ∫ t, cumulant η (constL2 ((BoundedContinuousFunction.toLp (E := ℝ) 2 circleVolume ℝ f) t)) ∂circleVolume := by
  set g := BoundedContinuousFunction.toLp (E := ℝ) 2 circleVolume ℝ f
  have hg : (g : ℝ → ℝ) =ᵐ[circleVolume] f := BoundedContinuousFunction.coeFn_toLp 2 circleVolume ℝ f
  have hB : ∀ t, |f t| ≤ ‖f‖ := fun t => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm t
  have h1 := bcf_case η hη f f.continuous ‖f‖ hB
  rw [P30.cumulant_eq, F2_eq η hη]
  have eF : ∀ τ, P30.Fg (fun t => g t) τ = IF f τ := by
    intro τ
    unfold P30.Fg IF
    rw [integral_Icc_eq_integral_Ico]
    rw [show (∫ t in Set.Ico (0:ℝ) 1, f t * pathValue τ t) = ∫ t, f t * pathValue τ t ∂circleVolume from rfl]
    exact integral_congr_ae (hg.mono fun t ht => by simp only [ht])
  have eR : ∫ t, lam η (g t) ∂circleVolume = ∫ t in Set.Icc (0:ℝ) 1, lam η (f t) := by
    rw [integral_Icc_eq_integral_Ico]
    rw [show (∫ t in Set.Ico (0:ℝ) 1, lam η (f t)) = ∫ t, lam η (f t) ∂circleVolume from rfl]
    exact integral_congr_ae (hg.mono fun t ht => by simp only [ht])
  simp_rw [eF]
  rw [eR]
  exact h1

end TFIMPhaseDiagram.Classical.K57D


namespace TFIMPhaseDiagram.Classical.SG
open TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.K57 MeasureTheory Filter Topology

def Wt (K : ℝ) (n : ℕ) (a : Fin (n+1) → ℝ) (s : Fin (n+1) → Fin 2) : ℝ :=
  Real.exp (∑ k, K * sp (s k) * sp (s (finRotate (n+1) k)) + ∑ k, a k * sp (s k))

lemma Zr_eq_W (K : ℝ) (n : ℕ) (a : Fin (n+1) → ℝ) : Zr K n a = ∑ s, Wt K n a s := rfl

/-- one-site magnetization of the constant-field cycle -/
def mag (K : ℝ) (n : ℕ) (c : ℝ) : ℝ :=
  (∑ s, Wt K n (fun _ => c) s * sp (s 0)) / Zr K n (fun _ => c)

lemma Wt_rot (K : ℝ) (n : ℕ) (c : ℝ) (s : Fin (n+1) → Fin 2) :
    Wt K n (fun _ => c) (s ∘ finRotate (n+1)) = Wt K n (fun _ => c) s := by
  unfold Wt
  congr 1
  have e1 : ∑ k, K * sp ((s ∘ finRotate (n+1)) k) * sp ((s ∘ finRotate (n+1)) (finRotate (n+1) k)) =
      ∑ k, K * sp (s k) * sp (s (finRotate (n+1) k)) :=
    Equiv.sum_comp (finRotate (n+1)) (fun k => K * sp (s k) * sp (s (finRotate (n+1) k)))
  have e2 : ∑ k, c * sp ((s ∘ finRotate (n+1)) k) = ∑ k, c * sp (s k) :=
    Equiv.sum_comp (finRotate (n+1)) (fun k => c * sp (s k))
  rw [e1, e2]

lemma cyc_inv (K : ℝ) (n : ℕ) (c : ℝ) (j : Fin (n+1)) :
    ∑ s, Wt K n (fun _ => c) s * sp (s (finRotate (n+1) j)) = ∑ s, Wt K n (fun _ => c) s * sp (s j) := by
  let e : (Fin (n+1) → Fin 2) ≃ (Fin (n+1) → Fin 2) :=
    { toFun := fun s => s ∘ finRotate (n+1)
      invFun := fun s => s ∘ (finRotate (n+1)).symm
      left_inv := fun s => by funext k; simp
      right_inv := fun s => by funext k; simp }
  conv_rhs => rw [← e.sum_comp]
  apply Finset.sum_congr rfl; intro s _
  simp only [e, Equiv.coe_fn_mk, Wt_rot, Function.comp]

lemma cyc_all (K : ℝ) (n : ℕ) (c : ℝ) (k : Fin (n+1)) :
    ∑ s, Wt K n (fun _ => c) s * sp (s k) = ∑ s, Wt K n (fun _ => c) s * sp (s 0) := by
  have key : ∀ i : ℕ, ∑ s, Wt K n (fun _ => c) s * sp (s ((finRotate (n+1))^[i] 0)) =
      ∑ s, Wt K n (fun _ => c) s * sp (s 0) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', cyc_inv, ih]
  have : (finRotate (n+1))^[k.val] 0 = k := by
    have h : ∀ i : ℕ, ∀ hi : i < n + 1, (finRotate (n+1))^[i] 0 = ⟨i, hi⟩ := by
      intro i
      induction i with
      | zero => intro hi; rfl
      | succ i ih =>
        intro hi
        rw [Function.iterate_succ_apply', ih (by omega), finRotate_apply]
        ext; simp [Fin.val_add]; omega
    exact h k.val k.isLt
  rw [← this]; exact key k.val


theorem disc_jensen (K : ℝ) (n : ℕ) (a : Fin (n+1) → ℝ) (c : ℝ) :
    Real.log (Zr K n (fun _ => c)) + mag K n c * ∑ k, (a k - c) ≤ Real.log (Zr K n a) := by
  set Z := Zr K n (fun _ => c)
  have hZ : 0 < Z := K57B.Zr_pos K n _
  set q : (Fin (n+1) → Fin 2) → ℝ := fun s => Wt K n (fun _ => c) s / Z
  set X : (Fin (n+1) → Fin 2) → ℝ := fun s => ∑ k, (a k - c) * sp (s k)
  have hq0 : ∀ s, 0 ≤ q s := fun s => div_nonneg (Real.exp_pos _).le hZ.le
  have hq1 : ∑ s, q s = 1 := by
    simp only [q]; rw [← Finset.sum_div, ← Zr_eq_W]; exact div_self hZ.ne'
  have hWa : ∀ s, Wt K n a s = Wt K n (fun _ => c) s * Real.exp (X s) := by
    intro s; unfold Wt; rw [← Real.exp_add]; congr 1
    simp only [X]
    rw [add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  have hratio : Zr K n a / Z = ∑ s, q s * Real.exp (X s) := by
    rw [Zr_eq_W, Finset.sum_div]; apply Finset.sum_congr rfl; intro s _
    rw [hWa]; simp only [q]; ring
  have hjen : Real.exp (∑ s, q s * X s) ≤ ∑ s, q s * Real.exp (X s) := by
    have := convexOn_exp.map_sum_le (t := Finset.univ) (w := q) (p := X) (fun s _ => hq0 s) hq1
      (fun s _ => Set.mem_univ _)
    simpa [smul_eq_mul] using this
  have hEX : ∑ s, q s * X s = mag K n c * ∑ k, (a k - c) := by
    simp only [q, X, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    have hc := cyc_all K n c k
    unfold mag
    rw [show ∑ s, Wt K n (fun _ => c) s / Z * ((a k - c) * sp (s k)) =
        (a k - c) / Z * ∑ s, Wt K n (fun _ => c) s * sp (s k) by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring, hc]
    ring
  have hpos : 0 < Zr K n a := K57B.Zr_pos K n a
  have h1 : ∑ s, q s * X s ≤ Real.log (Zr K n a / Z) := by
    rw [hratio, Real.le_log_iff_exp_le (by rw [← hratio]; positivity)]; exact hjen
  rw [Real.log_div hpos.ne' hZ.ne', hEX] at h1
  linarith

lemma mag_bound (K : ℝ) (n : ℕ) (c : ℝ) : |mag K n c| ≤ 1 := by
  unfold mag
  have hZ : 0 < Zr K n (fun _ => c) := K57B.Zr_pos K n _
  rw [abs_div, abs_of_pos hZ, div_le_one hZ, Zr_eq_W]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [abs_mul, abs_of_pos (show 0 < Wt K n (fun _ => c) s from Real.exp_pos _)]
  have : |sp (s 0)| = 1 := by unfold sp; split_ifs <;> simp
  rw [this, mul_one]


open K57C in
theorem path_jensen (η : ℝ) (hη : 0 < η) (n : ℕ) (hn : 2 ≤ n) (f : ℝ → ℝ) (x : ℝ) :
    Real.log (∫ σ, Real.exp (x * RS (fun _ => 1) (n+1) σ) ∂pathLaw η false) +
      mag (coupling (n+1) η) n (x / ((n+1 : ℕ) : ℝ)) *
        ((1 / ((n+1 : ℕ) : ℝ)) * ∑ k : Fin (n+1), (f ((k : ℕ) / ((n+1 : ℕ) : ℝ)) - x)) ≤
      Real.log (∫ σ, Real.exp (RS f (n+1) σ) ∂pathLaw η false) := by
  set M : ℝ := ((n+1 : ℕ) : ℝ)
  have hM : 0 < M := by positivity
  set K := coupling (n+1) η
  set a : Fin (n+1) → ℝ := fun k => f ((k : ℕ) / M) / M
  have e1 : ∀ σ, RS f (n+1) σ = ∑ k : Fin (n+1), a k * pathValue σ ((k : ℕ) / M) := by
    intro σ; unfold RS; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _; simp only [a, M]; ring
  have e2 : ∀ σ, x * RS (fun _ => 1) (n+1) σ = ∑ k : Fin (n+1), (x / M) * pathValue σ ((k : ℕ) / M) := by
    intro σ; unfold RS; rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _; simp only [M]; ring
  simp_rw [e1, e2]
  rw [K57B.disc_expect η hη n hn a, K57B.disc_expect η hη n hn (fun _ => x / M)]
  have h0 := K57B.Zr_pos K n 0
  rw [Real.log_div (K57B.Zr_pos K n a).ne' h0.ne', Real.log_div (K57B.Zr_pos K n _).ne' h0.ne']
  have hj := disc_jensen K n a (x / M)
  have hs : ∑ k, (a k - x / M) = (1 / M) * ∑ k : Fin (n+1), (f ((k : ℕ) / M) - x) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; simp only [a]; field_simp
  rw [hs] at hj
  linarith


open K57C in
lemma tendsto_logexp (η : ℝ) (hη : 0 < η) (f : ℝ → ℝ) (hc : Continuous f) (B : ℝ) (hB : ∀ t, |f t| ≤ B) :
    Tendsto (fun M : ℕ => Real.log (∫ σ, Real.exp (RS f M σ) ∂pathLaw η false)) atTop
      (𝓝 (Real.log (∫ σ, Real.exp (IF f σ) ∂pathLaw η false))) := by
  haveI := P26M.pathLaw_prob η hη.le false
  have hexpb : ∀ x : ℝ, |x| ≤ B → Real.exp x ≤ Real.exp B := fun x hx => Real.exp_le_exp.2 (le_of_abs_le hx)
  have hL1 : Tendsto (fun M : ℕ => ∫ σ, Real.exp (RS f M σ) ∂pathLaw η false) atTop
      (𝓝 (∫ σ, Real.exp (IF f σ) ∂pathLaw η false)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => Real.exp B)
    · intro M; exact (Real.measurable_exp.comp (RS_meas f M)).aestronglyMeasurable
    · exact integrable_const _
    · intro M; exact Filter.Eventually.of_forall fun σ => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hexpb _ (RS_bound f B hB M σ)
    · exact Filter.Eventually.of_forall fun σ =>
        (Real.continuous_exp.tendsto _).comp (by simpa [RS, IF] using riemann_path f hc B hB σ)
  have hint : Integrable (fun σ => Real.exp (IF f σ)) (pathLaw η false) :=
    Integrable.of_bound (Real.measurable_exp.comp (IF_meas f hc.measurable)).aestronglyMeasurable
      (Real.exp B) (Filter.Eventually.of_forall fun σ => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hexpb _ (IF_bound f B hB σ))
  have hpos : 0 < ∫ σ, Real.exp (IF f σ) ∂pathLaw η false := integral_exp_pos hint
  exact ((Real.continuousAt_log hpos.ne').tendsto).comp hL1

open K57C in
lemma RS_const (y : ℝ) (M : ℕ) (σ : PathData) : RS (fun _ => y) M σ = y * RS (fun _ => 1) M σ := by
  unfold RS; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _; ring

open K57C in
lemma IF_const (y : ℝ) (σ : PathData) : IF (fun _ => y) σ = y * IF (fun _ => 1) σ := by
  unfold IF; rw [← integral_const_mul]; congr 1; funext t; ring

open K57C in
lemma tendsto_phi (η : ℝ) (hη : 0 < η) (y : ℝ) :
    Tendsto (fun M : ℕ => Real.log (∫ σ, Real.exp (y * RS (fun _ => 1) M σ) ∂pathLaw η false)) atTop
      (𝓝 (lam η y)) := by
  have := tendsto_logexp η hη (fun _ => y) continuous_const |y| (fun _ => le_rfl)
  have e1 : (fun M : ℕ => Real.log (∫ σ, Real.exp (RS (fun _ => y) M σ) ∂pathLaw η false)) =
      fun M : ℕ => Real.log (∫ σ, Real.exp (y * RS (fun _ => 1) M σ) ∂pathLaw η false) := by
    funext M; congr 2; funext σ; rw [RS_const]
  have e2 : (∫ σ, Real.exp (IF (fun _ => y) σ) ∂pathLaw η false) =
      ∫ σ, Real.exp (y * IF (fun _ => 1) σ) ∂pathLaw η false := by
    congr 1; funext σ; rw [IF_const]
  rw [e1, e2, lam_eq η hη y] at this
  exact this


open K57C in
/-- Chord version for a fixed nonzero step `t` with `t * D ≤ 0`. -/
lemma chord_ineq (η : ℝ) (hη : 0 < η) (f : ℝ → ℝ) (hc : Continuous f) (B : ℝ) (hB : ∀ t, |f t| ≤ B)
    (x t : ℝ) (ht : t ≠ 0) (htD : t * ∫ s in Set.Icc (0:ℝ) 1, (f s - x) ≤ 0) :
    lam η x + (lam η (x + t) - lam η x) / t * ∫ s in Set.Icc (0:ℝ) 1, (f s - x) ≤
      Real.log (∫ σ, Real.exp (IF f σ) ∂pathLaw η false) := by
  set D := ∫ s in Set.Icc (0:ℝ) 1, (f s - x)
  set φ : ℕ → ℝ → ℝ := fun M y => Real.log (∫ σ, Real.exp (y * RS (fun _ => 1) M σ) ∂pathLaw η false)
  set DM : ℕ → ℝ := fun M => (1 / (M : ℝ)) * ∑ k : Fin M, (f (k.val / M) - x)
  have hDM : Tendsto DM atTop (𝓝 D) := by
    have hB' : ∀ s, |f s - x| ≤ B + |x| := fun s => (abs_sub _ _).trans (by linarith [hB s])
    exact riemann_lc (fun s => f s - x) (B + |x|) hB' (hc.measurable.sub measurable_const) ∅
      (fun s _ _ _ => (hc.sub continuous_const).continuousAt.continuousWithinAt)
  have hA := tendsto_logexp η hη f hc B hB
  have hφx := tendsto_phi η hη x
  have hφxt := tendsto_phi η hη (x + t)
  have hR : Tendsto (fun M : ℕ => φ M x + (φ M (x + t) - φ M x) / t * D - |DM M - D|) atTop
      (𝓝 (lam η x + (lam η (x + t) - lam η x) / t * D - |D - D|)) :=
    ((hφx.add (((hφxt.sub hφx).div_const t).mul_const D)).sub ((hDM.sub_const D).abs))
  rw [sub_self, abs_zero, sub_zero] at hR
  apply le_of_tendsto_of_tendsto hR hA
  filter_upwards [eventually_ge_atTop 3] with M hM
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  set μ := mag (coupling (n+1) η) n (x / ((n+1 : ℕ) : ℝ))
  have hμ := mag_bound (coupling (n+1) η) n (x / ((n+1 : ℕ) : ℝ))
  have hj := path_jensen η hη n (by omega) f x
  -- chord inequality from the constant field x + t
  have hch := path_jensen η hη n (by omega) (fun _ => x + t) x
  have e1 : (1 / ((n+1 : ℕ) : ℝ)) * ∑ k : Fin (n+1), ((fun _ => x + t) ((k : ℕ) / ((n+1 : ℕ) : ℝ)) - x) = t := by
    simp only [add_sub_cancel_left, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have e2 : ∀ σ, RS (fun _ => x + t) (n+1) σ = (x + t) * RS (fun _ => 1) (n+1) σ := fun σ => RS_const _ _ _
  rw [e1] at hch
  simp_rw [e2] at hch
  -- hch : φ x + μ * t ≤ φ (x + t)
  have hDMe : DM (n+1) = (1 / ((n+1 : ℕ) : ℝ)) * ∑ k : Fin (n+1), (f ((k : ℕ) / ((n+1 : ℕ) : ℝ)) - x) := rfl
  have hslope : (φ (n+1) (x + t) - φ (n+1) x) / t * D ≤ μ * D := by
    rcases lt_or_gt_of_ne ht with htn | htp
    · have hD : 0 ≤ D := by nlinarith
      have : (φ (n+1) (x + t) - φ (n+1) x) / t ≤ μ := by
        rw [div_le_iff_of_neg htn]; simp only [φ]; linarith
      exact mul_le_mul_of_nonneg_right this hD
    · have hD : D ≤ 0 := by nlinarith
      have : μ ≤ (φ (n+1) (x + t) - φ (n+1) x) / t := by
        rw [le_div_iff₀ htp]; simp only [φ]; linarith
      exact mul_le_mul_of_nonpos_right this hD
  have hμD : μ * D - |DM (n+1) - D| ≤ μ * DM (n+1) := by
    have : |μ * (DM (n+1) - D)| ≤ |DM (n+1) - D| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hμ
    have := neg_abs_le (μ * (DM (n+1) - D))
    nlinarith
  rw [← hDMe] at hj
  simp only [φ] at hslope ⊢
  linarith


open K57C in
theorem cont_subgrad (η : ℝ) (hη : 0 < η) (f : ℝ → ℝ) (hc : Continuous f) (B : ℝ) (hB : ∀ t, |f t| ≤ B)
    (x : ℝ) :
    lam η x + Real.tanh (P26Aux.rad η x) * (x / P26Aux.rad η x) * ∫ s in Set.Icc (0:ℝ) 1, (f s - x) ≤
      Real.log (∫ σ, Real.exp (IF f σ) ∂pathLaw η false) := by
  set D := ∫ s in Set.Icc (0:ℝ) 1, (f s - x)
  set tj : ℕ → ℝ := fun j => if 0 ≤ D then -(1 / ((j:ℝ) + 1)) else 1 / ((j:ℝ) + 1)
  have htj0 : ∀ j, tj j ≠ 0 := fun j => by
    simp only [tj]; split_ifs <;> [exact neg_ne_zero.2 (by positivity); positivity]
  have htjD : ∀ j, tj j * D ≤ 0 := fun j => by
    simp only [tj]; split_ifs with h
    · have : 0 < 1 / ((j:ℝ) + 1) := by positivity
      nlinarith
    · have : 0 < 1 / ((j:ℝ) + 1) := by positivity
      push_neg at h; nlinarith
  have hinv : Tendsto (fun j : ℕ => 1 / ((j:ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htj : Tendsto tj atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun j => htj0 j⟩
    by_cases h : 0 ≤ D
    · have : tj = fun j : ℕ => -(1 / ((j:ℝ) + 1)) := by funext j; simp [tj, h]
      rw [this]; simpa using hinv.neg
    · have : tj = fun j : ℕ => 1 / ((j:ℝ) + 1) := by funext j; simp [tj, h]
      rw [this]; exact hinv
  have hder := (hasDerivAt_iff_tendsto_slope_zero.1 (K57D.lam_deriv η hη x)).comp htj
  have hlim : Tendsto (fun j => lam η x + (lam η (x + tj j) - lam η x) / tj j * D) atTop
      (𝓝 (lam η x + Real.tanh (P26Aux.rad η x) * (x / P26Aux.rad η x) * D)) := by
    refine tendsto_const_nhds.add (Tendsto.mul_const D ?_)
    refine hder.congr fun j => ?_
    simp only [Function.comp, smul_eq_mul]; rw [div_eq_inv_mul]
  exact le_of_tendsto' hlim fun j => chord_ineq η hη f hc B hB x (tj j) (htj0 j) (htjD j)

end TFIMPhaseDiagram.Classical.SG

open TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.Supplement TFIMPhaseDiagram.Classical.K57D
  TFIMPhaseDiagram.Classical.K57C TFIMPhaseDiagram.Classical.SG in
theorem solution (η : ℝ) (hη : 0 < η) (c : ℝ) (f : CircleL2) :
    cumulant η (constL2 c) + c * Real.tanh (Real.sqrt (η ^ 2 + c ^ 2)) / Real.sqrt (η ^ 2 + c ^ 2) *
      ∫ t, (f t - c) ∂circleVolume ≤ cumulant η f := by
  haveI : circleVolume.WeaklyRegular := by unfold circleVolume; infer_instance
  have hd : DenseRange (BoundedContinuousFunction.toLp (E := ℝ) 2 circleVolume ℝ) :=
    BoundedContinuousFunction.toLp_denseRange _ _ ℝ (by norm_num)
  set κ := c * Real.tanh (Real.sqrt (η ^ 2 + c ^ 2)) / Real.sqrt (η ^ 2 + c ^ 2)
  have hκ : κ = Real.tanh (P26Aux.rad η c) * (c / P26Aux.rad η c) := by
    simp only [κ, P26Aux.rad]; ring
  have hcum : cumulant η (constL2 c) = lam η c := P26F.cumulant_const c η hη
  have hint : ∀ g : CircleL2, ∫ t, (g t - c) ∂circleVolume = ∫ t, g t ∂circleVolume - c := by
    intro g
    rw [integral_sub (P30.f_int g) (integrable_const _)]
    simp [P26F.circleVolume_univ]
  have hc1 : Continuous (fun g : CircleL2 => cumulant η g) := by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro g g'
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, abs_le]
    constructor
    · have := F1_lip η hη g' g; rw [← norm_neg, neg_sub] at this; linarith
    · exact F1_lip η hη g g'
  have hI : Continuous (fun g : CircleL2 => ∫ t, g t ∂circleVolume) := by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro g g'
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul,
      ← integral_sub (P30.f_int g) (P30.f_int g')]
    exact (abs_integral_le_integral_abs).trans (diff_l1 g g')
  have hc2 : Continuous (fun g : CircleL2 => cumulant η (constL2 c) + κ * ∫ t, (g t - c) ∂circleVolume) := by
    simp_rw [hint]
    exact continuous_const.add (continuous_const.mul (hI.sub continuous_const))
  refine hd.induction_on f (isClosed_le hc2 hc1) (fun g => ?_)
  set G := BoundedContinuousFunction.toLp (E := ℝ) 2 circleVolume ℝ g
  have hg : (G : ℝ → ℝ) =ᵐ[circleVolume] g := BoundedContinuousFunction.coeFn_toLp 2 circleVolume ℝ g
  have hB : ∀ t, |g t| ≤ ‖g‖ := fun t => by rw [← Real.norm_eq_abs]; exact g.norm_coe_le_norm t
  have h1 := cont_subgrad η hη g g.continuous ‖g‖ hB c
  rw [hcum, hκ, P30.cumulant_eq η G]
  have eF : ∀ τ, P30.Fg (fun t => G t) τ = IF g τ := by
    intro τ
    unfold P30.Fg IF
    rw [integral_Icc_eq_integral_Ico]
    rw [show (∫ t in Set.Ico (0:ℝ) 1, g t * pathValue τ t) = ∫ t, g t * pathValue τ t ∂circleVolume from rfl]
    exact integral_congr_ae (hg.mono fun t ht => by simp only [ht])
  have eD : ∫ t, (G t - c) ∂circleVolume = ∫ s in Set.Icc (0:ℝ) 1, (g s - c) := by
    rw [integral_Icc_eq_integral_Ico]
    rw [show (∫ s in Set.Ico (0:ℝ) 1, (g s - c)) = ∫ s, (g s - c) ∂circleVolume from rfl]
    exact integral_congr_ae (hg.mono fun t ht => by simp only [ht])
  simp_rw [eF]
  rw [eD]
  exact h1
