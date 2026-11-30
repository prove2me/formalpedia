-- Prove2me | solution 1 for RandomIsetThreshold.Degree.claim_A_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:12:37.23981+00:00
-- url     : https://prove2.me/submissions/b205b31f-8e2a-45c4-bce7-dd4903eb9c44

import Mathlib
import Definitions.hex_fa.hex_0d.Def_RandomIsetThreshold_Degree_SelectorFourier
open MeasureTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace FourierLib
open OAI.Problem313.BiasedFourier
variable {n r : ℕ}
lemma scalarWeight_nonneg (p : unitInterval) (b : Bool) : 0 ≤ scalarWeight (p : ℝ) b := by
  cases b <;> simp [scalarWeight, p.2.1, p.2.2]
lemma weight_nonneg (p : unitInterval) (x : Cube n r) : 0 ≤ weight (p : ℝ) x :=
  Finset.prod_nonneg fun i _ => scalarWeight_nonneg p (x i)
lemma bern_singleton (p : unitInterval) (b : Bool) :
    ProbabilityTheory.bernoulliMeasure true false p {b} =
      ENNReal.ofReal (scalarWeight (p : ℝ) b) := by
  cases b
  · rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton _)
      (by simp) (by simp)]
    simp [scalarWeight, unitInterval.toNNReal, ENNReal.ofReal]
    rw [Real.toNNReal_of_nonneg (by linarith [p.2.2])]; rfl
  · rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton _)
      (by simp) (by simp)]
    simp [scalarWeight, unitInterval.toNNReal, ENNReal.ofReal]
    rw [Real.toNNReal_of_nonneg p.2.1]; rfl
lemma graphLaw_singleton (p : unitInterval) (x : Cube n r) :
    graphLaw n r p {x} = ENNReal.ofReal (weight (p : ℝ) x) := by
  unfold graphLaw
  rw [← Set.univ_pi_singleton, Measure.pi_pi]
  simp only [bern_singleton, weight]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => scalarWeight_nonneg p (x i))]
lemma lintegral_graphLaw (p : unitInterval) (F : Cube n r → ℝ≥0∞) :
    ∫⁻ x, F x ∂(graphLaw n r p) = ∑ x, ENNReal.ofReal (weight (p : ℝ) x) * F x := by
  rw [lintegral_fintype]
  simp [graphLaw_singleton, mul_comm]
end FourierLib
end RandomIsetThreshold.Degree
open MeasureTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace FourierLib
open OAI.Problem313.BiasedFourier
section general0
variable {ι : Type*} [Fintype ι]
theorem scalar_kernel' {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (b c : Bool) :
    scalarWeight p c * (1 + chi p b * chi p c) = if b = c then 1 else 0 := by
  have hpos : 0 < p * (1 - p) := mul_pos hp (sub_pos.mpr hp1)
  have hs : Real.sqrt (p * (1 - p)) ^ 2 = p * (1 - p) :=
    Real.sq_sqrt hpos.le
  have hn : Real.sqrt (p * (1 - p)) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
  cases b <;> cases c <;> simp only [scalarWeight, chi, Bool.false_eq_true,
    Bool.true_eq_false, ite_false, ite_true, zero_sub]
  all_goals field_simp
  all_goals nlinarith [hs]
theorem character_kernel' {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (x y : ι → Bool) :
    weight p y * (∑ S : Finset ι, char p S x * char p S y) =
      if x = y then 1 else 0 := by
  have hk : (∑ S : Finset ι, char p S x * char p S y) =
      ∏ i, (1 + chi p (x i) * chi p (y i)) := by
    simpa [char, Finset.prod_mul_distrib] using
      (Finset.prod_one_add (f := fun i : ι => chi p (x i) * chi p (y i))
        Finset.univ).symm
  rw [hk, weight, ← Finset.prod_mul_distrib]
  simp_rw [scalar_kernel' hp hp1]
  simp [Fintype.prod_ite_zero, funext_iff]
theorem inversion' {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (g : (ι → Bool) → ℝ) (x : ι → Bool) :
    ∑ S : Finset ι, coeff p g S * char p S x = g x := by
  classical
  simp_rw [coeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    (∑ y, ∑ S : Finset ι, weight p y * g y * char p S y * char p S x) =
        ∑ y, g y * (weight p y * ∑ S : Finset ι, char p S x * char p S y) := by
      apply Finset.sum_congr rfl
      intro y hy
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      ring
    _ = ∑ y, g y * (if x = y then 1 else 0) := by
      simp_rw [character_kernel' hp hp1]
    _ = g x := by simp
end general0
section general
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem parseval' {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (g : (ι → Bool) → ℝ) :
    (∑ S : Finset ι, coeff p g S ^ 2) = ∑ x, weight p x * (g x) ^ 2 := by
  classical
  calc
    (∑ S : Finset ι, coeff p g S ^ 2) =
        ∑ S : Finset ι, ∑ x, weight p x * g x * (coeff p g S * char p S x) := by
      apply Finset.sum_congr rfl
      intro S hS
      conv_lhs => rw [pow_two, coeff]
      rw [Finset.sum_mul]
      apply Finset.sum_congr (by ext; simp)
      intro x hx
      dsimp [coeff]
      ring
    _ = ∑ x, weight p x * g x * (∑ S : Finset ι, coeff p g S * char p S x) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = ∑ x, weight p x * (g x) ^ 2 := by
      simp_rw [inversion' hp hp1]
      apply Finset.sum_congr rfl
      intro x hx
      ring
lemma char_eq_univ_prod' (p : ℝ) (S : Finset ι) (x : ι → Bool) :
    char p S x = ∏ i, if i ∈ S then chi p (x i) else 1 := by
  simp [char, Finset.prod_ite_mem]
def rs (x y m : ι → Bool) : ι → Bool := fun i => if m i then y i else x i
def wmask (t : ι → ℝ) (m : ι → Bool) : ℝ := ∏ i, scalarWeight (t i) (m i)
abbrev Trip (ι : Type*) := (ι → Bool) × (ι → Bool) × (ι → Bool)
def W (p : ℝ) (t : ι → ℝ) (z : Trip ι) : ℝ := weight p z.1 * weight p z.2.1 * wmask t z.2.2
lemma triple_factor (h : ι → Bool → Bool → Bool → ℝ) :
    ∑ z : Trip ι, ∏ i, h i (z.1 i) (z.2.1 i) (z.2.2 i) =
      ∏ i, ∑ a, ∑ b, ∑ c, h i a b c := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  symm
  simp only [Fintype.prod_sum]
lemma coord_val {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (t : ℝ) (inS inT : Prop)
    [Decidable inS] [Decidable inT] :
    (∑ a, ∑ b, ∑ c, scalarWeight p a * scalarWeight p b * scalarWeight t c *
      ((if inS then chi p a else 1) * (if inT then chi p (if c then b else a) else 1))) =
      if inS then (if inT then 1 - t else 0) else (if inT then 0 else 1) := by
  have hpos : 0 < p * (1 - p) := mul_pos hp (sub_pos.mpr hp1)
  have hs : Real.sqrt (p * (1 - p)) ^ 2 = p * (1 - p) := Real.sq_sqrt hpos.le
  have hn : Real.sqrt (p * (1 - p)) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
  have h1 : p * chi p true + (1 - p) * chi p false = 0 := by
    rw [chi_true, chi_false]; field_simp; ring
  have h2 : p * chi p true ^ 2 + (1 - p) * chi p false ^ 2 = 1 := by
    have h1p : (1 - p) ≠ 0 := by linarith
    have hp0 : p ≠ 0 := by linarith
    rw [chi_true, chi_false, div_pow, div_pow, hs]; field_simp; ring
  by_cases hS : inS <;> by_cases hT : inT <;>
    simp only [hS, hT, if_true, if_false, Fintype.sum_bool, scalarWeight_true,
      scalarWeight_false, Bool.false_eq_true, ite_true, ite_false, mul_one]
  · linear_combination (1 - t) * h2 + t * (p * chi p true + (1 - p) * chi p false) * h1
  · linear_combination h1
  · linear_combination h1
  · ring
lemma corr {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (t : ι → ℝ) (S T : Finset ι) :
    ∑ z : Trip ι, W p t z * char p S z.1 * char p T (rs z.1 z.2.1 z.2.2) =
      if S = T then ∏ i ∈ S, (1 - t i) else 0 := by
  have hrw : ∀ z : Trip ι, W p t z * char p S z.1 * char p T (rs z.1 z.2.1 z.2.2) =
      ∏ i, (scalarWeight p (z.1 i) * scalarWeight p (z.2.1 i) * scalarWeight (t i) (z.2.2 i) *
        ((if i ∈ S then chi p (z.1 i) else 1) *
          (if i ∈ T then chi p (if z.2.2 i then z.2.1 i else z.1 i) else 1))) := by
    intro z
    simp only [W, weight, wmask, char_eq_univ_prod', rs, Finset.prod_mul_distrib]
    ring
  simp_rw [hrw]
  rw [triple_factor (fun i a b c => scalarWeight p a * scalarWeight p b * scalarWeight (t i) c *
        ((if i ∈ S then chi p a else 1) * (if i ∈ T then chi p (if c then b else a) else 1)))]
  rw [Finset.prod_congr rfl (fun i _ => coord_val hp hp1 (t i) (i ∈ S) (i ∈ T))]
  split_ifs with hST
  · subst hST
    trans ∏ i, (if i ∈ S then 1 - t i else 1)
    · apply Finset.prod_congr rfl
      intro i _
      split_ifs <;> rfl
    · rw [Finset.prod_ite_mem]; simp
  · obtain ⟨i, hi⟩ := not_forall.mp (Finset.ext_iff.not.mp hST)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases hiS : i ∈ S
    · have hiT : i ∉ T := by tauto
      simp [hiS, hiT]
    · have hiT : i ∈ T := by tauto
      simp [hiS, hiT]
end general
end FourierLib
end RandomIsetThreshold.Degree
open MeasureTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace FourierLib
open OAI.Problem313.BiasedFourier
section general3
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma bilinear {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (t : ι → ℝ) (u v : (ι → Bool) → ℝ) :
    ∑ z : Trip ι, W p t z * u z.1 * v (rs z.1 z.2.1 z.2.2) =
      ∑ S : Finset ι, coeff p u S * coeff p v S * ∏ i ∈ S, (1 - t i) := by
  have h1 : ∀ z : Trip ι, W p t z * u z.1 * v (rs z.1 z.2.1 z.2.2) =
      ∑ S : Finset ι, ∑ T : Finset ι, coeff p u S * coeff p v T *
        (W p t z * char p S z.1 * char p T (rs z.1 z.2.1 z.2.2)) := by
    intro z
    rw [← inversion' hp hp1 u z.1, ← inversion' hp hp1 v (rs z.1 z.2.1 z.2.2)]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro S _
    apply Finset.sum_congr rfl; intro T _
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro S _
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, corr hp hp1]
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hT; simp [Ne.symm hT]
  · simp
lemma chi_second_moment' {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ∑ b : Bool, scalarWeight p b * (chi p b) ^ 2 = 1 := by
  have hpos : 0 < p * (1 - p) := mul_pos hp (sub_pos.mpr hp1)
  have hs : Real.sqrt (p * (1 - p)) ^ 2 = p * (1 - p) := Real.sq_sqrt hpos.le
  have h1p : (1 - p) ≠ 0 := by linarith
  have hp0 : p ≠ 0 := by linarith
  rw [Fintype.sum_bool, scalarWeight_true, scalarWeight_false, chi_true, chi_false,
    div_pow, div_pow, hs]
  field_simp; ring
lemma expectation_product' (p : ℝ) (g : ι → Bool → ℝ) :
    (∑ x : ι → Bool, weight p x * ∏ i, g i (x i)) =
      ∏ i, ∑ b : Bool, scalarWeight p b * g i b := by
  simpa only [weight, Finset.prod_mul_distrib] using
    (Fintype.prod_sum (fun i b => scalarWeight p b * g i b)).symm
lemma char_inner_product' {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (S T : Finset ι) :
    (∑ x : ι → Bool, weight p x * char p S x * char p T x) =
      if S = T then 1 else 0 := by
  have hfactor :
      (∑ x : ι → Bool, weight p x * char p S x * char p T x) =
        ∏ i, ∑ b : Bool, scalarWeight p b *
          ((if i ∈ S then chi p b else 1) *
           (if i ∈ T then chi p b else 1)) := by
    simpa only [char_eq_univ_prod', Finset.prod_mul_distrib, mul_assoc] using
      expectation_product' p (fun i b =>
        (if i ∈ S then chi p b else 1) *
        (if i ∈ T then chi p b else 1))
  rw [hfactor]
  by_cases hST : S = T
  · subst T
    simp only [ite_true]
    apply Finset.prod_eq_one
    intro i hi
    by_cases hiS : i ∈ S
    · simpa only [hiS, ite_true, ← pow_two] using chi_second_moment' hp hp1
    · simpa only [hiS, ite_false, mul_one] using scalarWeight_sum p
  · simp only [hST, ite_false]
    obtain ⟨i, hi⟩ := not_forall.mp (Finset.ext_iff.not.mp hST)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases hiS : i ∈ S
    · have hiT : i ∉ T := by tauto
      simpa only [hiS, hiT, ite_true, ite_false, mul_one, one_mul] using chi_mean p
    · have hiT : i ∈ T := by tauto
      simpa only [hiS, hiT, ite_true, ite_false, mul_one, one_mul] using chi_mean p
lemma coeff_one_eq {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (S : Finset ι) :
    coeff p (fun _ => (1 : ℝ)) S = if S = ∅ then 1 else 0 := by
  have h := char_inner_product' hp hp1 S ∅
  simp only [char_empty, mul_one] at h
  rw [show coeff p (fun _ => (1 : ℝ)) S = ∑ x, weight p x * char p S x by
    classical
    unfold coeff
    apply Finset.sum_congr (by ext; simp)
    intro x _; ring]
  exact h
lemma coeff_empty_eq (p : ℝ) (g : (ι → Bool) → ℝ) :
    coeff p g ∅ = ∑ x, weight p x * g x := by
  classical
  unfold coeff
  apply Finset.sum_congr (by ext; simp)
  intro x _; simp
lemma marg_left {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (t : ι → ℝ) (u : (ι → Bool) → ℝ) :
    ∑ z : Trip ι, W p t z * u z.1 = ∑ x, weight p x * u x := by
  have := bilinear hp hp1 t u (fun _ => 1)
  simp only [mul_one] at this
  rw [this, Finset.sum_eq_single ∅]
  · simp only [coeff_one_eq hp hp1, coeff_empty_eq, if_true, mul_one, one_mul, Finset.prod_empty]
  · intro S _ hS; simp [coeff_one_eq hp hp1, hS]
  · simp
lemma marg_right {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (t : ι → ℝ) (u : (ι → Bool) → ℝ) :
    ∑ z : Trip ι, W p t z * u (rs z.1 z.2.1 z.2.2) = ∑ x, weight p x * u x := by
  have := bilinear hp hp1 t (fun _ => 1) u
  simp only [mul_one] at this
  rw [this, Finset.sum_eq_single ∅]
  · simp only [coeff_one_eq hp hp1, coeff_empty_eq, if_true, mul_one, one_mul, Finset.prod_empty]
  · intro S _ hS; simp [coeff_one_eq hp hp1, hS]
  · simp
theorem pair_identity {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (t : ι → ℝ) (u : (ι → Bool) → ℝ) :
    ∑ z : Trip ι, W p t z * (u z.1 - u (rs z.1 z.2.1 z.2.2)) ^ 2 =
      ∑ S : Finset ι, 2 * (1 - ∏ i ∈ S, (1 - t i)) * coeff p u S ^ 2 := by
  have e : ∀ z : Trip ι, W p t z * (u z.1 - u (rs z.1 z.2.1 z.2.2)) ^ 2 =
      W p t z * (fun x => u x ^ 2) z.1 + W p t z * (fun x => u x ^ 2) (rs z.1 z.2.1 z.2.2)
        - 2 * (W p t z * u z.1 * u (rs z.1 z.2.1 z.2.2)) := by
    intro z; ring
  simp_rw [e]
  have hl := marg_left hp hp1 t (fun x => u x ^ 2)
  have hr := marg_right hp hp1 t (fun x => u x ^ 2)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hl, hr, bilinear hp hp1, ← parseval' hp hp1,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro S _; ring
end general3
end FourierLib
end RandomIsetThreshold.Degree
open MeasureTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace FourierLib
open OAI.Problem313.BiasedFourier
section general4
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
lemma coeff_eq (p : ℝ) (g : (ι → Bool) → ℝ) (S : Finset ι) :
    coeff p g S = ∑ x, weight p x * g x * char p S x := by
  classical
  unfold coeff
  exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)
noncomputable def Ehat (p : ℝ) (g : (ι → Bool) → Vector n) (S : Finset ι) : ℝ :=
  ∑ v, coeff p (fun x => g x v) S ^ 2
lemma Ehat_nonneg (p : ℝ) (g : (ι → Bool) → Vector n) (S : Finset ι) : 0 ≤ Ehat p g S :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma norm_identity {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (g : (ι → Bool) → Vector n) :
    ∑ x, weight p x * sqNorm (g x) = ∑ S : Finset ι, Ehat p g S := by
  unfold Ehat sqNorm
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _
  rw [parseval' hp hp1]
lemma pair_vec {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (t : ι → ℝ) (g : (ι → Bool) → Vector n) :
    ∑ z : Trip ι, W p t z * sqDist (g z.1) (g (rs z.1 z.2.1 z.2.2)) =
      ∑ S : Finset ι, 2 * (1 - ∏ i ∈ S, (1 - t i)) * Ehat p g S := by
  unfold Ehat sqDist
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _
  exact pair_identity hp hp1 t (fun x => g x v)
def te (e : ι) : ι → ℝ := fun i => if i = e then 1 else 0
lemma wmask_te (e : ι) (m : ι → Bool) :
    wmask (te e) m = if m = (fun i => decide (i = e)) then 1 else 0 := by
  unfold wmask te
  split_ifs with h
  · subst h
    apply Finset.prod_eq_one; intro i _
    by_cases hi : i = e <;> simp [hi, scalarWeight]
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ decide (i = e) := by
      by_contra hc; push Not at hc; exact h (funext hc)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases he : i = e <;> simp_all [scalarWeight]
lemma rs_te (e : ι) (x y : ι → Bool) :
    rs x y (fun i => decide (i = e)) = Function.update x e (y e) := by
  funext i
  by_cases hi : i = e
  · subst hi; simp [rs]
  · simp [rs, hi]
lemma edge_reduce (p : ℝ) (e : ι) (F : (ι → Bool) → (ι → Bool) → ℝ) :
    ∑ z : Trip ι, W p (te e) z * F z.1 (rs z.1 z.2.1 z.2.2) =
      ∑ x, ∑ y, weight p x * weight p y * F x (Function.update x e (y e)) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro y _
  simp only [W, wmask_te]
  rw [Finset.sum_eq_single (fun i => decide (i = e))]
  · simp [rs_te]
  · intro m _ hm; simp [hm]
  · simp
lemma prod_te (e : ι) (S : Finset ι) :
    ∏ i ∈ S, (1 - te e i) = if e ∈ S then 0 else 1 := by
  unfold te
  split_ifs with h
  · exact Finset.prod_eq_zero h (by simp)
  · apply Finset.prod_eq_one; intro i hi
    have : i ≠ e := fun h' => h (h' ▸ hi)
    simp [this]
noncomputable def Iedge (p : ℝ) (e : ι) (g : (ι → Bool) → Vector n) : ℝ :=
  ∑ x, ∑ y, weight p x * weight p y * sqDist (g x) (g (Function.update x e (y e)))
noncomputable def Ireal (p : ℝ) (g : (ι → Bool) → Vector n) : ℝ := (1 / 2) * ∑ e, Iedge p e g
lemma Iedge_identity {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (e : ι) (g : (ι → Bool) → Vector n) :
    Iedge p e g = ∑ S : Finset ι, (if e ∈ S then 2 else 0) * Ehat p g S := by
  unfold Iedge
  rw [← edge_reduce p e (fun x y => sqDist (g x) (g y)), pair_vec hp hp1]
  apply Finset.sum_congr rfl; intro S _
  rw [prod_te]; split_ifs <;> ring
lemma Ireal_identity {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (g : (ι → Bool) → Vector n) :
    Ireal p g = ∑ S : Finset ι, (S.card : ℝ) * Ehat p g S := by
  unfold Ireal
  simp_rw [Iedge_identity hp hp1]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro S _
  rw [← Finset.sum_mul, ← mul_assoc]
  congr 1
  rw [Finset.sum_ite_mem]; simp; ring
end general4
end FourierLib
end RandomIsetThreshold.Degree
open MeasureTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace FourierLib
open OAI.Problem313.BiasedFourier
section cube
variable {n r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
lemma meas_sqDist {f : Cube n r → Ω → Vector n} (hf : SeedMeasurable f) (G G' : Cube n r) :
    Measurable (fun s => ENNReal.ofReal (sqDist (f G s) (f G' s))) := by
  unfold sqDist
  apply Measurable.ennreal_ofReal
  apply Finset.measurable_sum; intro v _
  exact (((measurable_pi_apply v).comp (hf G)).sub ((measurable_pi_apply v).comp (hf G'))).pow_const 2
lemma meas_sqNorm {f : Cube n r → Ω → Vector n} (hf : SeedMeasurable f) (G : Cube n r) :
    Measurable (fun s => ENNReal.ofReal (sqNorm (f G s))) := by
  unfold sqNorm
  apply Measurable.ennreal_ofReal
  apply Finset.measurable_sum; intro v _
  exact ((measurable_pi_apply v).comp (hf G)).pow_const 2
lemma sqDist_nonneg' (x y : Vector n) : 0 ≤ sqDist x y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma sqNorm_nonneg' (x : Vector n) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma W_nonneg (p t : unitInterval) (z : Trip (Edge n r)) :
    0 ≤ W (p : ℝ) (fun _ => (t : ℝ)) z := by
  unfold W wmask
  exact mul_nonneg (mul_nonneg (weight_nonneg p z.1) (weight_nonneg p z.2.1))
    (Finset.prod_nonneg fun i _ => scalarWeight_nonneg t _)
noncomputable def NSreal (p t : ℝ) (g : Cube n r → Vector n) : ℝ :=
  ∑ z : Trip (Edge n r), W p (fun _ => t) z * sqDist (g z.1) (g (rs z.1 z.2.1 z.2.2))
noncomputable def Nreal (p : ℝ) (g : Cube n r → Vector n) : ℝ :=
  ∑ x, weight p x * sqNorm (g x)
lemma NS_eq (p τ : unitInterval) (μ : Measure Ω) (f : Cube n r → Ω → Vector n)
    (hf : SeedMeasurable f) :
    noiseSensitivity p τ μ f = ∫⁻ s, ENNReal.ofReal (NSreal (p : ℝ) (τ : ℝ) (fun G => f G s)) ∂μ := by
  unfold noiseSensitivity NSreal
  simp only [lintegral_graphLaw]
  have hrhs : ∀ s, ENNReal.ofReal (∑ z : Trip (Edge n r),
      W (p : ℝ) (fun _ => (τ : ℝ)) z * sqDist (f z.1 s) (f (rs z.1 z.2.1 z.2.2) s)) =
      ∑ z : Trip (Edge n r), ENNReal.ofReal (W (p : ℝ) (fun _ => (τ : ℝ)) z) *
        ENNReal.ofReal (sqDist (f z.1 s) (f (rs z.1 z.2.1 z.2.2) s)) := by
    intro s
    rw [ENNReal.ofReal_sum_of_nonneg (fun z _ => mul_nonneg (W_nonneg p τ z) (sqDist_nonneg' _ _))]
    exact Finset.sum_congr rfl fun z _ => ENNReal.ofReal_mul (W_nonneg p τ z)
  simp_rw [hrhs]
  rw [lintegral_finset_sum _ (fun z _ => (meas_sqDist hf _ _).const_mul _)]
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x _
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro y _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro m _
  simp only [W, wmask]
  rw [ENNReal.ofReal_mul (mul_nonneg (weight_nonneg p x) (weight_nonneg p y)),
    ENNReal.ofReal_mul (weight_nonneg p x)]
  have : weight (τ : ℝ) m = ∏ i, scalarWeight (τ : ℝ) (m i) := rfl
  rw [this]
  simp only [mul_assoc]
  rfl
lemma normMoment_eq (p : unitInterval) (μ : Measure Ω) [SFinite μ]
    (f : Cube n r → Ω → Vector n) (hf : SeedMeasurable f) :
    normMoment p μ f = ∫⁻ s, ENNReal.ofReal (Nreal (p : ℝ) (fun G => f G s)) ∂μ := by
  unfold normMoment Nreal
  rw [lintegral_prod _ (Measurable.aemeasurable
    (measurable_from_prod_countable_right (fun G => meas_sqNorm hf G)))]
  rw [lintegral_graphLaw]
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun x _ =>
    mul_nonneg (weight_nonneg p x) (sqNorm_nonneg' _))]
  rw [lintegral_finset_sum _ (fun x _ =>
    (Measurable.ennreal_ofReal (by
      unfold sqNorm
      exact (Finset.measurable_sum _ fun v _ =>
        ((measurable_pi_apply v).comp (hf x)).pow_const 2).const_mul _)))]
  apply Finset.sum_congr rfl; intro x _
  simp_rw [ENNReal.ofReal_mul (weight_nonneg p x)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
lemma half_ofReal : ENNReal.ofReal (1 / 2) = (1 / 2 : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
lemma influence_eq (p : unitInterval) (μ : Measure Ω) (f : Cube n r → Ω → Vector n)
    (hf : SeedMeasurable f) :
    influence p μ f = ∫⁻ s, ENNReal.ofReal (Ireal (p : ℝ) (fun G => f G s)) ∂μ := by
  unfold influence Ireal Iedge
  simp only [lintegral_graphLaw]
  have hrhs : ∀ s, ENNReal.ofReal ((1 / 2) * ∑ e : Edge n r, ∑ x : Cube n r, ∑ y : Cube n r,
      weight (p : ℝ) x * weight (p : ℝ) y * sqDist (f x s) (f (Function.update x e (y e)) s)) =
      (1 / 2 : ℝ≥0∞) * ∑ e : Edge n r, ∑ x : Cube n r, ∑ y : Cube n r,
        ENNReal.ofReal (weight (p : ℝ) x) * ENNReal.ofReal (weight (p : ℝ) y) *
          ENNReal.ofReal (sqDist (f x s) (f (Function.update x e (y e)) s)) := by
    intro s
    rw [ENNReal.ofReal_mul (by norm_num), half_ofReal]
    congr 1
    rw [ENNReal.ofReal_sum_of_nonneg (fun e _ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg
      fun y _ => mul_nonneg (mul_nonneg (weight_nonneg p x) (weight_nonneg p y)) (sqDist_nonneg' _ _))]
    apply Finset.sum_congr rfl; intro e _
    rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => Finset.sum_nonneg
      fun y _ => mul_nonneg (mul_nonneg (weight_nonneg p x) (weight_nonneg p y)) (sqDist_nonneg' _ _))]
    apply Finset.sum_congr rfl; intro x _
    rw [ENNReal.ofReal_sum_of_nonneg (fun y _ =>
      mul_nonneg (mul_nonneg (weight_nonneg p x) (weight_nonneg p y)) (sqDist_nonneg' _ _))]
    apply Finset.sum_congr rfl; intro y _
    rw [ENNReal.ofReal_mul (mul_nonneg (weight_nonneg p x) (weight_nonneg p y)),
      ENNReal.ofReal_mul (weight_nonneg p x)]
  simp_rw [hrhs]
  rw [lintegral_const_mul' _ _ (by simp)]
  congr 1
  rw [lintegral_finset_sum _ (fun e _ => Finset.measurable_sum _ fun x _ =>
    Finset.measurable_sum _ fun y _ => (meas_sqDist hf _ _).const_mul _)]
  apply Finset.sum_congr rfl; intro e _
  rw [lintegral_finset_sum _ (fun x _ =>
    Finset.measurable_sum _ fun y _ => (meas_sqDist hf _ _).const_mul _)]
  apply Finset.sum_congr rfl; intro x _
  rw [lintegral_finset_sum _ (fun y _ => (meas_sqDist hf _ _).const_mul _), Finset.mul_sum]
  apply Finset.sum_congr rfl; intro y _
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    mul_assoc]
end cube
end FourierLib
end RandomIsetThreshold.Degree
open MeasureTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace FourierLib
open OAI.Problem313.BiasedFourier
section reals
variable {n r : ℕ}
lemma NSreal_identity {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (t : ℝ) (g : Cube n r → Vector n) :
    NSreal p t g = ∑ S : Finset (Edge n r), 2 * (1 - (1 - t) ^ S.card) * Ehat p g S := by
  unfold NSreal
  rw [pair_vec hp hp1]
  simp [Finset.prod_const]
lemma Nreal_identity {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (g : Cube n r → Vector n) :
    Nreal p g = ∑ S : Finset (Edge n r), Ehat p g S := norm_identity hp hp1 g
lemma bern_ineq (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (k : ℕ) : 1 - (1 - τ) ^ k ≤ τ * k := by
  have := one_add_mul_le_pow (a := -τ) (by linarith) k
  have e : (1 + -τ) = 1 - τ := by ring
  rw [e] at this
  nlinarith
lemma geom_form (x : ℝ) (k : ℕ) : 1 - (1 - x) ^ k = x * ∑ j ∈ Finset.range k, (1 - x) ^ j := by
  have := geom_sum_mul (1 - x) k
  linarith [this]
lemma A3_ineq (τ t : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1) (k : ℕ) :
    1 - (1 - τ) ^ k ≤ max (τ / t) 1 * (1 - (1 - t) ^ k) := by
  have hnn : 0 ≤ 1 - (1 - t) ^ k := by
    have : (1 - t) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith
  rcases le_total τ t with h | h
  · have : (1 - t) ^ k ≤ (1 - τ) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
    calc 1 - (1 - τ) ^ k ≤ 1 * (1 - (1 - t) ^ k) := by linarith
      _ ≤ max (τ / t) 1 * (1 - (1 - t) ^ k) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hnn
  · rw [geom_form τ, geom_form t]
    have hs : ∑ j ∈ Finset.range k, (1 - τ) ^ j ≤ ∑ j ∈ Finset.range k, (1 - t) ^ j :=
      Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (by linarith) (by linarith) j
    have hs0 : 0 ≤ ∑ j ∈ Finset.range k, (1 - t) ^ j :=
      Finset.sum_nonneg fun j _ => pow_nonneg (by linarith) j
    calc τ * ∑ j ∈ Finset.range k, (1 - τ) ^ j ≤ τ * ∑ j ∈ Finset.range k, (1 - t) ^ j :=
          mul_le_mul_of_nonneg_left hs hτ.le
      _ = (τ / t) * (t * ∑ j ∈ Finset.range k, (1 - t) ^ j) := by field_simp
      _ ≤ max (τ / t) 1 * (t * ∑ j ∈ Finset.range k, (1 - t) ^ j) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg ht.le hs0)
lemma A2_real {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1)
    (g : Cube n r → Vector n) : NSreal p τ g ≤ 2 * τ * Ireal p g := by
  rw [NSreal_identity hp hp1, Ireal_identity hp hp1, Finset.mul_sum]
  apply Finset.sum_le_sum; intro S _
  have := bern_ineq τ h0 h1 S.card
  have := Ehat_nonneg p g S
  nlinarith
lemma A3_real {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (τ t : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (ht : 0 < t) (ht1 : t ≤ 1) (g : Cube n r → Vector n) :
    NSreal p τ g ≤ max (τ / t) 1 * NSreal p t g := by
  rw [NSreal_identity hp hp1, NSreal_identity hp hp1, Finset.mul_sum]
  apply Finset.sum_le_sum; intro S _
  have := A3_ineq τ t hτ hτ1 ht ht1 S.card
  have := Ehat_nonneg p g S
  nlinarith
end reals
section degree
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma coeff_vanish (p : ℝ) (q : MvPolynomial ι ℝ) (S : Finset ι) (hS : q.totalDegree < S.card) :
    coeff p (fun x => MvPolynomial.eval (fun e => if x e then (1 : ℝ) else 0) q) S = 0 := by
  rw [coeff_eq]
  simp only [MvPolynomial.eval_eq, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero; intro d hd
  set U := d.support
  obtain ⟨i, hiS, hiU⟩ : ∃ i ∈ S, i ∉ U := by
    by_contra hc
    push Not at hc
    have h1 : S.card ≤ U.card := Finset.card_le_card hc
    have h2 : U.card ≤ d.sum (fun _ e => e) := by
      calc U.card = ∑ j ∈ U, 1 := by simp
        _ ≤ ∑ j ∈ U, d j := Finset.sum_le_sum (fun j hj =>
            Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj))
        _ = d.sum (fun _ e => e) := rfl
    have h3 := MvPolynomial.le_totalDegree hd
    omega
  have hfac : ∀ x : ι → Bool, weight p x * (MvPolynomial.coeff d q *
      ∏ j ∈ U, (if x j then (1 : ℝ) else 0) ^ d j) * char p S x =
      MvPolynomial.coeff d q * (weight p x * ∏ j, ((if j ∈ U then
        (if x j then (1 : ℝ) else 0) ^ d j else 1) * (if j ∈ S then chi p (x j) else 1))) := by
    intro x
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem Finset.univ U,
      Finset.prod_ite_mem Finset.univ S]
    simp only [Finset.univ_inter, char]
    ring
  simp_rw [hfac, ← Finset.mul_sum]
  rw [expectation_product' p (fun j b => (if j ∈ U then (if b then (1:ℝ) else 0) ^ d j else 1) *
    (if j ∈ S then chi p b else 1))]
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp only [if_neg hiU, if_pos hiS, one_mul]
  exact chi_mean p
end degree
end FourierLib
end RandomIsetThreshold.Degree
open MeasureTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace FourierLib
open OAI.Problem313.BiasedFourier
section mains
variable {n r : ℕ}
theorem mainA2 (p τ : unitInterval) (hp : 0 < (p : ℝ) ∧ (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Cube n r → Ω → Vector n) (hf : SeedMeasurable f) :
    noiseSensitivity p τ μ f ≤ ENNReal.ofReal (2 * (τ : ℝ)) * influence p μ f := by
  rw [NS_eq p τ μ f hf, influence_eq p μ f hf, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono; intro s
  dsimp only
  rw [← ENNReal.ofReal_mul (by linarith [τ.2.1])]
  apply ENNReal.ofReal_le_ofReal
  exact A2_real hp.1 hp.2 τ τ.2.1 τ.2.2 _
theorem mainA3 (p τ t : unitInterval) (hp : 0 < (p : ℝ) ∧ (p : ℝ) < 1)
    (hτ : 0 < (τ : ℝ)) (ht : 0 < (t : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Cube n r → Ω → Vector n) (hf : SeedMeasurable f) :
    noiseSensitivity p τ μ f ≤ ENNReal.ofReal (max ((τ : ℝ) / (t : ℝ)) 1) *
      noiseSensitivity p t μ f := by
  rw [NS_eq p τ μ f hf, NS_eq p t μ f hf, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono; intro s
  dsimp only
  rw [← ENNReal.ofReal_mul (le_max_of_le_right zero_le_one)]
  apply ENNReal.ofReal_le_ofReal
  exact A3_real hp.1 hp.2 τ t hτ τ.2.2 ht t.2.2 _
lemma Ehat_zero_of_degree {p : ℝ} (g : Cube n r → Vector n) (D : ℝ) (hg : DegreeLE g D)
    (S : Finset (Edge n r)) (hS : D < S.card) : Ehat p g S = 0 := by
  unfold Ehat
  apply Finset.sum_eq_zero; intro v _
  obtain ⟨q, hqD, hq⟩ := hg v
  have : (fun x => g x v) = fun x => MvPolynomial.eval (fun e => if x e then (1 : ℝ) else 0) q := by
    funext x; rw [hq x]
  rw [this, coeff_vanish p q S (by exact_mod_cast (lt_of_le_of_lt hqD hS))]
  ring
lemma Ireal_le_of_degree {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (g : Cube n r → Vector n) (D : ℝ)
    (hD : 0 ≤ D) (hg : DegreeLE g D) : Ireal p g ≤ D * Nreal p g := by
  rw [Ireal_identity hp hp1, Nreal_identity hp hp1, Finset.mul_sum]
  apply Finset.sum_le_sum; intro S _
  by_cases h : (S.card : ℝ) ≤ D
  · exact mul_le_mul_of_nonneg_right h (Ehat_nonneg p g S)
  · rw [Ehat_zero_of_degree g D hg S (lt_of_not_ge h)]; simp
theorem mainA1 (p : unitInterval) (hp : 0 < (p : ℝ) ∧ (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Cube n r → Ω → Vector n) (hf : SeedMeasurable f)
    (D : ℝ) (hD : 0 ≤ D) (hdeg : RandomDegreeLE μ f D) :
    influence p μ f ≤ ENNReal.ofReal D * normMoment p μ f := by
  rw [influence_eq p μ f hf, normMoment_eq p μ f hf, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hdeg] with s hs
  rw [← ENNReal.ofReal_mul hD]
  apply ENNReal.ofReal_le_ofReal
  exact Ireal_le_of_degree hp.1 hp.2 _ D hD hs
end mains
section proj
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma coeff_project {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (L : Finset (Finset ι))
    (g : (ι → Bool) → ℝ) (T : Finset ι) :
    coeff p (project p L g) T = if T ∈ L then coeff p g T else 0 := by
  rw [coeff_eq]
  unfold project
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ S ∈ L, ∑ x : ι → Bool, weight p x * (coeff p g S * char p S x) * char p T x =
      coeff p g S * (if S = T then 1 else 0) := by
    intro S _
    rw [← char_inner_product' hp hp1 S T, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _; ring
  rw [Finset.sum_congr rfl this]
  simp
lemma coeff_sub' (p : ℝ) (a b : (ι → Bool) → ℝ) (T : Finset ι) :
    coeff p (fun x => a x - b x) T = coeff p a T - coeff p b T := by
  rw [coeff_eq, coeff_eq, coeff_eq, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro x _; ring
noncomputable def charPoly (p : ℝ) (S : Finset ι) : MvPolynomial ι ℝ :=
  ∏ e ∈ S, (MvPolynomial.C (1 / Real.sqrt (p * (1 - p))) * (MvPolynomial.X e - MvPolynomial.C p))
lemma eval_charPoly (p : ℝ) (S : Finset ι) (x : ι → Bool) :
    MvPolynomial.eval (fun e => if x e then (1 : ℝ) else 0) (charPoly p S) = char p S x := by
  unfold charPoly char
  rw [map_prod]
  apply Finset.prod_congr rfl; intro e _
  simp only [map_mul, MvPolynomial.eval_C, map_sub, MvPolynomial.eval_X, chi]
  ring
lemma totalDegree_charPoly (p : ℝ) (S : Finset ι) : (charPoly p S).totalDegree ≤ S.card := by
  unfold charPoly
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  rw [Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum; intro e _
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_sub _ _).trans ?_
  rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
  simp
lemma degree_project (p : ℝ) (L : Finset (Finset ι)) (D : ℕ) (hL : ∀ S ∈ L, S.card ≤ D)
    (g : (ι → Bool) → ℝ) :
    ∃ q : MvPolynomial ι ℝ, q.totalDegree ≤ D ∧
      ∀ x, MvPolynomial.eval (fun e => if x e then (1 : ℝ) else 0) q = project p L g x := by
  refine ⟨∑ S ∈ L, MvPolynomial.C (coeff p g S) * charPoly p S, ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    apply Finset.sup_le; intro S hS
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (totalDegree_charPoly p S).trans (hL S hS)
  · intro x
    unfold project
    rw [map_sum]
    apply Finset.sum_congr rfl; intro S _
    rw [map_mul, MvPolynomial.eval_C, eval_charPoly]
end proj
section projmain
variable {n r : ℕ}
lemma fp_spec (p : unitInterval) (D : ℕ) (h : Cube n r → Vector n) :
    ∃ L : Finset (Finset (Edge n r)), (∀ T, T ∈ L ↔ T.card ≤ D) ∧
      ∀ v, (fun G => fourierProjection p D h G v) = project (p : ℝ) L (fun H => h H v) := by
  classical
  exact ⟨Finset.univ.filter (fun F : Finset (Edge n r) => F.card ≤ D), by simp, fun v => rfl⟩
lemma detNormMoment_eq (p : unitInterval) (g : Cube n r → Vector n) :
    detNormMoment p g = ENNReal.ofReal (Nreal (p : ℝ) g) := by
  unfold detNormMoment Nreal
  rw [lintegral_graphLaw, ENNReal.ofReal_sum_of_nonneg (fun x _ =>
    mul_nonneg (weight_nonneg p x) (sqNorm_nonneg' _))]
  apply Finset.sum_congr rfl; intro x _
  rw [ENNReal.ofReal_mul (weight_nonneg p x)]
lemma detInfluence_eq (p : unitInterval) (h : Cube n r → Vector n) :
    detInfluence p h = ENNReal.ofReal (Ireal (p : ℝ) h) := by
  unfold detInfluence
  rw [influence_eq p _ _ (fun G => measurable_const), lintegral_dirac]
theorem mainProj (p : unitInterval) (hp : 0 < (p : ℝ) ∧ (p : ℝ) < 1)
    (h : Cube n r → Vector n) (D : ℕ) :
    DegreeLE (fourierProjection p D h) (D : ℝ) ∧
    detNormMoment p (fourierProjection p D h) ≤ detNormMoment p h ∧
    ((D : ℝ≥0∞) + 1) *
        ∫⁻ G, ENNReal.ofReal (sqDist (fourierProjection p D h G) (h G)) ∂(graphLaw n r p) ≤
      detInfluence p h := by
  obtain ⟨L, hL, hfp⟩ := fp_spec p D h
  have hc : ∀ v T, coeff (p : ℝ) (fun G => fourierProjection p D h G v) T =
      if T.card ≤ D then coeff (p : ℝ) (fun G => h G v) T else 0 := by
    intro v T
    rw [hfp v, coeff_project hp.1 hp.2]
    exact if_congr (hL T) rfl rfl
  have hE : ∀ T, Ehat (p : ℝ) (fourierProjection p D h) T =
      if T.card ≤ D then Ehat (p : ℝ) h T else 0 := by
    intro T
    unfold Ehat
    simp_rw [hc]
    split_ifs <;> simp
  have hdiff : ∀ T, Ehat (p : ℝ) (fun G => fourierProjection p D h G - h G) T =
      if T.card ≤ D then 0 else Ehat (p : ℝ) h T := by
    intro T
    unfold Ehat
    simp only [Pi.sub_apply]
    simp_rw [coeff_sub', hc]
    split_ifs <;> simp
  refine ⟨?_, ?_, ?_⟩
  · intro v
    obtain ⟨q, hq, hev⟩ := degree_project (p : ℝ) L D (fun S hS => (hL S).1 hS) (fun H => h H v)
    refine ⟨q, by exact_mod_cast hq, fun G => ?_⟩
    rw [hev G]
    exact (congrFun (hfp v) G).symm
  · rw [detNormMoment_eq, detNormMoment_eq]
    apply ENNReal.ofReal_le_ofReal
    rw [Nreal_identity hp.1 hp.2, Nreal_identity hp.1 hp.2]
    apply Finset.sum_le_sum; intro T _
    rw [hE]; split_ifs
    · exact le_rfl
    · exact Ehat_nonneg _ _ _
  · have hint : ∫⁻ G, ENNReal.ofReal (sqDist (fourierProjection p D h G) (h G)) ∂(graphLaw n r p) =
        detNormMoment p (fun G => fourierProjection p D h G - h G) := by
      unfold detNormMoment
      apply lintegral_congr; intro G
      unfold sqDist sqNorm
      simp [Pi.sub_apply]
    rw [hint, detNormMoment_eq, detInfluence_eq, Nreal_identity hp.1 hp.2, Ireal_identity hp.1 hp.2]
    have hD1 : ((D : ℝ≥0∞) + 1) = ENNReal.ofReal ((D : ℝ) + 1) := by
      rw [ENNReal.ofReal_add (by positivity) zero_le_one]; simp
    rw [hD1, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro T _
    rw [hdiff]
    split_ifs with hT
    · simp only [mul_zero]; exact mul_nonneg (by positivity) (Ehat_nonneg _ _ _)
    · have : (D : ℝ) + 1 ≤ T.card := by
        have : D + 1 ≤ T.card := by omega
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_right this (Ehat_nonneg _ _ _)
end projmain
end FourierLib
end RandomIsetThreshold.Degree
open MeasureTheory
open scoped ENNReal BigOperators
universe u_claim_A_3
open RandomIsetThreshold.Degree
theorem solution
(n r : ℕ) (hr : 2 ≤ r) (p τ t : unitInterval) (hp : 0 < (p : ℝ) ∧ (p : ℝ) < 1)
    (hτ : 0 < (τ : ℝ)) (ht : 0 < (t : ℝ))
    {Ω : Type u_claim_A_3} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Cube n r → Ω → Vector n) (hf : SeedMeasurable f) :
    noiseSensitivity p τ μ f ≤ ENNReal.ofReal (max ((τ : ℝ) / (t : ℝ)) 1) *
      noiseSensitivity p t μ f :=
  FourierLib.mainA3 p τ t hp hτ ht μ f hf
