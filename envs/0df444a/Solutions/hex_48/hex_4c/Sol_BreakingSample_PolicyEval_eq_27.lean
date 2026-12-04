-- Prove2me | solution 1 for BreakingSample.PolicyEval.eq_27
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T01:47:36.826166+00:00
-- url     : https://prove2.me/submissions/cadbca3a-c15d-4445-bcca-5d302988c69f

import Mathlib
import Definitions.hex_33.hex_de.Def_FoundationsML_ReinforcementLearning_IsTransitionKernel
import Definitions.hex_f8.hex_69.Def_BreakingSample_Perturbed_Model

namespace BreakingSampleAux

open FoundationsML.ReinforcementLearning BreakingSample.Perturbed

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]

theorem indTrans (P : S → A → S → ℝ) (π : S → A) (s s' : S) :
    InducedTransition (detPolicy π) P s s' = policyMatrix P π s s' := by
  unfold InducedTransition detPolicy policyMatrix
  simp

theorem indRew (r : S → A → ℝ) (π : S → A) (s : S) :
    InducedReward (detPolicy π) r s = policyReward r π s := by
  unfold InducedReward detPolicy policyReward
  simp

theorem occ (P : S → A → S → ℝ) (π : S → A) (s : S) :
    ∀ (t : ℕ) (s' : S), OccupationDist (detPolicy π) P s t s' = (policyMatrix P π ^ t) s s'
  | 0, s' => by
      show (if s' = s then (1 : ℝ) else 0) = _
      rw [pow_zero, Matrix.one_apply]
      by_cases h : s' = s
      · subst h; simp
      · simp [h, Ne.symm h]
  | t + 1, s' => by
      show (∑ x, OccupationDist (detPolicy π) P s t x * InducedTransition (detPolicy π) P x s') = _
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun x _ => by rw [occ P π s t x, indTrans]

theorem value_eq (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ) (π : S → A) (s : S) :
    value P r γ π s =
      ∑' t : ℕ, γ ^ t * (Matrix.mulVec (policyMatrix P π ^ t) (policyReward r π)) s := by
  unfold value PolicyValue
  congr 1
  funext t
  congr 1
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun x _ => by rw [occ, indRew]

theorem stoch (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (π : S → A) :
    ∀ t : ℕ, (∀ s s', 0 ≤ (policyMatrix P π ^ t) s s') ∧
      ∀ s, ∑ s', (policyMatrix P π ^ t) s s' = 1
  | 0 => by
      refine ⟨fun s s' => ?_, fun s => ?_⟩
      · rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
      · simp [Matrix.one_apply]
  | t + 1 => by
      obtain ⟨h0, h1⟩ := stoch P hP π t
      refine ⟨fun s s' => ?_, fun s => ?_⟩
      · rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg fun x _ => mul_nonneg (h0 s x) ((hP x (π x)).1 s')
      · simp only [pow_succ, Matrix.mul_apply]
        rw [Finset.sum_comm]
        have : ∀ x, ∑ s', (policyMatrix P π ^ t) s x * policyMatrix P π x s' =
            (policyMatrix P π ^ t) s x := fun x => by
          rw [← Finset.mul_sum]
          have := (hP x (π x)).2
          unfold policyMatrix
          rw [this, mul_one]
        simp only [this]
        exact h1 s

theorem mv_bound (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (π : S → A) (v : S → ℝ) (B : ℝ)
    (hv : ∀ x, |v x| ≤ B) (t : ℕ) (s : S) :
    |(Matrix.mulVec (policyMatrix P π ^ t) v) s| ≤ B := by
  obtain ⟨h0, h1⟩ := stoch P hP π t
  simp only [Matrix.mulVec, dotProduct]
  calc |∑ x, (policyMatrix P π ^ t) s x * v x|
      ≤ ∑ x, |(policyMatrix P π ^ t) s x * v x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, (policyMatrix P π ^ t) s x * B := Finset.sum_le_sum fun x _ => by
        rw [abs_mul, abs_of_nonneg (h0 s x)]
        exact mul_le_mul_of_nonneg_left (hv x) (h0 s x)
    _ = B := by rw [← Finset.sum_mul, h1 s, one_mul]

theorem summ (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → A) (v : S → ℝ) (s : S) :
    Summable fun t : ℕ => γ ^ t * (Matrix.mulVec (policyMatrix P π ^ t) v) s := by
  have hB : ∀ x, |v x| ≤ ∑ y, |v y| := fun x =>
    Finset.single_le_sum (f := fun y => |v y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right (∑ y, |v y|))
    fun t => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
  exact mul_le_mul_of_nonneg_left (mv_bound P hP π v _ hB t s) (pow_nonneg hγ₀ t)

theorem val_diff (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (γ : ℝ) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (r r' : S → A → ℝ) (D : ℝ) (hD : ∀ s a, |r s a - r' s a| ≤ D) (π : S → A)
    (s : S) : |value P r γ π s - value P r' γ π s| ≤ D / (1 - γ) := by
  rw [value_eq, value_eq, ← Summable.tsum_sub (summ P hP γ hγ₀ hγ₁ π _ s)
    (summ P hP γ hγ₀ hγ₁ π _ s)]
  have hs : HasSum (fun t : ℕ => γ ^ t * D) (D / (1 - γ)) := by
    have := (hasSum_geometric_of_lt_one hγ₀ hγ₁).mul_right D
    rwa [inv_mul_eq_div] at this
  have := tsum_of_norm_bounded hs (f := fun t : ℕ =>
    γ ^ t * (Matrix.mulVec (policyMatrix P π ^ t) (policyReward r π)) s -
      γ ^ t * (Matrix.mulVec (policyMatrix P π ^ t) (policyReward r' π)) s) (fun t => by
    rw [← mul_sub, ← Pi.sub_apply, ← Matrix.mulVec_sub, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (pow_nonneg hγ₀ t)]
    exact mul_le_mul_of_nonneg_left (mv_bound P hP π _ D (fun x => hD x (π x)) t s)
      (pow_nonneg hγ₀ t))
  rwa [Real.norm_eq_abs] at this

theorem opt_diff [Nonempty A] (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r r' : S → A → ℝ) (D : ℝ) (hD : ∀ s a, |r s a - r' s a| ≤ D)
    (s : S) : |optValue P r γ s - optValue P r' γ s| ≤ D / (1 - γ) := by
  unfold optValue
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add, Finset.sup'_le_iff]
    intro π _
    have h := (abs_sub_le_iff.mp (val_diff P hP γ hγ₀ hγ₁ r r' D hD π s)).1
    have h2 := Finset.le_sup' (fun π : S → A => value P r' γ π s) (Finset.mem_univ π)
    linarith
  · rw [sub_le_iff_le_add, Finset.sup'_le_iff]
    intro π _
    have h := (abs_sub_le_iff.mp (val_diff P hP γ hγ₀ hγ₁ r r' D hD π s)).2
    have h2 := Finset.le_sup' (fun π : S → A => value P r γ π s) (Finset.mem_univ π)
    linarith

end BreakingSampleAux

open FoundationsML.ReinforcementLearning Matrix BreakingSampleAux in
theorem solution {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (r : S → A → ℝ) (γ : ℝ) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : S → A) :
    (∀ s, BreakingSample.Perturbed.value P r γ π s =
        BreakingSample.Perturbed.policyReward r π s +
          γ * (BreakingSample.Perturbed.policyMatrix P π *ᵥ
            BreakingSample.Perturbed.value P r γ π) s) ∧
      BreakingSample.Perturbed.value P r γ π =
        BreakingSample.Perturbed.resolvent P γ π *ᵥ BreakingSample.Perturbed.policyReward r π := by
  have hbell : ∀ s, BreakingSample.Perturbed.value P r γ π s =
      BreakingSample.Perturbed.policyReward r π s +
        γ * (BreakingSample.Perturbed.policyMatrix P π *ᵥ
          BreakingSample.Perturbed.value P r γ π) s := by
    intro s
    have hsum := summ P hP γ hγ₀ hγ₁ π (BreakingSample.Perturbed.policyReward r π)
    rw [value_eq, (hsum s).tsum_eq_zero_add]
    have h0 : γ ^ 0 * ((BreakingSample.Perturbed.policyMatrix P π ^ 0) *ᵥ
        BreakingSample.Perturbed.policyReward r π) s =
        BreakingSample.Perturbed.policyReward r π s := by simp
    rw [h0]
    congr 1
    have hstep : ∀ t : ℕ, γ ^ (t + 1) * ((BreakingSample.Perturbed.policyMatrix P π ^ (t + 1)) *ᵥ
        BreakingSample.Perturbed.policyReward r π) s =
        ∑ x, γ * (BreakingSample.Perturbed.policyMatrix P π s x *
          (γ ^ t * ((BreakingSample.Perturbed.policyMatrix P π ^ t) *ᵥ
            BreakingSample.Perturbed.policyReward r π) x)) := by
      intro t
      rw [pow_succ' (BreakingSample.Perturbed.policyMatrix P π), ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    simp only [hstep]
    rw [Summable.tsum_finsetSum (fun x _ => ((hsum x).mul_left _).mul_left _)]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [tsum_mul_left, tsum_mul_left, value_eq]
    simp only [Matrix.mulVec, dotProduct]
  refine ⟨hbell, ?_⟩
  have hAV : (1 - γ • BreakingSample.Perturbed.policyMatrix P π) *ᵥ
      BreakingSample.Perturbed.value P r γ π = BreakingSample.Perturbed.policyReward r π := by
    funext s
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    linarith [hbell s]
  have hinj0 : ∀ x : S → ℝ, (1 - γ • BreakingSample.Perturbed.policyMatrix P π) *ᵥ x = 0 →
      x = 0 := by
    intro x hx
    rcases isEmpty_or_nonempty S with hS | hS
    · funext s; exact isEmptyElim s
    obtain ⟨s₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun s => |x s|)
      Finset.univ_nonempty
    have h1 := congrFun hx s₀
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] at h1
    have h2 := mv_bound P hP π x (|x s₀|) (fun y => hmax y (Finset.mem_univ y)) 1 s₀
    rw [pow_one] at h2
    have h3 : |x s₀| = γ * |(BreakingSample.Perturbed.policyMatrix P π *ᵥ x) s₀| := by
      have : x s₀ = γ * (BreakingSample.Perturbed.policyMatrix P π *ᵥ x) s₀ := by linarith
      rw [this, abs_mul, abs_of_nonneg hγ₀]
    have h4 : |x s₀| = 0 := by
      have := abs_nonneg (x s₀)
      nlinarith [abs_nonneg ((BreakingSample.Perturbed.policyMatrix P π *ᵥ x) s₀)]
    funext s
    have := hmax s (Finset.mem_univ s)
    rw [h4] at this
    exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
  have hinj : Function.Injective
      (1 - γ • BreakingSample.Perturbed.policyMatrix P π).mulVec := by
    intro x y hxy
    have := hinj0 (x - y) (by rw [Matrix.mulVec_sub, hxy, sub_self])
    exact sub_eq_zero.mp this
  have hunit := Matrix.mulVec_injective_iff_isUnit.mp hinj
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  unfold BreakingSample.Perturbed.resolvent
  rw [← hAV, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
