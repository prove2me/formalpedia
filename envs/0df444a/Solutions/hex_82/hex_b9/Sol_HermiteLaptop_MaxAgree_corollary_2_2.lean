-- Prove2me | solution 1 for HermiteLaptop.MaxAgree.corollary_2_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:12:43.959999+00:00
-- url     : https://prove2.me/submissions/66613fa2-52aa-4915-a652-56bd8cb20fe9

import Mathlib
import Definitions.hex_ed.hex_05.Def_HermiteLaptop_MaxAgree_Mixture
import Theorems.hex_db.hex_d2.Thm_HermiteLaptop_MaxAgree_eq_8_9

namespace HermiteLaptop.MaxAgree.Cor22

open HermiteLaptop.MaxAgree

/-- Partial geometric sum `1 + ρ + … + ρ^{m-1}`. -/
noncomputable def gsum (m : ℕ) (ρ : ℝ) : ℝ := ∑ j ∈ Finset.range m, ρ ^ j

/-- Its derivative `Σ_{j<m} j ρ^{j-1}`. -/
noncomputable def dsum (m : ℕ) (ρ : ℝ) : ℝ := ∑ j ∈ Finset.range m, (j : ℝ) * ρ ^ (j - 1)

lemma dsum_odd_nonneg (ρ : ℝ) (hρ : -1 / 2 ≤ ρ) (n : ℕ) : 0 ≤ dsum (2 * n + 1) ρ := by
  induction n with
  | zero => simp [dsum]
  | succ n ih =>
    have h : dsum (2 * (n + 1) + 1) ρ =
        dsum (2 * n + 1) ρ + ρ ^ (2 * n) * ((2 * n + 1) + (2 * n + 2) * ρ) := by
      simp only [dsum, show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ]
      have e1 : (2 * n + 1 - 1) = 2 * n := by omega
      have e2 : (2 * n + 1 + 1 - 1) = 2 * n + 1 := by omega
      rw [e1, e2, pow_succ]; push_cast; ring
    rw [h]
    have h1 : 0 ≤ ρ ^ (2 * n) := by rw [pow_mul]; positivity
    have h2 : 0 ≤ (2 * (n : ℝ) + 1) + (2 * n + 2) * ρ := by nlinarith
    have := mul_nonneg h1 h2
    linarith

lemma dsum_nonneg (ρ : ℝ) (hρ : -1 / 2 ≤ ρ) (m : ℕ) : 0 ≤ dsum m ρ := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' m
  · cases n with
    | zero => simp [dsum]
    | succ n =>
      have h : dsum (2 * (n + 1)) ρ = dsum (2 * n + 1) ρ + (2 * n + 1) * ρ ^ (2 * n) := by
        simp only [dsum, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ]
        rw [show 2 * n + 1 - 1 = 2 * n by omega]; push_cast; ring
      rw [h]
      have h1 : 0 ≤ ρ ^ (2 * n) := by rw [pow_mul]; positivity
      have := dsum_odd_nonneg ρ hρ n
      positivity
  · exact dsum_odd_nonneg ρ hρ n

lemma gsum_hasDerivAt (m : ℕ) (ρ : ℝ) : HasDerivAt (gsum m) (dsum m ρ) ρ := by
  unfold gsum dsum
  exact HasDerivAt.fun_sum (u := Finset.range m) (A := fun j x => x ^ j)
    (A' := fun j => (j : ℝ) * ρ ^ (j - 1)) (x := ρ) (fun j _ => hasDerivAt_pow j ρ)

lemma gsum_mono {m : ℕ} : MonotoneOn (gsum m) (Set.Ici (-1 / 2 : ℝ)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · exact fun x _ => (gsum_hasDerivAt m x).continuousAt.continuousWithinAt
  · exact fun x _ => (gsum_hasDerivAt m x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(gsum_hasDerivAt m x).deriv]
    exact dsum_nonneg x (le_of_lt hx) m

lemma collisionProb_one (k : ℕ) : collisionProb k 1 = 1 := by
  unfold collisionProb
  have : {p : (Fin k → ℝ) × (Fin k → ℝ) | spokeIndex p.1 = spokeIndex (corrPartner 1 p.1 p.2)}
      = Set.univ := by
    ext p
    have hc : corrPartner 1 p.1 p.2 = p.1 := by funext q; simp [corrPartner]
    simp [hc]
  have hP : MeasureTheory.IsProbabilityMeasure ((gaussPi k).prod (gaussPi k)) := by
    unfold gaussPi; infer_instance
  rw [this, MeasureTheory.measure_univ]
  rfl

lemma collisionProb_nonneg (k : ℕ) (ρ : ℝ) : 0 ≤ collisionProb k ρ := ENNReal.toReal_nonneg

lemma collisionProb_le_one (k : ℕ) (ρ : ℝ) : collisionProb k ρ ≤ 1 := by
  unfold collisionProb
  have : MeasureTheory.IsProbabilityMeasure ((gaussPi k).prod (gaussPi k)) := by
    unfold gaussPi; infer_instance
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using MeasureTheory.prob_le_one)

/-- `R_k(ρ) = Σ_m c_{k,m} (1 + ρ + … + ρ^{m-1})` on `[−1/2, 1)`. -/
lemma R_hasSum (k : ℕ) (hk : 1 ≤ k) (ρ : ℝ) (hρ : ρ ∈ Set.Ico (-1 / 2 : ℝ) 1) :
    HasSum (fun m => coeffC k m * gsum m ρ) ((1 - collisionProb k ρ) / (1 - ρ)) := by
  have H := eq_8_9 k hk
  have h1 : HasSum (fun m : ℕ => coeffC k m * (1 : ℝ) ^ m) (collisionProb k 1) :=
    ((H.1 1 ⟨by norm_num, le_rfl⟩).2.2)
  rw [collisionProb_one] at h1
  have hρ' : ρ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hρ.1], hρ.2.le⟩
  have h2 := (H.1 ρ hρ').2.2
  have h3 := (h1.sub h2).div_const (1 - ρ)
  have e : (fun m => coeffC k m * gsum m ρ) =
      (fun i => (coeffC k i * 1 ^ i - coeffC k i * ρ ^ i) / (1 - ρ)) := by
    funext m
    have hne : ρ - 1 ≠ 0 := by linarith [hρ.2]
    have hne' : 1 - ρ ≠ 0 := by linarith [hρ.2]
    unfold gsum
    rw [geom_sum_eq (by linarith [hρ.2] : ρ ≠ 1)]
    field_simp
    ring
  rw [e]; exact h3

lemma lemma21 (k : ℕ) (hk : 1 ≤ k) :
    MonotoneOn (fun ρ : ℝ => (1 - collisionProb k ρ) / (1 - ρ)) (Set.Ico (-1 / 2 : ℝ) 1) := by
  intro a ha b hb hab
  refine hasSum_le (fun m => ?_) (R_hasSum k hk a ha) (R_hasSum k hk b hb)
  exact mul_le_mul_of_nonneg_left (gsum_mono ha.1 hb.1 hab) ((eq_8_9 k hk).2 m).2

lemma mix_hasSum (μ : Mixture) (ρ : ℝ) :
    HasSum (fun k => μ.lam k * ((1 - collisionProb k ρ) / (1 - ρ)))
      ((1 - μ.collision ρ) / (1 - ρ)) := by
  have hs : Summable (fun k => μ.lam k * collisionProb k ρ) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (μ.lam_nonneg k) (collisionProb_nonneg k ρ))
      (fun k => mul_le_of_le_one_right (μ.lam_nonneg k) (collisionProb_le_one k ρ))
      μ.lam_sum.summable
  have h := (μ.lam_sum.sub hs.hasSum).div_const (1 - ρ)
  have e : (fun k => μ.lam k * ((1 - collisionProb k ρ) / (1 - ρ))) =
      (fun i => (μ.lam i - μ.lam i * collisionProb i ρ) / (1 - ρ)) := by
    funext k; ring
  rw [e]; exact h

end HermiteLaptop.MaxAgree.Cor22

open HermiteLaptop.MaxAgree HermiteLaptop.MaxAgree.Cor22 in
theorem solution (μ : HermiteLaptop.MaxAgree.Mixture) :
    MonotoneOn (fun ρ : ℝ => (1 - μ.collision ρ) / (1 - ρ)) (Set.Ico (-1 / 2 : ℝ) 1) := by
  intro a ha b hb hab
  refine hasSum_le (fun k => ?_) (mix_hasSum μ a) (mix_hasSum μ b)
  by_cases hK : k ∈ μ.K
  · exact mul_le_mul_of_nonneg_left (lemma21 k (μ.K_pos k hK) ha hb hab) (μ.lam_nonneg k)
  · simp [μ.lam_zero_off k hK]
