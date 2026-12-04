-- Prove2me | solution 1 for HiddenIntSDP.OracleBound.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T01:08:41.392486+00:00
-- url     : https://prove2.me/submissions/29c04ad0-1e0a-4597-8e28-174d6068b8a5

import Definitions.hex_4e.hex_75.Def_HiddenIntSDP_OracleBound_Proof

open HiddenIntSDP.OracleBound

theorem solution {n k d : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) (mu : Fin k → EuclideanSpace ℝ (Fin d))
    (sig : Fin n → Fin k) (hbal : Balanced n k sig) (g : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Matrix (Fin n) (Fin n) ℝ) (hY : SDPFeasible n k Y) :
    (1 / ell n k) * (S3 mu sig g Y + (1 / 4 : ℝ) * S4 mu sig Y) =
      ∑ j, ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), beta mu sig g j a * Xhat sig Y j a := by
  classical
  have hk0 : (k : ℝ) ≠ 0 := by
    have : 0 < k := by omega
    positivity
  have hsym : ∀ i j, (Y - Ystar sig) i j = (Y - Ystar sig) j i := by
    intro i j
    have h1 : Y i j = Y j i := by
      have := hY.2.2.1.isHermitian.apply j i
      simpa using this
    show Y i j - (if sig i = sig j then (1 : ℝ) else 0) =
      Y j i - (if sig j = sig i then (1 : ℝ) else 0)
    rw [h1]
    congr 1
    by_cases h : sig i = sig j
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun e => h e.symm)]
  have hrow : ∀ j, ∑ i, (Y - Ystar sig) j i = 0 := by
    intro j
    have h1 : ∑ i, Y j i = n / k := by
      have := congrFun hY.1 j
      simpa [Matrix.mulVec, dotProduct] using this
    have h2 : ∑ i, Ystar sig j i = n / k := by
      unfold Ystar
      rw [Finset.sum_boole]
      have hb := hbal (sig j)
      have hf : (Finset.univ.filter fun i => sig j = sig i) =
          Finset.univ.filter (fun i => sig i = sig j) := by
        ext i; simp [eq_comm]
      rw [hf, eq_div_iff hk0]
      exact_mod_cast hb
    simp only [Matrix.sub_apply, Finset.sum_sub_distrib, h1, h2, sub_self]
  have hβ0 : ∀ j, beta mu sig g j (sig j) = 0 := by
    intro j; unfold beta; simp
  have hβ : ∀ j i, beta mu sig g j (sig i) =
      inner ℝ (mu (sig i)) (g j) - inner ℝ (mu (sig j)) (g j) -
        kappa * (‖mu (sig j)‖ ^ 2 + ‖mu (sig i)‖ ^ 2 -
          2 * inner ℝ (mu (sig j)) (mu (sig i))) := by
    intro j i
    unfold beta
    rw [inner_sub_left, norm_sub_sq_real]
    ring
  have hG : ∀ i j, (Gmat g * (EH mu sig).transpose) i j = inner ℝ (mu (sig j)) (g i) := by
    intro i j
    simp [Matrix.mul_apply, Gmat, EH, PiLp.inner_apply]
  have hE : ∀ i j, (EH mu sig * (EH mu sig).transpose) i j =
      inner ℝ (mu (sig i)) (mu (sig j)) := by
    intro i j
    simp [Matrix.mul_apply, EH, PiLp.inner_apply, mul_comm]
  unfold S3 S4 frob
  simp only [hG, hE]
  have hR : ∀ j, ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j),
      beta mu sig g j a * Xhat sig Y j a =
      (1 / ell n k) * ∑ i, beta mu sig g j (sig i) * (Y - Ystar sig) j i := by
    intro j
    rw [Finset.sum_filter]
    have h0 : ∀ a, (if a ≠ sig j then beta mu sig g j a * Xhat sig Y j a else 0) =
        beta mu sig g j a * Xhat sig Y j a := by
      intro a
      by_cases h : a = sig j
      · rw [if_neg (not_not.mpr h), h, hβ0, zero_mul]
      · rw [if_pos h]
    simp only [h0]
    unfold Xhat
    have hf := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := sig)
      (fun _ _ => Finset.mem_univ _) (fun i => beta mu sig g j (sig i) * (Y - Ystar sig) j i)
    rw [← hf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : ∑ i ∈ Finset.univ.filter (fun i => sig i = a),
        beta mu sig g j (sig i) * (Y - Ystar sig) j i =
        beta mu sig g j a * ∑ i ∈ Finset.univ.filter (fun i => sig i = a),
          (Y - Ystar sig) j i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    rw [this]
    ring
  simp only [hR]
  rw [← Finset.mul_sum]
  congr 1
  generalize Y - Ystar sig = M at hsym hrow ⊢
  have e : ∀ j i, beta mu sig g j (sig i) * M j i =
      M j i * inner ℝ (mu (sig i)) (g j) + 1 / 4 * (M j i * inner ℝ (mu (sig j)) (mu (sig i))) -
        inner ℝ (mu (sig j)) (g j) * M j i - kappa * ‖mu (sig j)‖ ^ 2 * M j i -
        kappa * ‖mu (sig i)‖ ^ 2 * M j i := by
    intro j i
    rw [hβ]
    unfold kappa
    ring
  rw [Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => e j i))]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have z1 : ∑ j, ∑ i, inner ℝ (mu (sig j)) (g j) * M j i = 0 := by
    simp only [← Finset.mul_sum, hrow, mul_zero, Finset.sum_const_zero]
  have z2 : ∑ j, ∑ i, kappa * ‖mu (sig j)‖ ^ 2 * M j i = 0 := by
    simp only [← Finset.mul_sum, hrow, mul_zero, Finset.sum_const_zero]
  have z3 : ∑ j, ∑ i, kappa * ‖mu (sig i)‖ ^ 2 * M j i = 0 := by
    rw [Finset.sum_comm]
    have : ∀ i, ∑ j, kappa * ‖mu (sig i)‖ ^ 2 * M j i = kappa * ‖mu (sig i)‖ ^ 2 * ∑ j, M i j := by
      intro i
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hsym j i]
    simp only [this, hrow, mul_zero, Finset.sum_const_zero]
  rw [z1, z2, z3]
  simp only [Finset.mul_sum]
  ring
