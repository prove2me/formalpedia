-- Prove2me | solution 1 for GL2QFT.Circuits.coherentTrials_tensorError
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-12-02T17:17:48.644144+00:00
-- url     : https://prove2.me/submissions/1927bb1d-70dd-439e-9e90-237128d1c5eb

import Definitions.hex_f1.hex_53.Def_GL2QFT_Circuits_TrialBatch
set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open GL2QFT.Circuits.ShorSampling GL2QFT.Circuits.TrialBatch ShorCleanCodesRL ShorCleanSemanticsRL


namespace BatchTensorEstimate

private def multilinear {K : Type} [Fintype K] {M : ℕ} (a : Fin M → EuclideanSpace ℂ K) :
    EuclideanSpace ℂ (Fin M → K) := WithLp.toLp 2 fun q => ∏ i, a i (q i)

private lemma norm_product {K : Type} [Fintype K] {M : ℕ} (a : Fin M → EuclideanSpace ℂ K) :
    ‖multilinear a‖ = ∏ i, ‖a i‖ := by
  classical
  apply (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg (fun _ _ => norm_nonneg _))).mp
  rw [EuclideanSpace.norm_sq_eq, ← Finset.prod_pow]
  simp only [multilinear, WithLp.ofLp_toLp, norm_prod, ← Finset.prod_pow, EuclideanSpace.norm_sq_eq]
  exact (Fintype.prod_sum (fun i (b : K) => ‖a i b‖^2)).symm

end BatchTensorEstimate
open BatchTensorEstimate

theorem solution
    {K : Type} [Fintype K] (M : ℕ) (v z : EuclideanSpace ℂ K)
    (hv : ‖v‖ ≤ 1) (hz : ‖z‖ ≤ 2) :
    ‖tensorArray M v - tensorArray M z‖ ≤ (M : ℝ) * 2^M * ‖v-z‖ := by
  classical
  let factor := fun (n : ℕ) (i : Fin M) => if i.val < n then z else v
  let path := fun n => multilinear (factor n)
  have step {j : ℕ} (hj : j < M) : ‖path j - path (j+1)‖ ≤ 2^M * ‖v-z‖ := by
    let k : Fin M := ⟨j,hj⟩
    let delta := Function.update (factor j) k (v-z)
    have heq : path j - path (j+1) = multilinear delta := by
      apply WithLp.ofLp_injective
      funext q
      simp only [path, multilinear, PiLp.sub_apply, WithLp.ofLp_toLp]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
          ← Finset.mul_prod_erase Finset.univ (fun i => (factor (j+1) i) (q i)) (Finset.mem_univ k),
          ← Finset.mul_prod_erase Finset.univ (fun i => (delta i) (q i)) (Finset.mem_univ k)]
      have hs (i : Fin M) (hi : i ∈ Finset.univ.erase k) : factor (j+1) i = factor j i := by
        have hne : i.val ≠ j := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        by_cases h : i.val < j <;> simp [factor,h,show (i.val<j+1) ↔ i.val<j by omega]
      have hd (i : Fin M) (hi : i ∈ Finset.univ.erase k) : delta i = factor j i :=
        Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
      rw [Finset.prod_congr rfl (fun i hi => congrArg (fun (x : EuclideanSpace ℂ K) => x (q i)) (hs i hi)),
          Finset.prod_congr rfl (fun i hi => congrArg (fun (x : EuclideanSpace ℂ K) => x (q i)) (hd i hi))]
      simp [factor,delta,k,PiLp.sub_apply,sub_mul]
    rw [heq,norm_product,←Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hbound : (∏ i ∈ Finset.univ.erase k, ‖delta i‖) ≤ 2^M := by
      calc
        _ ≤ ∏ _i ∈ Finset.univ.erase k, (2:ℝ) := by
          apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          intro i hi
          rw [show delta i = factor j i from Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _]
          dsimp [factor]
          split <;> linarith
        _ ≤ _ := by
          simp only [Finset.prod_const]
          exact pow_le_pow_right₀ (by norm_num) (le_trans (Finset.card_le_card (Finset.erase_subset _ _)) (by simp))
    rw [show delta k = v-z from Function.update_self ..,mul_comm]
    exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
  have telescope (j : ℕ) (hj : j ≤ M) :
      ‖path 0 - path j‖ ≤ (j:ℝ)*(2^M*‖v-z‖) := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        _ ≤ ‖path 0 - path j‖ + ‖path j - path (j+1)‖ := norm_sub_le_norm_sub_add_norm_sub ..
        _ ≤ (j:ℝ)*(2^M*‖v-z‖) + 2^M*‖v-z‖ := add_le_add (ih (by omega)) (step (by omega))
        _ = _ := by push_cast; ring
  simpa [path,multilinear,factor,tensorArray,mul_assoc] using telescope M le_rfl
