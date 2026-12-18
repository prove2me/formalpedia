-- Prove2me | solution 1 for ChoresWMMS.a2_pipeline
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:59:14.009584+00:00
-- url     : https://prove2.me/submissions/e1b11a2b-e971-490e-8f5c-8e07c370a6ca

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model
import Theorems.hex_95.hex_20.Thm_ChoresWMMS_lp_round_two

open ChoresWMMS Finset in
theorem solution {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : I.Valid)
    (α ε : ℝ) (hα : 1 ≤ α) (hε : 0 < ε) (μ : Fin n → ℝ)
    (hμ : ∀ i, WMMS I i ≤ μ i ∧ μ i ≤ (1 + ε / (2 * α)) * WMMS I i)
    (hex : ∃ A : Fin m → Fin n, IsApproxWMMS I α A) :
    (∃ x : Fin n → Fin m → ℝ, (∀ i j, 0 ≤ x i j) ∧ (∀ j, ∑ i, x i j = 1) ∧
      (∀ i j, 0 < x i j → I.v i j ≤ α * μ i) ∧ (∀ i, ∑ j, I.v i j * x i j ≤ α * μ i)) ∧
    ∀ x : Fin n → Fin m → ℝ, (∀ i j, 0 ≤ x i j) → (∀ j, ∑ i, x i j = 1) →
      (∀ i j, 0 < x i j → I.v i j ≤ α * μ i) → (∀ i, ∑ j, I.v i j * x i j ≤ α * μ i) →
      ∃ A : Fin m → Fin n, IsApproxWMMS I (2 * α + ε) A := by
  have hv := hI.2
  have hα0 : 0 < α := by linarith
  -- WMMS is nonnegative
  have hW0 : ∀ i, 0 ≤ WMMS I i := by
    intro i
    unfold WMMS
    apply mul_nonneg (hI.1 i).le
    apply Finset.le_inf'
    intro A _
    unfold unfairness
    refine le_trans ?_ (Finset.le_sup' _ (mem_univ i))
    exact div_nonneg (Finset.sum_nonneg (fun e _ => hv i e)) (hI.1 i).le
  constructor
  · obtain ⟨A, hA⟩ := hex
    refine ⟨fun i j => if A j = i then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro i j; show (0:ℝ) ≤ if A j = i then 1 else 0; split_ifs <;> norm_num
    · intro j; simp
    · intro i j hpos
      have hAj : A j = i := by by_contra h; simp [h] at hpos
      have h1 : I.v i j ≤ I.cost i (bundle A i) :=
        Finset.single_le_sum (fun x _ => hv i x) (by simp [bundle, hAj])
      have h2 := hA i
      have h3 := mul_le_mul_of_nonneg_left (hμ i).1 hα0.le
      linarith
    · intro i
      have : ∑ j, I.v i j * (if A j = i then 1 else 0) = I.cost i (bundle A i) := by
        unfold Instance.cost bundle
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
      rw [this]
      have h2 := hA i
      have h3 := mul_le_mul_of_nonneg_left (hμ i).1 hα0.le
      linarith
  · intro x hx0 hx1 helig hload
    obtain ⟨A, hA⟩ := lp_round_two I hI (fun i => α * μ i) x hx0 hx1 helig hload
    refine ⟨A, fun i => ?_⟩
    have h1 := hA i
    have h2 := mul_le_mul_of_nonneg_left (hμ i).2 (by linarith : (0:ℝ) ≤ 2 * α)
    have h3 : 2 * α * ((1 + ε / (2 * α)) * WMMS I i) = (2 * α + ε) * WMMS I i := by
      field_simp
    linarith
