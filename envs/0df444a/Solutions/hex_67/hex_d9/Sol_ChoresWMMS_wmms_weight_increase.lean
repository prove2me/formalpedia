-- Prove2me | solution 1 for ChoresWMMS.wmms_weight_increase
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:08:14.906237+00:00
-- url     : https://prove2.me/submissions/381a33ea-0463-426b-9738-224e18fe0730

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open ChoresWMMS Finset

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I I' : ChoresWMMS.Instance N M) (hI : I.Valid) (hv : I'.v = I.v)
    (hw : ∀ j, I.w j ≤ I'.w j) (i : N) :
    WMMS I' i ≤ I'.w i / I.w i * WMMS I i ∧
    ∀ c : ℝ, I'.w i ≤ c * I.w i → WMMS I' i ≤ c * WMMS I i := by
  obtain ⟨B, -, hB⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := M → N))
    (fun A => unfairness I i A)
  have hwpos : ∀ j, 0 < I.w j := hI.1
  have hw'pos : ∀ j, 0 < I'.w j := fun j => lt_of_lt_of_le (hwpos j) (hw j)
  have hcost : ∀ S, I'.cost i S = I.cost i S := by
    intro S; simp [Instance.cost, hv]
  have hcnn : ∀ S, 0 ≤ I.cost i S := fun S => Finset.sum_nonneg (fun e _ => hI.2 i e)
  have hWI : WMMS I i = I.w i * unfairness I i B := by unfold WMMS; rw [hB]
  have hU : unfairness I' i B ≤ unfairness I i B := by
    unfold unfairness
    apply Finset.sup'_le
    intro j _
    rw [hcost]
    exact le_trans (div_le_div_of_nonneg_left (hcnn _) (hwpos j) (hw j))
      (Finset.le_sup' (fun j => I.cost i (bundle B j) / I.w j) (mem_univ j))
  have hW' : WMMS I' i ≤ I'.w i * unfairness I i B := by
    unfold WMMS
    refine mul_le_mul_of_nonneg_left (le_trans (Finset.inf'_le _ (mem_univ B)) hU)
      (hw'pos i).le
  have hUnn : 0 ≤ unfairness I i B := by
    unfold unfairness
    exact le_trans (div_nonneg (hcnn _) (hwpos i).le)
      (Finset.le_sup' (fun j => I.cost i (bundle B j) / I.w j) (mem_univ i))
  have h1 : WMMS I' i ≤ I'.w i / I.w i * WMMS I i := by
    rw [hWI, ← mul_assoc, div_mul_cancel₀ _ (hwpos i).ne']; exact hW'
  refine ⟨h1, fun c hc => ?_⟩
  rw [hWI]
  calc WMMS I' i ≤ I'.w i * unfairness I i B := hW'
    _ ≤ c * I.w i * unfairness I i B := mul_le_mul_of_nonneg_right hc hUnn
    _ = c * (I.w i * unfairness I i B) := by ring
