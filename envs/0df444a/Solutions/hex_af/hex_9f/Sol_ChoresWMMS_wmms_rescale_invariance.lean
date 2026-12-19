-- Prove2me | solution 1 for ChoresWMMS.wmms_rescale_invariance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:34:53.503065+00:00
-- url     : https://prove2.me/submissions/6d108e76-34e1-4cc6-a931-64e4c45bce9c

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open ChoresWMMS Finset

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I I' : ChoresWMMS.Instance N M) (hpos : ∀ j, 0 < I.w j)
    (s V : ℝ) (hs : 0 < s) (hV : 0 < V) (hw : ∀ j, I'.w j = I.w j / s)
    (i : N) (hv : ∀ e, I'.v i e = I.v i e / V) :
    WMMS I' i = WMMS I i / V ∧
      ∀ (α : ℝ) (T : Finset M), I'.cost i T ≤ α * WMMS I' i ↔ I.cost i T ≤ α * WMMS I i := by
  have hcost : ∀ T, I'.cost i T = I.cost i T / V := by
    intro T; unfold Instance.cost; rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun e _ => hv e)
  have hk : 0 ≤ s / V := (div_pos hs hV).le
  have hU : ∀ A : M → N, unfairness I' i A = s / V * unfairness I i A := by
    intro A; unfold unfairness
    have hj : ∀ j, I'.cost i (bundle A j) / I'.w j = s / V * (I.cost i (bundle A j) / I.w j) := by
      intro j; rw [hcost, hw]; have := hpos j; field_simp
    simp_rw [hj]
    apply le_antisymm
    · apply Finset.sup'_le; intro j _
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j => I.cost i (bundle A j) / I.w j)
        (mem_univ j)) hk
    · obtain ⟨j, -, hj'⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := N))
        (fun j => I.cost i (bundle A j) / I.w j)
      rw [hj']
      exact Finset.le_sup' (fun j => s / V * (I.cost i (bundle A j) / I.w j)) (mem_univ j)
  have hinf : (univ : Finset (M → N)).inf' univ_nonempty (fun A => unfairness I' i A)
      = s / V * (univ : Finset (M → N)).inf' univ_nonempty (fun A => unfairness I i A) := by
    simp_rw [hU]
    apply le_antisymm
    · obtain ⟨B, -, hB⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := M → N))
        (fun A => unfairness I i A)
      rw [hB]
      exact Finset.inf'_le (fun A => s / V * unfairness I i A) (mem_univ B)
    · apply Finset.le_inf'; intro A _
      exact mul_le_mul_of_nonneg_left (Finset.inf'_le (fun A => unfairness I i A) (mem_univ A)) hk
  have hW : WMMS I' i = WMMS I i / V := by
    unfold WMMS; rw [hinf, hw]; field_simp
  refine ⟨hW, fun α T => ?_⟩
  rw [hcost, hW, mul_div_assoc', div_le_div_iff_of_pos_right hV]
