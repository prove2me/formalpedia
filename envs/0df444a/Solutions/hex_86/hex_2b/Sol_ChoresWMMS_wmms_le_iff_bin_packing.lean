-- Prove2me | solution 1 for ChoresWMMS.wmms_le_iff_bin_packing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:03:13.257684+00:00
-- url     : https://prove2.me/submissions/ad354bab-ee75-475f-bf1c-2c8113060d8d

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open Finset ChoresWMMS

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
    (I : Instance N M) (hw : ∀ k, 0 < I.w k) (i : N) (t : ℝ) :
    WMMS I i ≤ I.w i * t ↔ ∃ B : M → N, ∀ k, I.cost i (bundle B k) ≤ t * I.w k := by
  unfold WMMS
  rw [mul_le_mul_iff_of_pos_left (hw i)]
  constructor
  · intro h
    obtain ⟨A, -, hA⟩ := Finset.exists_mem_eq_inf' (s := (univ : Finset (M → N)))
      univ_nonempty (fun B => unfairness I i B)
    refine ⟨A, fun k => ?_⟩
    rw [hA] at h
    have hk : I.cost i (bundle A k) / I.w k ≤ unfairness I i A :=
      Finset.le_sup' (fun k => I.cost i (bundle A k) / I.w k) (mem_univ k)
    rw [div_le_iff₀ (hw k)] at hk
    exact le_trans hk (mul_le_mul_of_nonneg_right h (le_of_lt (hw k)))
  · rintro ⟨B, hB⟩
    refine le_trans (Finset.inf'_le _ (mem_univ B)) ?_
    unfold unfairness
    apply Finset.sup'_le
    intro k _
    rw [div_le_iff₀ (hw k)]
    exact hB k
