-- Prove2me | solution 1 for ChoresWMMS.scaled_packing_wmms_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:07:14.858754+00:00
-- url     : https://prove2.me/submissions/86f42972-8bae-4934-8faf-f78b31aa1e33

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open Finset ChoresWMMS

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
    (I : Instance N M) (hI : I.Valid) (i : N) (a : ℝ) (ha : 0 < a) (A : M → N)
    (hA : ∀ j, a * I.cost i (bundle A j) ≤ I.w j) :
    WMMS I i ≤ I.w i / a := by
  have hw := hI.1
  have hunf : unfairness I i A ≤ 1 / a := by
    unfold unfairness
    apply Finset.sup'_le
    intro j _
    rw [div_le_div_iff₀ (hw j) ha]
    linarith [hA j]
  have hinf : (univ : Finset (M → N)).inf' univ_nonempty (fun A => unfairness I i A) ≤ 1 / a :=
    le_trans (Finset.inf'_le _ (mem_univ A)) hunf
  unfold WMMS
  calc I.w i * (univ : Finset (M → N)).inf' univ_nonempty (fun A => unfairness I i A)
      ≤ I.w i * (1 / a) := mul_le_mul_of_nonneg_left hinf (hw i).le
    _ = I.w i / a := by ring
