-- Prove2me | solution 1 for ChoresWMMS.exists_twelve_wmms
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:43:52.422252+00:00
-- url     : https://prove2.me/submissions/0de7f314-788f-4b6e-baa1-989cd6ef1126

import Theorems.hex_4c.hex_5c.Thm_ChoresWMMS_theorem_1
import Theorems.hex_31.hex_dd.Thm_ChoresWMMS_theorem_3

open ChoresWMMS

theorem solution (N M : Type) [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) :
    ∃ A : M → N, IsApproxWMMS I 12 A := by
  obtain ⟨A, hA⟩ := theorem_1 3 (by norm_num) (fun n m _ J hJ => by
    obtain ⟨⟨own, hown⟩, h⟩ := theorem_3 J hJ
    obtain ⟨A, -, hA⟩ := h own hown
    exact ⟨A, hA⟩) N M I hI
  refine ⟨A, ?_⟩
  have h12 : (4 : ℝ) * 3 = 12 := by norm_num
  rw [h12] at hA
  exact hA
