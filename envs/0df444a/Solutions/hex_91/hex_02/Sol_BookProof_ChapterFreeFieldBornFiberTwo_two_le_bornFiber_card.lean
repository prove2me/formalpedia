-- Prove2me | solution 1 for BookProof.ChapterFreeFieldBornFiberTwo.two_le_bornFiber_card
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-17T01:06:31.323526+00:00
-- url     : https://prove2.me/submissions/f7066c3d-2d76-4dcb-a565-ff05c4b44e51

-- Generated from ChapterFreeFieldBornFiberTwo.lean — solution of BookProof.ChapterFreeFieldBornFiberTwo.two_le_bornFiber_card
import Mathlib
import Definitions.hex_37.hex_b0.Def_ChapterFreeFieldBornFiberTwo
import Theorems.hex_cc.hex_ab.Thm_BookProof_ChapterFreeFieldBornFiberTwo_one_le_posSupport_card
import Definitions.hex_b6.hex_03.Def_ChapterFreeFieldBorn
import Definitions.hex_0f.hex_4e.Def_ChapterFreeFieldBornSurj
import Definitions.hex_46.hex_cb.Def_ChapterFreeFieldBornCont
import Definitions.hex_e5.hex_ba.Def_ChapterFreeFieldBornQuotient
import Definitions.hex_da.hex_56.Def_ChapterFreeFieldBornFiberCardGeneral
open BookProof.ChapterFreeFieldBornFiberTwo



open MeasureTheory
open BookProof.ChapterFreeFieldBorn BookProof.ChapterFreeFieldBornSurj
open BookProof.ChapterFreeFieldBornCont BookProof.ChapterFreeFieldBornQuotient
open BookProof.ChapterFreeFieldBornFiberCardGeneral


variable {n : ℕ}

variable {n : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution {p : ↥(stdSimplex ℝ (Fin n))} :
    2 ≤ Nat.card ↥(bornMapSphere n ⁻¹' {p}) := by

  convert Nat.pow_le_pow_right ( by decide : 1 ≤ 2 ) ( one_le_posSupport_card p.2 ) using 1;
  convert bornFiber_card_general
  rfl
