-- Prove2me | solution 1 for BookProof.ChapterFreeFieldBornFiberBounds.bornFiber_card_bounds
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-16T23:58:00.845054+00:00
-- url     : https://prove2.me/submissions/631deeea-7863-458d-a350-38b53c8bfdd6

-- Generated from ChapterFreeFieldBornFiberBounds.lean — solution of BookProof.ChapterFreeFieldBornFiberBounds.bornFiber_card_bounds
import Mathlib
import Definitions.hex_ac.hex_51.Def_ChapterFreeFieldBornFiberBounds
import Theorems.hex_6a.hex_c7.Thm_BookProof_ChapterFreeFieldBornFiberBounds_bornFiber_card_le_two_pow_n
import Theorems.hex_91.hex_02.Thm_BookProof_ChapterFreeFieldBornFiberTwo_two_le_bornFiber_card
import Definitions.hex_b6.hex_03.Def_ChapterFreeFieldBorn
import Definitions.hex_0f.hex_4e.Def_ChapterFreeFieldBornSurj
import Definitions.hex_46.hex_cb.Def_ChapterFreeFieldBornCont
import Definitions.hex_e5.hex_ba.Def_ChapterFreeFieldBornQuotient
import Definitions.hex_da.hex_56.Def_ChapterFreeFieldBornFiberCardGeneral
import Definitions.hex_37.hex_b0.Def_ChapterFreeFieldBornFiberTwo
open BookProof.ChapterFreeFieldBornFiberBounds



open MeasureTheory
open BookProof.ChapterFreeFieldBorn BookProof.ChapterFreeFieldBornSurj
open BookProof.ChapterFreeFieldBornCont BookProof.ChapterFreeFieldBornQuotient
open BookProof.ChapterFreeFieldBornFiberCardGeneral
open BookProof.ChapterFreeFieldBornFiberTwo


variable {n : ℕ}

variable {n : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution {p : ↥(stdSimplex ℝ (Fin n))} :
    2 ≤ Nat.card ↥(bornMapSphere n ⁻¹' {p}) ∧
      Nat.card ↥(bornMapSphere n ⁻¹' {p}) ≤ 2 ^ n := ⟨two_le_bornFiber_card, bornFiber_card_le_two_pow_n⟩
