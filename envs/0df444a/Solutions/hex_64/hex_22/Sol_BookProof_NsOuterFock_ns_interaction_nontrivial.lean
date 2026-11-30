-- Prove2me | solution 1 for BookProof.NsOuterFock.ns_interaction_nontrivial
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-27T05:50:45.289344+00:00
-- url     : https://prove2.me/submissions/f97068bc-5c7f-44f6-8371-add4693551f6

-- Generated from ChapterNsOuterFockFarisLavine.lean — solution of BookProof.NsOuterFock.ns_interaction_nontrivial
import Mathlib
import Definitions.hex_98.hex_73.Def_ChapterNsOuterFockFarisLavine
import Theorems.hex_5f.hex_aa.Thm_BookProof_NsOuterFock_nsVec_coupling
import Theorems.hex_dc.hex_b8.Thm_BookProof_QgOuterFockInteractionFL_nextPart_ne
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_06.hex_6a.Def_ChapterQgOuterFockInteractionFL
import Definitions.hex_2c.hex_3a.Def_ChapterSqSumOuterFamily
open BookProof.NsOuterFock




open Finset MvPolynomial
open BookProof.FarisLavine BookProof.DirectSumEsa
open BookProof.HermiteProductCore BookProof.QgHermiteOscillator
open BookProof.QgOuterFock BookProof.QgOuterFockFL
open BookProof.QgOuterFockInteractionFL
open BookProof.SqSumOuterFamily

noncomputable section

variable (bv : Fin 3 → ℝ) (nu lam mu gg : ℝ)

set_option maxHeartbeats 1000000 in
theorem solution {n : ℕ} (hn : 2 ≤ n) (hlam : lam ≠ 0) :
    ∃ (r : Fin n × NsLoc) (I : Fin (n * 18)),
      parcelOf I ≠ r.1 ∧ nsVec bv nu lam mu gg n r I ≠ 0 := by

  have hn0 : 0 < n := lt_of_lt_of_le (by norm_num) hn
  refine ⟨(⟨0, hn0⟩, locD 0 0), coordOf (nextPart ⟨0, hn0⟩) (locU 0), ?_, ?_⟩
  · rw [parcelOf_coordOf]
    exact nextPart_ne hn ⟨0, hn0⟩ rfl
  · rw [nsVec_coupling bv nu lam mu gg _ 0 0 (nextPart_ne hn ⟨0, hn0⟩ rfl)]
    simpa using hlam
