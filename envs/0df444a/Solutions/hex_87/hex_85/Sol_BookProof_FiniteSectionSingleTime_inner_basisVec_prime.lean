-- Prove2me | solution 1 for BookProof.FiniteSectionSingleTime.inner_basisVec_prime
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:02:15.275833+00:00
-- url     : https://prove2.me/submissions/0dd4f00b-e7eb-46c0-9caa-02ff06d1b389

-- Generated from ChapterFiniteSectionSingleTime.lean — theorem BookProof.FiniteSectionSingleTime.inner_basisVec'
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_e2.hex_f9.Def_ChapterQgTruncationResolvent
import Definitions.hex_37.hex_44.Def_ChapterSirkSingleTimeShift
import Definitions.hex_13.hex_c7.Def_ChapterQgTimeIndependentFlowPromoted
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Mathlib
import Definitions.hex_26.hex_ed.Def_ChapterFiniteSectionSingleTime
import Definitions.hex_4a.hex_df.Def_ChapterE4
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_4a.hex_df.Def_ChapterE4
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_07.hex_1b.Def_ChapterQymTimeIndependentFlow
open BookProof.ChapterE4
open BookProof.NavierStokesFlow.IkebeKato
open BookProof.FiniteSectionSingleTime


open scoped InnerProductSpace


open Filter Topology
open BookProof.ChapterStoneResolvent BookProof.ChapterSirkTrotterKato
open BookProof.FarisLavine BookProof.EsaClosure BookProof.StoneBridge
open BookProof.QgTruncationResolvent BookProof.SirkSingleTime BookProof.QgTimeIndependent
open BookProof.HashimotoShiftInvert
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato

noncomputable section

variable {ι : Type*} [DecidableEq ι]
set_option autoImplicit false

theorem solution (k : ι) (y : L2I ι) :
    (inner ℂ y (basisVec k) : ℂ) = (starRingEnd ℂ) ((y : ι → ℂ) k) := by
  rw [← inner_conj_symm, BookProof.FiniteSectionSingleTime.inner_basisVec]
