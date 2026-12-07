-- Prove2me | solution 1 for GlobalTheory.T.infinite_vector_measure_isAddHaar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T21:49:23.078604+00:00
-- url     : https://prove2.me/submissions/69970e89-c0cd-44ff-bf32-8fab4351f1b5

import Mathlib
import Definitions.hex_ca.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InfiniteVectorMeasureIsAddHaar
import Definitions.hex_91.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LastRowMulRowGLInv
import Definitions.hex_57.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InfiniteVectorMeasureIsAddHaarStatement
import Theorems.hex_c7.hex_3f.Thm_GlobalTheory_CompanionTheory_CutOff_nuInf_isAddHaarMeasure
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter GlobalTheory.CuspGeneric GlobalTheory.CuspRep PositivityTheory.jumpWindows PositivityTheory.AdelicQuotientData GroundTheory.Automorphic.FourierWhittaker GlobalTheory.CompanionTheory.CutOff
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (k : ℕ), (nuInf E k).IsAddHaarMeasure := by
  first | exact @GlobalTheory.CompanionTheory.CutOff.nuInf_isAddHaarMeasure | exact GlobalTheory.CompanionTheory.CutOff.nuInf_isAddHaarMeasure | (intros; apply GlobalTheory.CompanionTheory.CutOff.nuInf_isAddHaarMeasure <;> assumption)
end _root_.GlobalTheory.T
