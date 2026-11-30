-- Prove2me | solution 1 for GlobalTheory.T.jacquet_hecke_condition_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:41:52.038555+00:00
-- url     : https://prove2.me/submissions/27483649-5cbc-4b1e-8e58-637b35245fd6

import Mathlib
import Definitions.hex_1b.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetHeckeConditionHolds
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_9e.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetHeckeConditionHoldsStatement
import Theorems.hex_4b.hex_10.Thm_GlobalTheory_CompanionTheory_HeckeExist_exists_heckeOp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], PositivityTheory.Lbc.CH k := by
  first | exact @GlobalTheory.CompanionTheory.HeckeExist.exists_heckeOp | exact GlobalTheory.CompanionTheory.HeckeExist.exists_heckeOp | (intros; apply GlobalTheory.CompanionTheory.HeckeExist.exists_heckeOp <;> assumption)
end _root_.GlobalTheory.T
