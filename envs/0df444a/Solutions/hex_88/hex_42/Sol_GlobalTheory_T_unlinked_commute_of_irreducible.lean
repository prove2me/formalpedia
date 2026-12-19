-- Prove2me | solution 1 for GlobalTheory.T.unlinked_commute_of_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T08:16:47.087214+00:00
-- url     : https://prove2.me/submissions/3fc8abe2-b68d-4778-984f-db4fac39a239

import Mathlib
import Definitions.hex_44.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedCommuteOfIrreducible
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_6f.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedCommuteOfIrreducibleStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_20.hex_9e.Thm_GlobalTheory_CompanionTheory_BZSegComm_lUnlinkedComm
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.Published.IrreducibleAdmissibleGL → GlobalTheory.BZSeg.LUnlinkedIrr k → GlobalTheory.BZSeg.LUnlinkedComm k := by
  first | exact @GlobalTheory.CompanionTheory.BZSegComm.lUnlinkedComm | exact GlobalTheory.CompanionTheory.BZSegComm.lUnlinkedComm | (intros; apply GlobalTheory.CompanionTheory.BZSegComm.lUnlinkedComm <;> assumption)
end _root_.GlobalTheory.T
