-- Prove2me | solution 1 for GlobalTheory.T.weyl_not_mem_closed_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:39:46.400438+00:00
-- url     : https://prove2.me/submissions/e7dd9294-8bef-481b-a61e-a86395a2845c

import Mathlib
import Definitions.hex_69.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylNotMemClosedCell
import Definitions.hex_5d.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBump
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_68.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylNotMemClosedCellStatement
import Theorems.hex_9c.hex_fa.Thm_GlobalTheory_CompanionTheory_BZPhiPG_OntoO_wEl_notMem_Cl_and_dEmb_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.OntoO Topology
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (i t : ℕ), wEl k i t ∉ Cl k i t ∧ dEmb k i t 0 = 1 := by
  first | exact @GlobalTheory.CompanionTheory.BZPhiPG.OntoO.wEl_notMem_Cl_and_dEmb_zero | exact GlobalTheory.CompanionTheory.BZPhiPG.OntoO.wEl_notMem_Cl_and_dEmb_zero | (intros; apply GlobalTheory.CompanionTheory.BZPhiPG.OntoO.wEl_notMem_Cl_and_dEmb_zero <;> assumption)
end _root_.GlobalTheory.T
