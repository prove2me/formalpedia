-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.OntoO.wEl_notMem_Cl_and_dEmb_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:29:10.266225+00:00
-- url     : https://prove2.me/submissions/db9ef683-4629-43ba-be10-705da79edb4d

import Mathlib
import Definitions.hex_5d.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBump
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_69.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylNotMemClosedCell
import Theorems.hex_bf.hex_35.Thm_GlobalTheory_CompanionTheory_BZPhiPG_OntoO_dEmb_zero
import Theorems.hex_c4.hex_a6.Thm_GlobalTheory_CompanionTheory_BZPhiPG_OntoO_wEl_notMem_Cl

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.OntoO
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZPhiPG.OntoO
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (i t : ℕ), wEl k i t ∉ Cl k i t ∧ dEmb k i t 0 = 1 := by
  intro k _ _ _ _ i t
  exact ⟨GlobalTheory.CompanionTheory.BZPhiPG.OntoO.wEl_notMem_Cl k i t, GlobalTheory.CompanionTheory.BZPhiPG.OntoO.dEmb_zero k i t⟩
end GlobalTheory.CompanionTheory.BZPhiPG.OntoO
