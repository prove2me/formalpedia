-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.phiPG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:57:29.805389+00:00
-- url     : https://prove2.me/submissions/09d80420-dd91-4021-88f8-95d587489409

import Mathlib
import Definitions.hex_a7.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_LeibnizOrd
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetClosedOpenSequenceStatement
import Definitions.hex_a6.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCellStructureDataStatement
import Definitions.hex_96.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationMapsLinearStatement
import Definitions.hex_8a.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedEvaluationEquivariantStatement
import Definitions.hex_97.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenEvaluationEquivariantStatement
import Definitions.hex_c6.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedEvaluationInducedStatement
import Definitions.hex_08.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenEvaluationInducedStatement
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedEvaluationSurjectiveStatement
import Definitions.hex_c6.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenEvaluationSurjectiveStatement
import Definitions.hex_28.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedEvaluationVanishingOnOpenStatement
import Definitions.hex_ea.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageVanishesClosedCellStatement
import Definitions.hex_20.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageVanishesOpenCellStatement
import Definitions.hex_77.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPgCommutationHolds
import Theorems.hex_0f.hex_1e.Thm_GlobalTheory_CompanionTheory_BZPhiPG_mExt_mcast
import Theorems.hex_73.hex_a7.Thm_GlobalTheory_CompanionTheory_BZPhiPG_phiN_mcast
import Theorems.hex_d0.hex_ff.Thm_GlobalTheory_CompanionTheory_BZPhiPG_mcast_mcast
import Theorems.hex_27.hex_3a.Thm_GlobalTheory_CompanionTheory_BZPhiPG_xr_eq
import Theorems.hex_17.hex_93.Thm_GlobalTheory_CompanionTheory_BZPhiPG_rc_eq
import Theorems.hex_e2.hex_ed.Thm_GlobalTheory_CompanionTheory_BZPhiPG_ro_eq
import Theorems.hex_19.hex_86.Thm_GlobalTheory_CompanionTheory_BZPhiPG_phiPG_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {i t : ℕ}
namespace GlobalTheory.CompanionTheory.BZPhiPG
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], PhiPG k := by
  intro k _ _ _ _ ψ hψ _ i t τ σ hτ hσ
  have h0 : (i + 1) + t = i + t + 1 := by omega
  have H := mExt_mcast h0 (phiPG_core ψ hψ i t τ σ hτ hσ)
  rw [mcast_mcast _ _ (by omega : i + (t + 1) = i + t + 1), ← ro_eq, ← xr_eq, ← rc_eq] at H
  rw [phiN_mcast ψ h0 (by omega)]
  exact H
end GlobalTheory.CompanionTheory.BZPhiPG
