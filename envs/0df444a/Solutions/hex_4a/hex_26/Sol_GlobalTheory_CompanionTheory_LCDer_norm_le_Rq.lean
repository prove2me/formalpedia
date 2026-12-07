-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LCDer.norm_le_Rq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:08:23.931286+00:00
-- url     : https://prove2.me/submissions/a3dbdb3b-f6fb-4a6c-85a3-cc97b9c5e1f6

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_a4.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegrandOfBound
import Definitions.hex_05.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondFubini
import Definitions.hex_e0.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixMulApply
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivDetEqTraceAdjugate
import Definitions.hex_c7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasDerivative
import Theorems.hex_9f.hex_88.Thm_GlobalTheory_CompanionTheory_LCDer_Rq_minv
import Theorems.hex_c6.hex_be.Thm_GlobalTheory_CompanionTheory_LCDer_norm_Rq_le
import Theorems.hex_35.hex_23.Thm_GlobalTheory_CompanionTheory_LCDer_one_le_bI
import Theorems.hex_11.hex_19.Thm_GlobalTheory_CompanionTheory_LCDer_nb_det
import Theorems.hex_bb.hex_b3.Thm_GlobalTheory_CompanionTheory_LCDer_nb_inv
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology LineDeriv
open Ad3.K Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LCDer
namespace GlobalTheory.CompanionTheory.LCDer
theorem _root_.solution {M M' : complexMatrix3} (h : M' ∈ nb M) (X : E5) : ‖X‖ ≤ bI M * ‖Rq M' X‖ := by
  have := norm_Rq_le (one_le_bI M) ((nb_inv h).trans (le_max_right _ _)) (Rq M' X)
  rwa [Rq_minv (nb_det h)] at this
end GlobalTheory.CompanionTheory.LCDer
