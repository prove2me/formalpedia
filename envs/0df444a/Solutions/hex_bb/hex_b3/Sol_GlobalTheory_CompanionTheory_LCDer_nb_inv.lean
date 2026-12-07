-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LCDer.nb_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:23:50.52136+00:00
-- url     : https://prove2.me/submissions/7f0c5e9a-30f2-4fcb-a0fc-ea36b663b19a

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_e0.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixMulApply
import Theorems.hex_39.hex_39.Thm_GlobalTheory_CompanionTheory_LCDer_norm_Rm_le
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
open MeasureTheory Matrix Filter Topology
open Ad3.K Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LCDer
namespace GlobalTheory.CompanionTheory.LCDer
theorem _root_.solution {M M' : complexMatrix3} (h : M' ∈ nb M) : ‖Rm (minv M')‖ ≤ ‖mulB‖ * (‖minv M‖ + 1) :=
  (norm_Rm_le _).trans (by gcongr; exact h.2.1.le)
end GlobalTheory.CompanionTheory.LCDer
