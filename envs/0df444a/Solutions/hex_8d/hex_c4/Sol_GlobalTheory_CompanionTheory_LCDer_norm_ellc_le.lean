-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LCDer.norm_ellc_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:24:07.126496+00:00
-- url     : https://prove2.me/submissions/f0536819-052e-4357-8ff0-124fb15f9e39

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_e0.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixMulApply
import Theorems.hex_d3.hex_1b.Thm_GlobalTheory_CompanionTheory_LCDer_ell_apply
import Theorems.hex_af.hex_f1.Thm_GlobalTheory_CompanionTheory_LCDer_ellc_apply
import Theorems.hex_3c.hex_53.Thm_GlobalTheory_CompanionTheory_LCDer_norm_ell_le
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
theorem _root_.solution (M : complexMatrix3) (i j : Fin 3) : ‖ellc M i j‖ ≤ ‖mul3‖ * ‖minv M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun m => ?_
  have h1 : ‖ellc M i j m‖ = ‖ell M i j m‖ := by
    rw [ellc_apply, ell_apply, RCLike.norm_conj]
  rw [h1]
  exact ((ell M i j).le_opNorm m).trans (by gcongr; exact norm_ell_le M i j)
end GlobalTheory.CompanionTheory.LCDer
