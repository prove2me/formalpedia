-- Prove2me | solution 1 for GlobalTheory.ShFam.Hor.LogCh.frameSec_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:07:14.115948+00:00
-- url     : https://prove2.me/submissions/90609c0f-0443-4ad5-8bd1-b3c94fbc1f2c

import Mathlib
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanPeriodLatticeComplexSemiAbelianEqTopStatement
import Definitions.hex_f6.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSncCoordinatesComplexPointSmoothVarietyStatement
import Definitions.hex_f3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRealIndependentBasisLatticeFamilyStatement
import Definitions.hex_4f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicFibreExponentialsNearCentreStatement
import Definitions.hex_5c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentialKernelsIsHolomorphicLatticeFamilyStatement
import Definitions.hex_75.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartRescaleFrameChangeStatement
import Definitions.hex_c9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramedChartExponentialToroidalModel
import Theorems.hex_36.hex_55.Thm_GlobalTheory_ShFam_Hor_LogCh_colMat_mulVec_single
import Theorems.hex_18.hex_d3.Thm_GlobalTheory_ShFam_Hor_LogCh_inv_mulVec_mulVec
import Theorems.hex_06.hex_4c.Thm_GlobalTheory_CongruenceIndex_inv_mulVec_mulVec
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
open scoped Matrix CategoryTheory.Obj Topology
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
open Metric
variable {n g r : ℕ}
namespace GlobalTheory.ShFam.Hor.LogCh
theorem _root_.solution {ρ : ℝ} (κ : Fin g → Fin r) {ζ : (Fin n → ℂ) → Fin r → Fin g → ℂ}
    {z : Fin n → ℂ} (h : IsUnit (colMat κ (ζ (ρ • z))).det) (j : Fin g) :
    frameSec ρ κ ζ z (κ j) = Pi.single j 1 := by
  rw [frameSec, ← colMat_mulVec_single κ (ζ (ρ • z)) j, inv_mulVec_mulVec h]
end GlobalTheory.ShFam.Hor.LogCh
