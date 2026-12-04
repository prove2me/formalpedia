-- Prove2me | solution 1 for GlobalTheory.Cartier.logNorm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:39:36.657497+00:00
-- url     : https://prove2.me/submissions/bb48cb94-5f2d-4560-88ec-e83e2c1d529e

import Mathlib
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_59.hex_c2.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_CmpaCHessComp
import Definitions.hex_9c.hex_96.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_CmpbHessAtAddConst
import Definitions.hex_61.hex_ee.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_DetUpdateColEq
import Definitions.hex_b0.hex_bc.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_OfRealNormSqSumMul
import Definitions.hex_37.hex_67.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxA
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Theorems.hex_22.hex_ef.Thm_GlobalTheory_Cartier_IsRatSec_unitAt
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_91.hex_e2.Thm_GlobalTheory_CxPts_ev_ne_zero
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.L2DbarEstimates (V cHess leviV)
open GlobalTheory.Points GlobalTheory.ChartGlue GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open scoped ContDiff ENNReal
open GlobalTheory
variable {k : Type} [CommRing k] {X Y : Scheme.{0}} {p : X ⟶ Sp k} {σ : k →+* ℂ}
open GlobalTheory.Cartier
variable {Z : Scheme.{0}} [IsIntegral Z]
variable {q : Z ⟶ Sp k} {y : CxPts q σ} {f g : Z.functionField}
variable {L : LB Z} {r : L.ι → Z.functionFieldˣ}
namespace GlobalTheory.Cartier
theorem _root_.solution (φ : Weight q σ L) (hr : IsRatSec L r)
    (hy : y ∈ offSupp q σ (divOfRatSec φ.isLB hr)) {i : L.ι} (hi : y ∈ ptsIn q σ (L.U i)) :
    logNorm φ r y = Real.log ‖ratVal (r i : Z.functionField) y‖ - φ.φ i y / 2 := by
  have hj := mem_pick φ.isLB y
  have hij := mem_ptsIn_inf.2 ⟨hi, hj⟩
  have hu := hr.unitAt φ.isLB hy hj
  rw [logNorm, hr i _ (gen_mem (mem_ptsIn.1 hij)),
    ratVal_mul (regAt_fnOf (mem_ptsIn.1 hij) _ _) hu.regAt, ratVal_fnOf hij, φ.trans i _ y hi hj,
    norm_mul, Real.log_mul (norm_ne_zero_iff.2 (ev_ne_zero hij (Units.isUnit _)))
      (norm_ne_zero_iff.2 (ratVal_ne_zero hu)), Real.log_pow, CxPts.gv]
  push_cast
  ring
end GlobalTheory.Cartier
