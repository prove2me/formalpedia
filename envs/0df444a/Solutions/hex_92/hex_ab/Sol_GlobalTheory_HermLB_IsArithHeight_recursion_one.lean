-- Prove2me | solution 1 for GlobalTheory.HermLB.IsArithHeight.recursion_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:45:22.084369+00:00
-- url     : https://prove2.me/submissions/58dfae6f-c490-4f99-beab-1658468c1b87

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
import Theorems.hex_cf.hex_f6.Thm_GlobalTheory_Weight_chernInt_congr
import Theorems.hex_33.hex_6a.Thm_GlobalTheory_Cartier_isOpen_offSupp
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_Cartier_divOfRatSec_pow_one
import Theorems.hex_7d.hex_6f.Thm_GlobalTheory_Cartier_logNorm_pow_one
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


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
open GlobalTheory.HermLB
variable (L : HermLB p)
variable {L} {h h' : X → ℝ}
namespace GlobalTheory.HermLB
namespace IsArithHeight
theorem _root_.solution (H : L.IsArithHeight h) {Z : Scheme.{0}} (i : Z ⟶ X)
    [IsClosedImmersion i] [IsIntegral Z] [IsLocallyNoetherian Z] (hc : CharZero Γ(Z, ⊤)) {e : ℕ}
    (he : 1 ≤ e) (hd : topologicalKrullDim Z = (e + 1 : ℕ))
    {r : (L.restr i).B.ι → Z.functionFieldˣ} (hr : IsRatSec (L.restr i).B r) :
    (L.restr i).ArchIntegrable (L.restr i) e hr ∧
    h (i (genericPoint Z)) = ∑ᶠ z, (((L.restr i).div hr).mult z : ℝ) * h (i z) -
      (L.restr i).archInt (L.restr i) e hr := by
  obtain ⟨h₁, h₂⟩ := H.recursion Z i hc e he hd 1 _ hr.pow_one
  have e₁ : ((L.restr i).pow 1).div hr.pow_one = (L.restr i).div hr := divOfRatSec_pow_one _ hr _
  have e₂ (σ) : EqOn (logNorm (((L.restr i).pow 1).φ σ) fun j => r (j PUnit.unit))
      (logNorm ((L.restr i).φ σ) r) (offSupp _ σ ((L.restr i).div hr)) :=
    fun y hy => logNorm_pow_one _ hr hy
  unfold ArchIntegrable at h₁
  rw [e₁] at h₁
  unfold archInt at h₂
  rw [e₁, Nat.cast_one, one_mul] at h₂
  exact ⟨fun σ => (h₁ σ).congr (isOpen_offSupp _).measurableSet (e₂ σ), h₂.trans (congrArg _
    (finsum_congr fun σ => Weight.chernInt_congr (isOpen_offSupp _).measurableSet (e₂ σ)))⟩
end IsArithHeight
end GlobalTheory.HermLB
