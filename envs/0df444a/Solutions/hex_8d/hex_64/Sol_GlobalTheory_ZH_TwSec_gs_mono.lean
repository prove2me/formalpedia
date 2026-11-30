-- Prove2me | solution 1 for GlobalTheory.ZH.TwSec.gs_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:43:07.545165+00:00
-- url     : https://prove2.me/submissions/908505f7-7d92-4ba2-ae8c-a726915f9f65

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_fc.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PureWeightSectionToTwistedPolarisationPower
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TwSec
variable {S Z : Scheme.{0}} (E : SplitExt S)
variable {E}
variable (E)
variable {E} {G : Over S} [GrpObj G] (D : E.GtDatum G)
namespace GlobalTheory.ZH.TwSec
theorem _root_.solution (χ : E.X) (z : G.left) (j : E.ChartIdx) (V : E.B.left.Opens) (h : V ≤ E.chart j)
    (hz : D.q.left z ∈ V) :
    gs (𝟙 _) z (D.q.left ⁻¹ᵁ V) (WtPart.mono D j V h (Multiplicative.ofAdd χ)) = (mg D χ z j).val := by
  refine (gs_unit (𝟙 _) z (D.q.left ⁻¹ᵁ V) hz (Additive.toMul (E.basis.constr ℤ (fun k => Additive.ofMul
    (res (Scheme.Hom.preimage_mono D.q.left h) (D.u j k))) χ))).trans (congrArg Units.val ?_)
  rw [Module.Basis.constr_apply_fintype, toMul_sum, map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [toMul_zsmul, map_zpow, toMul_ofMul, gm_res (𝟙 _) z _ hz]
  rfl
end GlobalTheory.ZH.TwSec
