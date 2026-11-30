-- Prove2me | solution 1 for GlobalTheory.ZH.ThetaSys.TT_genericPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:36:44.400232+00:00
-- url     : https://prove2.me/submissions/7c960c68-6d30-4425-8b61-236951caa3a2

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
import Theorems.hex_87.hex_7b.Thm_GlobalTheory_ZH_RatModel_div_genericPoint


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
open Classical
open GlobalTheory.ZH.ThetaSys
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω)
variable {S}
variable (S)
variable {S}
variable (S)
variable (M : RatModel o Ω)
namespace GlobalTheory.ZH.ThetaSys
theorem _root_.solution : S.TT M (genericPoint M.Z) = ⊥ := by
  have h : S.supI M (genericPoint M.Z) = {x | S.th x ≠ 0} :=
    Set.ext fun _ => ⟨fun h => h.1, fun h => RatModel.div_genericPoint h⟩
  rw [TT, HH, h, S.supp, perp_top]
end GlobalTheory.ZH.ThetaSys
