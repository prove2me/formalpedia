-- Prove2me | solution 1 for GlobalTheory.ZH.ThetaSys.proj_mul_proj_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:34:00.792438+00:00
-- url     : https://prove2.me/submissions/d40cb5a4-52c5-4cff-a94f-efde87bd0500

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
import Theorems.hex_11.hex_0c.Thm_P2M_GlobalTheory_ZH_ThetaSys___mul_proj_eeaf56e4537a
import Theorems.hex_17.hex_14.Thm_GlobalTheory_ZH_ThetaSys_proj_mul_of_weight
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp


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
namespace GlobalTheory.ZH.ThetaSys
theorem _root_.solution [IsDomain o] {T T' : AddSubgroup S.Gam} (h : T' ≤ T) (hT : T ≤ S.perp T)
    (c' : T' →+ ZMod S.N) (c : T →+ ZMod S.N) :
    S.proj T' c' * S.proj T c = if c' = c.comp (AddSubgroup.inclusion h) then S.proj T c else 0 :=
  proj_mul_of_weight c' _ fun t => ρ_mul_proj hT c (AddSubgroup.inclusion h t)
end GlobalTheory.ZH.ThetaSys
