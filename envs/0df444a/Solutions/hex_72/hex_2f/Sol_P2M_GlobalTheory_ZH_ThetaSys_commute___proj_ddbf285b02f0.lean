-- Prove2me | solution 1 for P2M_GlobalTheory_ZH_ThetaSys_commute___proj_ddbf285b02f0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:14:57.654026+00:00
-- url     : https://prove2.me/submissions/1a54b9aa-8268-444d-83c7-ef1fa6a1f7f6

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
import Theorems.hex_98.hex_5f.Thm_P2M_GlobalTheory_ZH_ThetaSys_commute___d84cde793f73
import Theorems.hex_2f.hex_3e.Thm_GlobalTheory_ZH_ThetaSys_proj_eq_sum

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
theorem _root_.solution {T : AddSubgroup S.Gam} (c : T →+ ZMod S.N) {h : S.Gam} (hh : h ∈ S.perp T) :
    Commute (S.ρ h) (S.proj T c) := by
  have := Fintype.ofFinite T
  rw [proj_eq_sum]
  exact (Commute.sum_right _ _ _ fun (t : T) _ => (S.commute_ρ (hh t t.2)).smul_right _).smul_right _
end GlobalTheory.ZH.ThetaSys
