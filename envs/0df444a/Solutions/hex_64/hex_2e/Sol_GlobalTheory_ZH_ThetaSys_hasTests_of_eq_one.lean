-- Prove2me | solution 1 for GlobalTheory.ZH.ThetaSys.hasTests_of_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:02:33.985125+00:00
-- url     : https://prove2.me/submissions/68c9de48-9ebb-4109-9e67-2dedb2cf0080

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime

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
namespace GlobalTheory.ZH.ThetaSys
theorem _root_.solution (hth : ∀ x, S.th x = 1) (hev : ∀ x i, S.ev x i = 1) : S.HasTests := fun _ _ y _ =>
  ⟨Test.ofNormOne S y (fun x => by rw [show (⟨_, S.th_mem x⟩ : S.R) = 1 from Subtype.ext (hth x), map_one, norm_one])
    fun x i => by rw [show (⟨_, S.ev_mem x i⟩ : S.R) = 1 from Subtype.ext (hev x i), map_one, norm_one]⟩
end GlobalTheory.ZH.ThetaSys
