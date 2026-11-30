-- Prove2me | solution 1 for GlobalTheory.T.twist_ok_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:06:16.946867+00:00
-- url     : https://prove2.me/submissions/abf6a44f-cad8-460b-acb4-335ef7f98b61

import Mathlib
import Definitions.hex_65.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistOkAll
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_06.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistOkAllStatement
import Theorems.hex_68.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_TwistOk_twOK_obj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (B : Type) [CommRing B] (b : Base l B) (S : Scheme.{0}) (s : S ⟶ Sp B) (o : Obj D l b s) (g : HostAut H) (a : TwIso D g), TwOK o g a := by
  first | exact @GlobalTheory.CompanionTheory.Ar.TwistOk.twOK_obj | exact GlobalTheory.CompanionTheory.Ar.TwistOk.twOK_obj | (intros; apply GlobalTheory.CompanionTheory.Ar.TwistOk.twOK_obj <;> assumption)
end _root_.GlobalTheory.T
