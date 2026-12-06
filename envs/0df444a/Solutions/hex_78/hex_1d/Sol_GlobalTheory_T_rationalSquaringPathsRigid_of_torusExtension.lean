-- Prove2me | solution 1 for GlobalTheory.T.rationalSquaringPathsRigid_of_torusExtension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:10:50.713482+00:00
-- url     : https://prove2.me/submissions/34ad8f36-d8dc-4b89-81f5-95f80490b2a8

import Mathlib
import Definitions.hex_ce.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSquaringPathsRigidOfTorusExtension
import Mathlib
import Definitions.hex_06.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatPath
import Definitions.hex_a9.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSquaringPathsRigidOfTorusExtensionStatement
import Theorems.hex_dd.hex_62.Thm_GlobalTheory_Nef_ratRigid_of_torusExtension


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.NeronCurve GlobalTheory.Nef
open GlobalTheory.Twist (resM)
open scoped CategoryTheory.Obj RatFunc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] [CharZero Ω] (G : Over (Sp Ω)) [GrpObj G], Nonempty (TorusExtension G) → RatRigid G (𝟙 (Sp Ω)) := by
  first | exact @GlobalTheory.Nef.ratRigid_of_torusExtension | exact GlobalTheory.Nef.ratRigid_of_torusExtension | (intros; apply GlobalTheory.Nef.ratRigid_of_torusExtension <;> assumption)
end _root_.GlobalTheory.T
