-- Prove2me | solution 1 for GlobalTheory.T.cmPointObject_exists_of_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T01:49:45.062412+00:00
-- url     : https://prove2.me/submissions/0fffceba-9302-4daf-b727-f5b30b990a1a

import Mathlib
import Definitions.hex_80.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmPointObjectExistsOfLaws
import Definitions.hex_64.hex_0b.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ExistsPrincipalLattice
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_7a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmPointObjectExistsOfLawsStatement
import Theorems.hex_c3.hex_0f.Thm_GlobalTheory_CM_ExObj_cmExists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : CMCurve → CMPoint → ThetaUnifAV → Out.Laws → Out.Laws2 → HomExtDvr → Published.KernelFiniteFlatSt → CMExistsSt := by
  first | exact @GlobalTheory.CM.ExObj.cmExists | exact GlobalTheory.CM.ExObj.cmExists | (intros; apply GlobalTheory.CM.ExObj.cmExists <;> assumption)
end _root_.GlobalTheory.T
