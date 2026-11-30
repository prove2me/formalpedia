-- Prove2me | solution 1 for GlobalTheory.T.exists_of_cmTriple_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:49:07.865671+00:00
-- url     : https://prove2.me/submissions/6d237d91-0afd-4142-9337-8852f1903154

import Mathlib
import Definitions.hex_67.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsOfCmTriplePullback
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_1d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsOfCmTriplePullbackStatement
import Theorems.hex_34.hex_61.Thm_GlobalTheory_CM_PAT_exists_of_sabMap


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (S S' : Scheme.{0}) (f : S' ⟶ S) (T : PAT H S) (t' : SAB H S') (m : SABMap t' T.t f), (∃ T' : PAT H S', T'.t = t' ∧ T'.g = T.g) ∧ LBIso (T.t.PP.L.pull m.φ) t'.PP.L := by
  first | exact @GlobalTheory.CM.PAT.exists_of_sabMap | exact GlobalTheory.CM.PAT.exists_of_sabMap | (intros; apply GlobalTheory.CM.PAT.exists_of_sabMap <;> assumption)
end _root_.GlobalTheory.T
