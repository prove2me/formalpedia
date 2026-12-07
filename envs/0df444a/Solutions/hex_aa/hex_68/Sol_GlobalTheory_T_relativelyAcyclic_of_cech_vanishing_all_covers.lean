-- Prove2me | solution 1 for GlobalTheory.T.relativelyAcyclic_of_cech_vanishing_all_covers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T19:32:28.318334+00:00
-- url     : https://prove2.me/submissions/09b41f3c-6bc9-4636-8b86-b8562a973d32

import Mathlib
import Definitions.hex_66.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativelyAcyclicOfCechVanishingAllCovers
import Definitions.hex_8b.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Tri
import Definitions.hex_7a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativelyAcyclicOfCechVanishingAllCoversStatement
import Theorems.hex_93.hex_5a.Thm_GlobalTheory_AmpleGen_isRelAcyclic_of_not_NV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AmpleGen
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (A : Over (Sp K)) [GrpObj A] (P : LB A.left), (∀ j : ℕ, ¬ NV A P (j + 1)) → GlobalTheory.CxForm.IsRelAcyclic A.hom A.hom P := by
  first | exact @GlobalTheory.AmpleGen.isRelAcyclic_of_not_NV | exact GlobalTheory.AmpleGen.isRelAcyclic_of_not_NV | (intros; apply GlobalTheory.AmpleGen.isRelAcyclic_of_not_NV <;> assumption)
end _root_.GlobalTheory.T
