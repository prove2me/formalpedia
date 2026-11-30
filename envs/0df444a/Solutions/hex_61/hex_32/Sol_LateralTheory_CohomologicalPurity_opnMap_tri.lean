-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.opnMap_tri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:39:50.775055+00:00
-- url     : https://prove2.me/submissions/5f81d40a-1391-4b19-a2a3-f3c509a2e374

import Definitions.hex_c6.hex_4a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsContPf
import Definitions.hex_b5.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsContPfFive
import Theorems.hex_8b.hex_81.Thm_LateralTheory_CohomologicalPurity_opnMap_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution {X'' X' X : Scheme.{0}} {g : X'' ⟶ X} (a : X'' ⟶ X') (b : X' ⟶ X) (e : g = a ≫ b)
    (U'' : X''.Opens) (U' : X'.Opens) (U : X.Opens) (h : U'' ≤ g ⁻¹ᵁ U) (h1 : U'' ≤ a ⁻¹ᵁ U') (h2 : U' ≤ b ⁻¹ᵁ U) :
    opnMap g U'' U h = opnMap a U'' U' h1 ≫ opnMap b U' U h2 := by
  subst e; exact opnMap_comp _ _ _ _ _ h1 h2 h
end LateralTheory.CohomologicalPurity
