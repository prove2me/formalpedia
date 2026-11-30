-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.chase_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:08:33.634149+00:00
-- url     : https://prove2.me/submissions/fe360cde-0f94-4082-a198-5c5c8c8fc841

import Definitions.hex_fa.hex_7d.Def_Development_EtaleCohomology_CohomologicalPurity_EtalePurityContinuityOffClosedOfLocalAndChase
import Definitions.hex_b4.hex_7f.Def_Development_EtaleCohomology_CohomologicalPurity_OffChaseGeoOf
import Theorems.hex_af.hex_fa.Thm_LateralTheory_CohomologicalPurity_contS_exc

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
theorem _root_.solution (hS5 : PairFiveS) (hR5 : PairFiveR) (bd : LeafBd) (q : ℕ) {J : Type} [SmallCategory J] [IsFiltered J]
    (FA FB : Jᵒᵖ ⥤ Arrow Spc) (PA PB : Arrow Spc)
    (cA : ∀ j, PA ⟶ FA.obj (op j)) (cB : ∀ j, PB ⟶ FB.obj (op j))
    (hcA : ∀ j k (f : j ⟶ k), cA k ≫ FA.map f.op = cA j) (hcB : ∀ j k (f : j ⟶ k), cB k ≫ FB.map f.op = cB j)
    (hmA : ∀ j, Mono (FA.obj (op j)).hom) (hmB : ∀ j, Mono (FB.obj (op j)).hom) (hPA : Mono PA.hom) (hPB : Mono PB.hom)
    (e : FA ⟶ FB) (e0 : PA ⟶ PB)
    (he : ∀ j, cA j ≫ e.app (op j) = e0 ≫ cB j) (hE : ∀ j, Exc q (e.app (op j))) (hE0 : Exc q e0) (i : ℤ)
    (hAL : ∀ m, ContL q FA PA cA m i) (hAR : ∀ m, ContR q FA PA cA m i) (hBL : ∀ m, ContL q FB PB cB m i) :
    ∀ n, ContR q FB PB cB n i :=
  hR5 bd q FB PB cB hcB hmB hPB i hBL
    (fun m => contS_exc q FA FB PA PB cA cB e e0 he hE hE0 m i (hS5 bd q FA PA cA hcA hmA hPA i hAL hAR m))
end LateralTheory.CohomologicalPurity
