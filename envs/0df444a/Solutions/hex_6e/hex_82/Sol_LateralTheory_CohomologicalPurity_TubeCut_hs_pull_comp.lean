-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.hs_pull_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:35:43.874216+00:00
-- url     : https://prove2.me/submissions/ba2f3b60-0743-4948-8ab7-d9d33670d754

import Definitions.hex_31.hex_b3.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCutHoc
import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
attribute [instance] Sys.ord
variable {d : ℕ}
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution (q : ℕ) {P'' P' P : Arrow Spc} (φ : P'' ⟶ P') (ψ : P' ⟶ P) (n i : ℤ) (x : Hs q P n i) :
    Hs.pull q (φ ≫ ψ) n i x = Hs.pull q φ n i (Hs.pull q ψ n i x) := by
  have e : dbl.map (φ ≫ ψ) = dbl.map φ ≫ dbl.map ψ := by
    exact (pushout.map_comp φ.left ψ.left _ _ _ _ (Arrow.w φ).symm (Arrow.w φ).symm (Arrow.w ψ).symm (Arrow.w ψ).symm).symm
  apply Subtype.ext
  change pull _ (dbl.map (φ ≫ ψ)) _ _ x.1 = pull _ (dbl.map φ) _ _ (pull _ (dbl.map ψ) _ _ x.1)
  rw [e, pull_comp]
end LateralTheory.CohomologicalPurity.TubeCut
