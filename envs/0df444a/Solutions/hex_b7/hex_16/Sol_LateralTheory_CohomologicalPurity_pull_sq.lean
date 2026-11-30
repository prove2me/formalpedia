-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.pull_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:01:13.879847+00:00
-- url     : https://prove2.me/submissions/99b55071-69de-4de6-a2bf-87503930c8c3

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_3d.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_OffContBasicPfR
import Theorems.hex_19.hex_bb.Thm_LateralTheory_CohomologicalPurity_opIso_sq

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
theorem _root_.solution (q : ℕ) (n i : ℤ) {R S : CommRingCat.{0}} (ψ : R ⟶ S) (g : R) (g' : S) (hg : ψ.hom g = g')
    (U : (Spec R).Opens) (hU : U = PrimeSpectrum.basicOpen g)
    (U' : (Spec S).Opens) (hU' : U' = PrimeSpectrum.basicOpen g')
    (h : U' ≤ Spec.map ψ ⁻¹ᵁ U) (y : Ht q (sch.obj U.toScheme) n i) :
    pull _ (opnMap (Spec.map ψ) U' U h).left (tw q i) n y =
      pull _ (sch.map (opIso g' U' hU').hom) _ _ (pull _ (sch.map (Spec.map (CommRingCat.ofHom (awMap ψ.hom g g' hg))))
        _ _ (pull _ (sch.map (opIso g U hU).inv) _ _ y)) := by
  change pull _ (sch.map ((Spec.map ψ).resLE U U' h)) _ _ y = _
  rw [opIso_sq ψ g g' hg U hU U' hU' h, Functor.map_comp, Functor.map_comp, pull_comp, pull_comp]
end LateralTheory.CohomologicalPurity
