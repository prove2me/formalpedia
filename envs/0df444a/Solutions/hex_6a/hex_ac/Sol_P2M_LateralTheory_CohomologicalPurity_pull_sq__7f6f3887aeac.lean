-- Prove2me | solution 1 for P2M_LateralTheory_CohomologicalPurity_pull_sq__7f6f3887aeac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:07:28.482321+00:00
-- url     : https://prove2.me/submissions/68231166-0554-48dc-b320-fd3d0c0b7e39

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_3d.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_OffContBasicPfR
import Theorems.hex_b7.hex_16.Thm_LateralTheory_CohomologicalPurity_pull_sq
import Theorems.hex_d8.hex_2e.Thm_LateralTheory_CohomologicalPurity_pull_inv_hom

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
    (h : U' ≤ Spec.map ψ ⁻¹ᵁ U) (y : Ht q (sch.obj (Spec (CommRingCat.of (Localization.Away g)))) n i) :
    pull _ (opnMap (Spec.map ψ) U' U h).left (tw q i) n (pull _ (sch.map (opIso g U hU).hom) _ _ y) =
      pull _ (sch.map (opIso g' U' hU').hom) _ _ (pull _ (sch.map (Spec.map (CommRingCat.ofHom (awMap ψ.hom g g' hg))))
        _ _ y) := by
  rw [pull_sq q n i ψ g g' hg U hU U' hU' h, pull_inv_hom]
end LateralTheory.CohomologicalPurity
