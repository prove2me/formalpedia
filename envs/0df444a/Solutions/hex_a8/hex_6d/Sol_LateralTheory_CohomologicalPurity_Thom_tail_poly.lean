-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.tail_poly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:58:35.433294+00:00
-- url     : https://prove2.me/submissions/a45980f4-dea4-43c8-a036-867ddad2c191

import Definitions.hex_c7.hex_d5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTauPf
import Definitions.hex_56.hex_68.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTauUPf
import Theorems.hex_ba.hex_4f.Thm_LateralTheory_CohomologicalPurity_Thom_pull_cast
import Theorems.hex_51.hex_6f.Thm_LateralTheory_CohomologicalPurity_Thom_pull_cpow
import Theorems.hex_01.hex_2a.Thm_LateralTheory_CohomologicalPurity_Thom_pull_hyp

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
namespace LateralTheory.CohomologicalPurity.Thom
theorem _root_.solution (hG : LeafGeo) (h6 : DivisorNaturality) (q : ℕ) [NeZero q] (d : ℕ) (R : Type) [CommRing R]
    (hq : IsUnit (q : R)) (n i : ℤ) (a : ∀ j : Fin d, Ht q (sp R) (n - 2 * (j : ℕ)) (i - (j : ℕ))) :
    pull _ (prod.map (Pj.tail d) (𝟙 _) : PR (d + 1) 1 R ⟶ PR d 0 R) (tw q i) n (poly q d 0 R d n i a) =
      poly q (d + 1) 1 R d n i a := by
  have hI := hG.2.1 q d 0 R hq
  unfold poly
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pull_cast, (h6 q).1, ← pull_comp, prod.map_snd, Category.comp_id, pull_cpow h6 q _ hI, pull_hyp h6 q d R hI]
end LateralTheory.CohomologicalPurity.Thom
