-- Prove2me | solution 1 for LateralTheory.E.CechSigmaProof.cov_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T15:54:46.423717+00:00
-- url     : https://prove2.me/submissions/35406e3d-644f-47e6-81aa-86ea48f7089c

import Definitions.hex_4b.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_ZariskiLocalCech
import Definitions.hex_7a.hex_5d.Def_Development_EtaleCohomology_EtaleSheaves_EqvOfCompRight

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
open LateralTheory LateralTheory.E LateralTheory.E.CechSigmaProof
namespace LateralTheory.E.CechSigmaProof
theorem _root_.solution {X : Scheme.{0}} (O : X.Opens) {ι : Type} (V : ι → X.Opens) (hV : ∀ j, V j ≤ O)
    (hc : O ≤ ⨆ j, V j) : Surjective (cov O V hV) := by
  apply Surjective.sigmaDesc_of_union_range_eq_univ
  refine Set.eq_univ_iff_forall.2 fun x => ?_
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 (hc x.2)
  refine Set.mem_iUnion.2 ⟨j, ⟨⟨x.1, hj⟩, ?_⟩⟩
  apply Subtype.ext
  exact congr($(X.homOfLE_ι (hV j)) ⟨x.1, hj⟩)
end LateralTheory.E.CechSigmaProof
