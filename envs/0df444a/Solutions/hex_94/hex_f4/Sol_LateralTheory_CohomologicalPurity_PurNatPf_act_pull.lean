-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.PurNatPf.act_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:53:56.864685+00:00
-- url     : https://prove2.me/submissions/1199cdfb-ad6d-48b7-9d09-965be3958f88

import Definitions.hex_b9.hex_e0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurPf
import Definitions.hex_62.hex_85.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurNatPf
import Theorems.hex_45.hex_ef.Thm_LateralTheory_CohomologicalPurity_PurNatPf_fold_map
import Theorems.hex_f2.hex_ef.Thm_LateralTheory_CohomologicalPurity_PurNatPf_proj_pull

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
open LateralTheory LateralTheory.CohomologicalPurity
open LateralTheory.CohomologicalPurity.PurNatPf
open PurPf
namespace LateralTheory.CohomologicalPurity.PurNatPf
theorem _root_.solution (hN : DivisorNaturality) (q : ℕ) [NeZero q] {P' P : Arrow Spc} (ψ : P' ⟶ P) {n m i j : ℤ} (a : Ht q P.right n i)
    (b : Hs q P m j) : Hs.pull q ψ _ _ (Hs.act q a b) = Hs.act q (pull _ ψ.right _ _ a) (Hs.pull q ψ _ _ b) := by
  unfold Hs.act
  rw [proj_pull, (hN q).1]
  congr 2
  rw [← pull_comp, ← pull_comp, fold_map]
end LateralTheory.CohomologicalPurity.PurNatPf
