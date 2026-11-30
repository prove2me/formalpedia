-- Prove2me | solution 1 for LateralTheory.E.D2.WhitneyPf.pull_yExpr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:58:50.563643+00:00
-- url     : https://prove2.me/submissions/bf51740d-5cd0-415e-a7a7-b78c12468527

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_8c.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafWhitneyPf
import Theorems.hex_c3.hex_82.Thm_LateralTheory_E_D2_WhitneyPf_pull_ccup
import Theorems.hex_38.hex_b8.Thm_LateralTheory_E_D2_WhitneyPf_pull_cpow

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
open LateralTheory LateralTheory.E LateralTheory.E.D2 LateralTheory.E.D2.WhitneyPf
variable {q : ℕ}
variable [NeZero q]
namespace LateralTheory.E.D2.WhitneyPf
theorem _root_.solution (hA : DivisorNaturality) {E E' E'' : Spc} (f : E'' ⟶ E') (hE' : Inv q E') (g : E' ⟶ E)
    (L : E' ⟶ ofCat (glCat 1)) (c : ∀ j : ℕ, Ht q E (2 * j) j) (a : ℕ) :
    pull _ f _ _ (yExpr g L c a) = yExpr (f ≫ g) (f ≫ L) c a := by
  unfold yExpr
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pull_ccup hA, pull_cpow hA f hE', (hA q).2.2.1 f L hE', pull_comp]
end LateralTheory.E.D2.WhitneyPf
