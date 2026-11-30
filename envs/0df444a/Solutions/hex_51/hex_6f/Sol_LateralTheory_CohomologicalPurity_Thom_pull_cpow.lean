-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.pull_cpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:50:05.650273+00:00
-- url     : https://prove2.me/submissions/ae97b490-4218-4625-b84b-f2919ba2ff92

import Definitions.hex_c7.hex_d5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTauPf
import Definitions.hex_56.hex_68.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTauUPf
import Theorems.hex_ba.hex_4f.Thm_LateralTheory_CohomologicalPurity_Thom_pull_cast
import Theorems.hex_6b.hex_61.Thm_GlobalTheory_EtC_cpow_succ
import Theorems.hex_0f.hex_f6.Thm_GlobalTheory_EtC_cpow_zero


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
theorem _root_.solution (h6 : DivisorNaturality) (q : ℕ) [NeZero q] {E E' : Spc} (f : E ⟶ E') (hI : Inv q E')
    (x : Ht q E' 2 1) (k : ℕ) : pull _ f _ _ (cpow q x k) = cpow q (pull _ f _ _ x) k := by
  induction k with
  | zero => rw [cpow_zero, cpow_zero, pull_cast, (h6 q).2.1 f hI]
  | succ k ih => rw [cpow_succ, cpow_succ, pull_cast, (h6 q).1, ih]
end LateralTheory.CohomologicalPurity.Thom
