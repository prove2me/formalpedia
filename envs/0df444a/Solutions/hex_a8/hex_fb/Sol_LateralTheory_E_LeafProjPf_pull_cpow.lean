-- Prove2me | solution 1 for LateralTheory.E.LeafProjPf.pull_cpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:32:12.22713+00:00
-- url     : https://prove2.me/submissions/7b7598a9-b567-421d-9820-35b94b91e0f3

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_b3.hex_eb.Def_Development_EtaleCohomology_EtaleSheaves_LeafProjPf
import Theorems.hex_df.hex_9c.Thm_LateralTheory_E_LeafProjPf_pull_cast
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafProjPf
namespace LateralTheory.E.LeafProjPf
theorem _root_.solution (hN : DivisorNaturality) (q : ℕ) [NeZero q] {E E' : Spc} (f : E ⟶ E') (hE : Inv q E') (x : Ht q E' 2 1) (k : ℕ) :
    pull _ f _ _ (cpow q x k) = cpow q (pull _ f _ _ x) k := by
  induction k with
  | zero => rw [cpow_zero, cpow_zero, pull_cast, (hN q).2.1 f hE]
  | succ k ih => rw [cpow_succ, cpow_succ, pull_cast, (hN q).1, ih]
end LateralTheory.E.LeafProjPf
