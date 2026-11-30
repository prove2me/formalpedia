-- Prove2me | solution 1 for GlobalTheory.EtC.pull_cpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T23:30:57.44403+00:00
-- url     : https://prove2.me/submissions/92743b63-ba0b-4b18-8a58-100d86d68d4b

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_b9.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupChernKummerPullbackNaturalityStatement
import Definitions.hex_77.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvPullbackPgl
import Theorems.hex_91.hex_01.Thm_GlobalTheory_EtC_pull_htCast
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
open GlobalTheory GlobalTheory.EtC
namespace GlobalTheory.EtC
theorem _root_.solution (q : ℕ) [NeZero q] (hA : DivisorNaturality) {E E' : Spc} (f : E ⟶ E') (hE' : Inv q E') (x : Ht q E' 2 1) (k : ℕ) :
    pull _ f _ _ (cpow q x k) = cpow q (pull _ f _ _ x : Ht q E 2 1) k := by
  induction k with
  | zero => rw [cpow_zero, cpow_zero, pull_htCast, (hA q).2.1 f hE']
  | succ k ih => rw [cpow_succ, cpow_succ, pull_htCast, (hA q).1, ih]
end GlobalTheory.EtC
