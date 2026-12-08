-- Prove2me | solution 3 for GroundTheory.Automorphic.Sobolev.pdT_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:45:16.195616+00:00
-- url     : https://prove2.me/submissions/6641d552-238a-467c-a102-7c1f1abe5781

import Mathlib
import Definitions.hex_82.hex_e9.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticDiffOp
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory
open scoped ContDiff
noncomputable section
variable {n : ℕ}
theorem solution {k : ℕ} (J : Fin k → Fin n) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    pdT J f x = iteratedFDeriv ℝ k f x (fun l ↦ ev (J l)) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold pdT; try unfold iteratedFDeriv; first | rfl | simp_all | ring | omega | grind | aesop)
