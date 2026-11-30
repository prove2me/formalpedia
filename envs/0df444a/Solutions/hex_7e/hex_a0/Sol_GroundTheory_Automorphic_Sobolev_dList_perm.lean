-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.dList_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:13:57.981442+00:00
-- url     : https://prove2.me/submissions/05830025-8b9a-459c-ba5d-a6f7f05dcaca

import Mathlib
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Definitions.hex_61.hex_ff.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_TupleOp
import Theorems.hex_c6.hex_48.Thm_GroundTheory_Automorphic_Sobolev_contDiff_dList
import Theorems.hex_ea.hex_c0.Thm_GroundTheory_Automorphic_Sobolev_fderiv_fderiv_apply_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open scoped ContDiff
open Finset
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {f : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) {L L' : List 𝔼} (h : L.Perm L') :
    dList L f = dList L' f := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    show (fun x => fderiv ℝ (dList _ f) x a) = (fun x => fderiv ℝ (dList _ f) x a)
    rw [ih]
  | swap a b L =>
    funext z
    exact fderiv_fderiv_apply_comm (contDiff_dList hf L) z b a
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
end GroundTheory.Automorphic.Sobolev
