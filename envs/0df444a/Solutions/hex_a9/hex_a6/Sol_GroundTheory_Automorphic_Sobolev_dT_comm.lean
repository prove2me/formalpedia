-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.dT_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:32:48.581226+00:00
-- url     : https://prove2.me/submissions/b3b6b477-3f08-4633-88f5-30d719005e25

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Theorems.hex_82.hex_38.Thm_GroundTheory_Automorphic_Sobolev_contDiff_dT
import Theorems.hex_e4.hex_f1.Thm_GroundTheory_Automorphic_Sobolev_dT_cons
import Theorems.hex_c4.hex_81.Thm_GroundTheory_Automorphic_Sobolev_fderiv_dT_apply
import Theorems.hex_57.hex_27.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_zero
import Theorems.hex_92.hex_a3.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_zero
import Theorems.hex_58.hex_c9.Thm_GroundTheory_Automorphic_Sobolev_dT_zero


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
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {f : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) {k l : ℕ} (v : Fin k → 𝔼) (w : Fin l → 𝔼) :
    dT v (dT w f) = dT w (dT v f) := by
  induction k generalizing f with
  | zero => rw [dT_zero, dT_zero]
  | succ k ih =>
    rw [← Fin.cons_self_tail v, dT_cons (contDiff_dT hf w), dT_cons hf]
    funext x
    rw [ih hf (Fin.tail v)]
    exact fderiv_dT_apply (contDiff_dT hf _) w _ x
end GroundTheory.Automorphic.Sobolev
