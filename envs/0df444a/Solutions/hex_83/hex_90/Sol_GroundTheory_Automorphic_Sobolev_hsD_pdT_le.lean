-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.hsD_pdT_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:21:49.321432+00:00
-- url     : https://prove2.me/submissions/73d6ea04-f3d8-4090-8e06-46a537d85916

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Theorems.hex_ec.hex_09.Thm_GroundTheory_Automorphic_Sobolev_hsD_add_sq
import Theorems.hex_9f.hex_5c.Thm_GroundTheory_Automorphic_Sobolev_hsD_nonneg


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
theorem _root_.solution {f : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) (m : ℕ) {k : ℕ} (I : Fin k → Fin n)
    (x : 𝔼) : hsD m (pdT I f) x ≤ hsD (m + k) f x := by
  refine (pow_le_pow_iff_left₀ (hsD_nonneg _ _ _) (hsD_nonneg _ _ _) two_ne_zero).1 ?_
  rw [hsD_add_sq hf]
  exact Finset.single_le_sum (f := fun I ↦ hsD m (pdT I f) x ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ I)
end GroundTheory.Automorphic.Sobolev
