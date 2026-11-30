-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.hsD_const_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:57:18.494064+00:00
-- url     : https://prove2.me/submissions/e75c3cda-cf80-4aa8-ab74-98acf67e1766

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Theorems.hex_f4.hex_3b.Thm_GroundTheory_Automorphic_Sobolev_hsD_eq_norm
import Theorems.hex_d9.hex_cf.Thm_GroundTheory_Automorphic_Sobolev_hsVec_const_mul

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
theorem _root_.solution {f : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) (c : ℂ) (k : ℕ) (x : 𝔼) :
    hsD k (fun y ↦ c * f y) x = ‖c‖ * hsD k f x := by
  simp_rw [hsD_eq_norm, hsVec_const_mul hf, norm_smul]
end GroundTheory.Automorphic.Sobolev
