-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.sqrt_sum_pdT_mul_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:57:48.908643+00:00
-- url     : https://prove2.me/submissions/1b5354d0-30bb-4d0b-ad5d-afdf3684f65d

import Mathlib
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff
import Definitions.hex_b2.hex_0d.Def_GroundTheory_AutomorphicForms_PartialDifferential_SqrtSumPdTMulSubLe
import Theorems.hex_a9.hex_76.Thm_GroundTheory_Automorphic_Sobolev_hsD_mul_sub_le
import Theorems.hex_92.hex_e4.Thm_GroundTheory_Automorphic_Sobolev_dT_const_mul
import Theorems.hex_35.hex_d1.Thm_GroundTheory_Automorphic_Sobolev_dT_sub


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
theorem _root_.solution {f g : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (k : ℕ) (x : 𝔼) :
    Real.sqrt (∑ I : Fin k → Fin n, ‖pdT I (fun y ↦ f y * g y) x - f x * pdT I g x‖ ^ 2) ≤
      ∑ ij ∈ (antidiagonal k).filter (fun ij ↦ 0 < ij.1),
        (k.choose ij.1 : ℝ) * hsD ij.1 f x * hsD ij.2 g x := by
  have e : ∀ I : Fin k → Fin n, pdT I (fun y ↦ f y * g y) x - f x * pdT I g x =
      pdT I (fun y ↦ f y * g y - f x * g y) x := fun I ↦ by
    rw [pdT, pdT, pdT, dT_sub (hf.mul hg) (contDiff_const.mul hg), dT_const_mul hg]
  simp_rw [e]
  exact hsD_mul_sub_le hf hg k x
end GroundTheory.Automorphic.Sobolev
