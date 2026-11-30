-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.dT_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:42:00.171021+00:00
-- url     : https://prove2.me/submissions/99ffa948-7e6f-4715-8323-f48b57927872

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Theorems.hex_b2.hex_1a.Thm_GroundTheory_Automorphic_Sobolev_contDiffAt_nat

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
theorem _root_.solution {f g : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {k : ℕ}
    (v : Fin k → 𝔼) : dT v (fun y ↦ f y + g y) = fun x ↦ dT v f x + dT v g x := by
  funext x
  have h : (fun y ↦ f y + g y) = f + g := rfl
  rw [dT, h, iteratedFDeriv_add_apply (contDiffAt_nat hf k x) (contDiffAt_nat hg k x)]
  rfl
end GroundTheory.Automorphic.Sobolev
