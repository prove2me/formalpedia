-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.contDiff_fderiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:21:21.956813+00:00
-- url     : https://prove2.me/submissions/99528944-4207-455c-8cb1-3e4c56f6dcde

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Theorems.hex_64.hex_0c.Thm_GroundTheory_Automorphic_Sobolev_contDiff_fderiv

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
theorem _root_.solution {f : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) (a : 𝔼) :
    ContDiff ℝ ∞ (fun x ↦ fderiv ℝ f x a) :=
  (contDiff_fderiv hf).clm_apply contDiff_const
end GroundTheory.Automorphic.Sobolev
