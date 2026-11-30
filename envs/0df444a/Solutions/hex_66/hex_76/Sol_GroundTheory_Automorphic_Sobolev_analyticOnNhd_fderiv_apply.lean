-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.analyticOnNhd_fderiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:32:44.346623+00:00
-- url     : https://prove2.me/submissions/9bfc8304-e1f1-4afc-b20a-af224113839a

import Mathlib
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Definitions.hex_61.hex_ff.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_TupleOp
import Theorems.hex_37.hex_f0.Thm_GroundTheory_Automorphic_Sobolev_fderiv_apply_eq_sum
import Theorems.hex_13.hex_b9.Thm_GroundTheory_Automorphic_Sobolev_analyticOnNhd_coord
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp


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
theorem _root_.solution {Ω : Set 𝔼} {f : 𝔼 → ℂ} {c : 𝔼 → 𝔼}
    (hf : AnalyticOnNhd ℝ f Ω) (hc : AnalyticOnNhd ℝ c Ω) :
    AnalyticOnNhd ℝ (fun x => fderiv ℝ f x (c x)) Ω := by
  have e : (fun x => fderiv ℝ f x (c x)) =
      ∑ j, fun x => ((c x j : ℝ) : ℂ) * fderiv ℝ f x (ev j) := by
    funext x
    rw [fderiv_apply_eq_sum f x (c x), Finset.sum_apply]
  rw [e]
  refine Finset.analyticOnNhd_sum _ fun j _ => (analyticOnNhd_coord hc j).mul ?_
  have h1 : AnalyticOnNhd ℝ ((ContinuousLinearMap.apply ℝ ℂ (ev j)) ∘ fderiv ℝ f) Ω :=
    ((ContinuousLinearMap.apply ℝ ℂ (ev j)).analyticOnNhd _).comp hf.fderiv (Set.mapsTo_univ _ _)
  exact h1
end GroundTheory.Automorphic.Sobolev
