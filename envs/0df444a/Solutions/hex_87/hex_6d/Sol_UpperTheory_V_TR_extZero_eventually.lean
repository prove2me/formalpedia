-- Prove2me | solution 1 for UpperTheory.V.TR.extZero_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:09:45.511624+00:00
-- url     : https://prove2.me/submissions/961a638e-4c07-4e84-890e-06a9ce71d7e1

import Mathlib
import Definitions.hex_c1.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RealCusp
import Definitions.hex_c7.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RChar2
import Theorems.hex_c3.hex_24.Thm_UpperTheory_V_TR_unit_ne_zero
import Theorems.hex_38.hex_c9.Thm_UpperTheory_V_TR_extZero_unit
import Theorems.hex_9d.hex_bb.Thm_GlobalTheory_CuspRep_extZero_unit
import Theorems.hex_57.hex_1c.Thm_GlobalTheory_CuspRep_unit_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Topology
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.TR
variable {ι : Type} [Fintype ι]
namespace UpperTheory.V.TR
theorem _root_.solution {ψ : (ι → ℝ)ˣ →* ℂˣ} {L : (ι → ℝ) →L[ℝ] ℂ}
    (hL : ∀ z, ((ψ (expU z) : ℂˣ) : ℂ) = Complex.exp (L z)) (u : (ι → ℝ)ˣ) :
    extZero ψ =ᶠ[𝓝 (u : ι → ℝ)] fun x => (ψ u : ℂˣ) * Complex.exp (L fun i => Real.log (x i / (u : ι → ℝ) i)) := by
  have h : ∀ᶠ x in 𝓝 (u : ι → ℝ), ∀ i, 0 < x i / (u : ι → ℝ) i :=
    Filter.eventually_all.2 fun i => ((continuous_apply i).div_const _).continuousAt.eventually_const_lt
      (by beta_reduce; rw [div_self (unit_ne_zero u i)]; exact one_pos)
  filter_upwards [h] with x hx
  have e : x = ((u * expU fun i => Real.log (x i / (u : ι → ℝ) i) : (ι → ℝ)ˣ) : ι → ℝ) := by
    funext i
    change x i = (u : ι → ℝ) i * Real.exp (Real.log (x i / (u : ι → ℝ) i))
    rw [Real.exp_log (hx i), mul_div_cancel₀ _ (unit_ne_zero u i)]
  conv_lhs => rw [e, extZero_unit, map_mul, Units.val_mul, hL]
end UpperTheory.V.TR
