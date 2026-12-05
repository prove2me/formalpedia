-- Prove2me | solution 1 for GlobalTheory.TransODE.linear_ode_eq_exp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:46:10.13328+00:00
-- url     : https://prove2.me/submissions/79723802-f7f4-4b49-83c5-e06be11077f8

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_df.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimTranslationInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
open GlobalTheory GlobalTheory.TransODE
open NormedSpace
theorem solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : E →L[ℝ] E) (y : ℝ → E) (hy : ∀ s, HasDerivAt y (L (y s)) s) (t : ℝ) :
    y t = exp (t • L) (y 0) := by
  let z : ℝ → E := fun s => exp ((t - s) • L) (y s)
  have hd : ∀ s, HasDerivAt z 0 s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ => exp (u • L)) (exp ((t - s) • L) * L) (t - s) :=
      hasDerivAt_exp_smul_const L (t - s)
    have h2 : HasDerivAt (fun s : ℝ => t - s) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t
    have h3 := h1.scomp s h2
    have h4 := h3.clm_apply (hy s)
    convert h4 using 1
    · rfl
    · simp [Function.comp_def]
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simpa [z] using hc
