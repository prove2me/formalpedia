-- Prove2me | solution 1 for GlobalTheory.UnrEuler.IdealPart.nrm_cpow_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:32:48.886785+00:00
-- url     : https://prove2.me/submissions/8f6ddb01-45f6-4354-a7cf-c3d8180dedbe

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_9c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateGroupPointsInjectiveMul
import Theorems.hex_b0.hex_6d.Thm_GlobalTheory_UnrEuler_IdealPart_absNorm_pos
import Theorems.hex_0f.hex_89.Thm_GlobalTheory_UnrEuler_IdealPart_nrm_eq_prod
import Theorems.hex_bd.hex_f4.Thm_GlobalTheory_UnrEuler_nrm_pos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors
open Formalism.L2.Host (aboveF)
open GlobalTheory GlobalTheory.UnrEuler GlobalTheory.UnrEuler.IdealPart
theorem solution {E : Type} [Field E] [NumberField E] {𝔞 : FractionalIdeal (𝓞 E)⁰ E} (h : 𝔞 ≠ 0)
    (S : Finset (HeightOneSpectrum (𝓞 E))) (hS : ∀ w, FractionalIdeal.count E w 𝔞 ≠ 0 → w ∈ S) (s : ℂ) :
    (nrm 𝔞 : ℂ) ^ (-s) = ∏ w ∈ S, npow w (-(s * (FractionalIdeal.count E w 𝔞 : ℂ))) := by
  have hp := nrm_pos h
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne'), ← Complex.ofReal_log hp.le, nrm_eq_prod h S hS,
    Real.log_prod (fun w _ => (zpow_pos (absNorm_pos w) _).ne'), Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  refine Finset.prod_congr rfl fun w _ => ?_
  have hw := absNorm_pos w
  have e : ((Ideal.absNorm w.asIdeal : ℕ) : ℂ) = ((Ideal.absNorm w.asIdeal : ℝ) : ℂ) := by simp
  unfold npow
  rw [e, Complex.cpow_def_of_ne_zero (by exact_mod_cast hw.ne'), ← Complex.ofReal_log hw.le, Real.log_zpow]
  congr 1
  push_cast
  ring
