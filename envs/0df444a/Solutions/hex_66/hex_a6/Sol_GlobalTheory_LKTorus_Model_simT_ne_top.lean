-- Prove2me | solution 1 for GlobalTheory.LKTorus.Model.simT_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:06:25.954258+00:00
-- url     : https://prove2.me/submissions/482d9567-dc8c-453c-aed0-7080aff38ad5

import Mathlib
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSub
import Definitions.hex_e9.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsingletonComplex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LKTorus GlobalTheory.LKTorus.Model
open Complex
namespace GlobalTheory.LKTorus.Model
theorem _root_.solution : simT ℝ conjCC ≠ ⊤ := by
  intro h
  have hm : (⟨(1, 2), (1, 2⁻¹), by ext <;> simp, by ext <;> simp⟩ : (ℂ × ℂ)ˣ) ∈ simT ℝ conjCC := by
    rw [h]; trivial
  obtain ⟨t, ht⟩ := hm
  have h' : ((1, 2) : ℂ × ℂ) * conjCC (1, 2) = algebraMap ℝ (ℂ × ℂ) t := ht
  have h1 := congrArg (fun z : ℂ × ℂ => z.1.re) h'
  have h2 := congrArg (fun z : ℂ × ℂ => z.2.re) h'
  simp only [conjCC_apply, Prod.fst_mul, Prod.snd_mul, Complex.mul_conj, Prod.algebraMap_apply,
    Complex.coe_algebraMap, Complex.ofReal_re] at h1 h2
  simp [Complex.normSq_apply] at h1 h2
  linarith
end GlobalTheory.LKTorus.Model
