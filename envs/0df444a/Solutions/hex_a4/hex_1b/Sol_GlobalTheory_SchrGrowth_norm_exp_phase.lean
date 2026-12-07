-- Prove2me | solution 1 for GlobalTheory.SchrGrowth.norm_exp_phase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:19:44.358486+00:00
-- url     : https://prove2.me/submissions/8bd7d743-d3c8-4794-8c01-d277b3e3cf17

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_f0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerTranslationSeminormBound
import Theorems.hex_f4.hex_04.Thm_GlobalTheory_SchrGrowth_phase_apply
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
import Theorems.hex_c3.hex_de.Thm_GlobalTheory_RatRow_phase


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SchrGrowth
open GlobalTheory.ArchUniq
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V]
namespace GlobalTheory.SchrGrowth
theorem _root_.solution {P : V → V → ℝ} (h : IsPairing P) (w : V × V) (y : V) :
    ‖Complex.exp (phase h w.2 y + cst P w)‖ = 1 := by
  have e : phase h w.2 y + cst P w = (((-(2 * Real.pi)) * (P y w.2 + P w.1 w.2 / 2) : ℝ) : ℂ) * Complex.I := by
    rw [phase_apply, cst]; push_cast; ring
  rw [e, Complex.norm_exp_ofReal_mul_I]
end GlobalTheory.SchrGrowth
