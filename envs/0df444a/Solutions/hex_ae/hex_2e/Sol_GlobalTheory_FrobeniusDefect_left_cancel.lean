-- Prove2me | solution 1 for GlobalTheory.FrobeniusDefect.left_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:03:35.118545+00:00
-- url     : https://prove2.me/submissions/c5b78fa1-9ed3-4b33-83a2-87bc0d0df383

import Mathlib
import Definitions.hex_c1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusEquationOfTwistedCocycleDefect
import Theorems.hex_ed.hex_43.Thm_GlobalTheory_FrobeniusDefect_smul_cancel
import Theorems.hex_d0.hex_35.Thm_GlobalTheory_FrobeniusDefect_mul_left_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FrobeniusDefect
open Matrix
variable {R : Type} [CommRing R] {d : ℕ}
namespace GlobalTheory.FrobeniusDefect
theorem _root_.solution {c : R} (hc : ∀ x : R, c * x = 0 → x = 0)
    {P P' : Matrix (Fin d) (Fin d) R} (h : P' * P = c • 1)
    {X Y : Matrix (Fin d) (Fin d) R} (hXY : P * X = P * Y) : X = Y :=
  smul_cancel hc (by rw [← mul_left_of h X, ← mul_left_of h Y, hXY])
end GlobalTheory.FrobeniusDefect
