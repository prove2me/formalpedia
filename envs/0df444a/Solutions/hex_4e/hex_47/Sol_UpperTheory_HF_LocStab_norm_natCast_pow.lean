-- Prove2me | solution 1 for UpperTheory.HF.LocStab.norm_natCast_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:14:19.418365+00:00
-- url     : https://prove2.me/submissions/efbfb875-d204-44ec-9769-649b46cce9ec

import Mathlib
import Definitions.hex_36.hex_50.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_LocStab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
open UpperTheory UpperTheory.HF UpperTheory.HF.LocStab
open Polynomial
variable {E : Type} [Field E] [NumberField E]
variable {l : ℕ} [Fact l.Prime]
namespace UpperTheory.HF.LocStab
theorem _root_.solution (c : E →+* PadicAlgCl l) (m : ℕ) :
    ‖c ((l : E) ^ m)‖ = ((l : ℝ)⁻¹) ^ m := by
  rw [map_pow, map_natCast, norm_pow]
  congr 1
  have h : ((l : ℕ) : PadicAlgCl l) = algebraMap ℚ_[l] (PadicAlgCl l) (l : ℚ_[l]) := by simp
  rw [h, PadicAlgCl.norm_extends, Padic.norm_p]
end UpperTheory.HF.LocStab
