-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.tail_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:32:14.299674+00:00
-- url     : https://prove2.me/submissions/451b72ea-5ae2-4bea-913a-4c8377c9e1e5

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {n' k1 : ℕ} {p t m c r : ℕ} {TT : Finset (Fin n')} {a b : Fin n' → ℤ}
  {lam0 : Fin n' → Fin (k1 + 1) → ℤ} {w : ℕ → Fin n' → ℤ}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (h : Std p n' k1 t m c r TT a b lam0 w) (j l : ℕ) :
    0 ≤ ((n' / 2 : ℕ) : ℤ) * l * ((NN k1 t (j + 1) : ℤ) - 2 * r + l - t) := by
  have hr := h.two_r
  have hr' : (2 * r : ℤ) ≤ k1 + 1 := by exact_mod_cast hr
  apply mul_nonneg (mul_nonneg (by positivity) (by positivity))
  unfold NN
  push_cast
  nlinarith [(by positivity : (0 : ℤ) ≤ (j : ℤ) * t), (by positivity : (0 : ℤ) ≤ (j : ℤ)),
    (by positivity : (0 : ℤ) ≤ (l : ℤ))]
end Formalism.MainNotions.FormalGroupSystem.Pf
