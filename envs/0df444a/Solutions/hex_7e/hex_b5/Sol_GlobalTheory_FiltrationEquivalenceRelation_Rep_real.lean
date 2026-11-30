-- Prove2me | solution 1 for GlobalTheory.FiltrationEquivalenceRelation.Rep.real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:10:29.670053+00:00
-- url     : https://prove2.me/submissions/d174f887-b551-4511-9df8-45579ba56e79

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOrthSucc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiltrationEquivalenceRelation
open Formalism.BasicNotions.TH
open scoped InnerProductSpace
variable {p q : ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {E : Ix p q → Ix p q → Module.End ℂ V}
namespace GlobalTheory.FiltrationEquivalenceRelation
namespace Rep
theorem _root_.solution (h : Rep E) {a : Ix p q} {v : V} (hv : v ≠ 0) {c : ℂ} (hc : E a a v = c • v) :
    ((c.re : ℝ) : ℂ) = c := by
  have := h.2.1 a a (sb_refl a) v v
  rw [hc, inner_smul_left, inner_smul_right] at this
  have h2 := mul_right_cancel₀ (by rwa [Ne, inner_self_eq_zero]) this
  exact Complex.conj_eq_iff_re.mp h2
end Rep
end GlobalTheory.FiltrationEquivalenceRelation
