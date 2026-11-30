-- Prove2me | solution 1 for GlobalTheory.FiltrationEquivalenceRelation.re_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T10:07:42.163555+00:00
-- url     : https://prove2.me/submissions/c39ddc9d-799b-43f1-9249-b60b96c75742

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOrthSucc
import Theorems.hex_6e.hex_36.Thm_GlobalTheory_FiltrationEquivalenceRelation_re_self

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
theorem _root_.solution (c : ℝ) (x : V) : (⟪x, (c : ℂ) • x⟫_ℂ).re = c * ‖x‖ ^ 2 := by
  rw [inner_smul_right, Complex.re_ofReal_mul, re_self]
end GlobalTheory.FiltrationEquivalenceRelation
