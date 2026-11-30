-- Prove2me | solution 1 for GlobalTheory.HopfOrderCheck.hasColen_intFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:12:03.130574+00:00
-- url     : https://prove2.me/submissions/d3ca5b64-dba8-4207-8739-412b7fad208c

import Mathlib
import Definitions.hex_a2.hex_9b.Def_ReciprocityTheory_DualLattices_CharTableIsUnit
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_HasColenNotUniqueWithoutGuard
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_HopfOrderCheck_intFun_eq_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HopfOrderCheck
open ReciprocityTheory.PGsh.L2
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
namespace GlobalTheory.HopfOrderCheck
theorem _root_.solution (v : Valuation C NNReal) {X : Type} [Fintype X] [DecidableEq X] :
    HasColen R v (intFun (C := C) R X) 1 := ⟨1, intFun_eq_span, by simp⟩
end GlobalTheory.HopfOrderCheck
