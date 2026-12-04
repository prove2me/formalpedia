-- Prove2me | solution 1 for GlobalTheory.JSW.SpanModel.smoothSpan_le_mspan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:42:15.63863+00:00
-- url     : https://prove2.me/submissions/18e99ff4-329c-41a4-b830-7e3053fe715e

import Mathlib
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_dc.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothSpanLeMspan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.SpanModel
open GlobalTheory.CuspRep GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.JSW.SpanModel
theorem _root_.solution (π : CuspSub E a) : smoothSpan π ≤ mspan π := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨f, φ, hf, hφ, rfl⟩
  exact Submodule.mem_sInf.2 fun S hS => hS.2.2.1 _ (hS.1 φ hφ) f hf
end GlobalTheory.JSW.SpanModel
