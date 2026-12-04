-- Prove2me | solution 1 for GlobalTheory.CharVal.maxV_span_singleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:09:13.822416+00:00
-- url     : https://prove2.me/submissions/a0228f02-67f0-43cd-85e4-a0cc070beabc

import Mathlib
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CharacterValuation
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Theorems.hex_44.hex_1f.Thm_GlobalTheory_CharVal_val_le_of_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.CharVal
open Formalism.HermitianLatticesTheory Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E]
variable {P : HeightOneSpectrum (𝓞 E)} {I J : Submodule (𝓞 E) E} {γ δ : WithZero (Multiplicative ℤ)}
open NumberField IsDedekindDomain
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E]
variable {P : HeightOneSpectrum (𝓞 E)} {I J : Submodule (𝓞 E) E} {γ δ : WithZero (Multiplicative ℤ)}
namespace GlobalTheory.CharVal
namespace _root_.GlobalTheory.CharVal
theorem _root_.solution (y : E) :
    _root_.GlobalTheory.CharVal.MaxV P (Submodule.span (𝓞 E) {y}) (P.valuation E y) :=
  ⟨_root_.GlobalTheory.CharVal.val_le_of_span fun a ha => by rw [Set.mem_singleton_iff.1 ha],
    y, Submodule.mem_span_singleton_self y, rfl⟩
end _root_.GlobalTheory.CharVal
end GlobalTheory.CharVal
