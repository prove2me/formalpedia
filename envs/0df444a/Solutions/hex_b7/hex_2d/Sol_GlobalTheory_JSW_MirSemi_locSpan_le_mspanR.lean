-- Prove2me | solution 1 for GlobalTheory.JSW.MirSemi.locSpan_le_mspanR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:29:17.210747+00:00
-- url     : https://prove2.me/submissions/6cc2ed08-a930-4a24-8267-71115931324d

import Mathlib
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerInfMemLocSpan
import Theorems.hex_62.hex_f1.Thm_GlobalTheory_JSW_MirSemi_locSpan_le_rspan
import Theorems.hex_91.hex_e0.Thm_GlobalTheory_JSW_rspan_eq_mspanR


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
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirSemi
open GlobalTheory.CuspRep GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable {S : Finset (HeightOneSpectrum (𝓞 E))} {F₀ : GA E a → ℂ}
namespace GlobalTheory.JSW.MirSemi
theorem _root_.solution {π : CuspSub E a} {φ : Sm E a} (hφ : φ ∈ π.V) : locSpan S φ.1 ≤ mspanR π := by
  rw [← rspan_eq_mspanR]; exact locSpan_le_rspan hφ
end GlobalTheory.JSW.MirSemi
