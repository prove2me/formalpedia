-- Prove2me | solution 1 for GlobalTheory.JSW.MirSemi.locSpan_le_rspan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:57:08.129749+00:00
-- url     : https://prove2.me/submissions/52378b4d-d457-4cc8-85d3-ed9156101530

import Mathlib
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerInfMemLocSpan
import Theorems.hex_35.hex_28.Thm_GlobalTheory_JSW_MirSemi_locSpan_le
import Theorems.hex_5d.hex_09.Thm_GlobalTheory_JSW_rt_mem_rspan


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
theorem _root_.solution {π : CuspSub E a} {φ : Sm E a} (hφ : φ ∈ π.V) : locSpan S φ.1 ≤ rspan π :=
  locSpan_le (mem_rspan hφ) (fun _ hF h _ => rt_mem_rspan hF h) fun _ hF _ _ ν _ _ _ hk => kerInf_mem_rspan hF ν hk
end GlobalTheory.JSW.MirSemi
