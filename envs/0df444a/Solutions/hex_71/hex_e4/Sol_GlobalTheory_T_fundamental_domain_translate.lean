-- Prove2me | solution 1 for GlobalTheory.T.fundamental_domain_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:36:02.597514+00:00
-- url     : https://prove2.me/submissions/2181b42d-7180-44f5-96c4-6554249349ee

import Mathlib
import Definitions.hex_09.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainTranslate
import Mathlib
import Definitions.hex_50.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainTranslateStatement
import Theorems.hex_b8.hex_e6.Thm_GlobalTheory_fundamentalDomain_translate_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] (Q : Subgroup G) (𝓓 : Set G) (m : G), IsFundamentalDomain Q 𝓓 μ → IsFundamentalDomain (Q.map (MulAut.conj m⁻¹).toMonoidHom) ((fun g => m⁻¹ * g) '' 𝓓) μ ∧ ∀ φ : G → ENNReal, ∫⁻ g in 𝓓, φ (m⁻¹ * g) ∂μ = ∫⁻ g in (fun g => m⁻¹ * g) '' 𝓓, φ g ∂μ := by
  first | exact @GlobalTheory.fundamentalDomain_translate_conj | exact GlobalTheory.fundamentalDomain_translate_conj | (intros; apply GlobalTheory.fundamentalDomain_translate_conj <;> assumption)
end _root_.GlobalTheory.T
