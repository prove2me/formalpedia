-- Prove2me | solution 1 for GlobalTheory.T.simultaneous_units_mod_n
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:20:41.76859+00:00
-- url     : https://prove2.me/submissions/906464d0-429f-4b2a-ae39-d2cca96e95bc

import Mathlib
import Definitions.hex_89.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimultaneousUnitsModN
import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_20.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimultaneousUnitsModNStatement
import Theorems.hex_0f.hex_0b.Thm_GlobalTheory_DualUnit_dual_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (N : ℕ), 0 < N → ∀ T₁ T₂ : 𝓞 E →+ ℤ, (∀ c, T₁ (H.bar c) = - T₁ c) → (∀ c, T₂ (H.bar c) = - T₂ c) → (∀ c : 𝓞 E, (∀ d : 𝓞 E, (N : ℤ) ∣ T₁ (c * d)) → ∃ b : 𝓞 E, c = N • b) → (∀ c : 𝓞 E, (∀ d : 𝓞 E, (N : ℤ) ∣ T₂ (c * d)) → ∃ b : 𝓞 E, c = N • b) → ∃ μ ν : 𝓞 E, (∃ b : 𝓞 E, μ * ν - 1 = N • b) ∧ (∃ b : 𝓞 E, H.bar μ - μ = N • b) ∧ ∀ c : 𝓞 E, (N : ℤ) ∣ T₁ (μ * c) - T₂ c := by
  first | exact @GlobalTheory.DualUnit.dual_unit | exact GlobalTheory.DualUnit.dual_unit | (intros; apply GlobalTheory.DualUnit.dual_unit <;> assumption)
end _root_.GlobalTheory.T
