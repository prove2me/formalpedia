-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaIndep.ThPairs_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:40:03.087387+00:00
-- url     : https://prove2.me/submissions/9e75b115-e573-4591-8903-7c068d86ccde

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_79.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaIndependence_YliftLeOrth
import Theorems.hex_21.hex_6e.Thm_PI_UnitaryGroupMassFormula_BetaIndep_Hp_le_orth
import Theorems.hex_f6.hex_4b.Thm_PI_UnitaryGroupMassFormula_BetaIndep_mem_ThPairs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaIndep
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (Λ : Submodule (𝓞 E) S.V) {T T' : E} (F : LFlag S r T) (F' F'' : LFlag S r T')
  (β₁ β₂ : S.V ≃ₗ[E] S.V)
namespace PI.UnitaryGroupMassFormula.BetaIndep
theorem _root_.solution (hΛ : Submodule.IsLattice E Λ)
    (H : ∀ v ∈ orth S (Xsp F'), β₁ v - β₂ v ∈ Xsp F'') :
    ThPairs Λ F F' F'' β₁ = ThPairs Λ F F' F'' β₂ := by
  ext p
  rw [mem_ThPairs, mem_ThPairs]
  have hd : p.1 ∈ Hp Λ F F' → β₁ p.1 - β₂ p.1 ∈ Xsp F'' := fun h1 => H p.1 (Hp_le_orth Λ hΛ F F' h1)
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩
    have e : β₂ p.1 - p.2 = (β₁ p.1 - p.2) - (β₁ p.1 - β₂ p.1) := by abel
    rw [e]
    exact sub_mem h4 (hd h1)
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩
    have e : β₁ p.1 - p.2 = (β₂ p.1 - p.2) + (β₁ p.1 - β₂ p.1) := by abel
    rw [e]
    exact add_mem h4 (hd h1)
end PI.UnitaryGroupMassFormula.BetaIndep
