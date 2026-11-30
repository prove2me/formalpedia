-- Prove2me | solution 1 for UpperTheory.V.K.cardKill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:55:09.300709+00:00
-- url     : https://prove2.me/submissions/60f27a22-aa8b-4b3a-b72d-978a632625ec

import Mathlib
import Definitions.hex_07.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LengthEqLengthInvariantsOfTorsionLevels
import Definitions.hex_1e.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_CardQuotPow
import Definitions.hex_8e.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_CardKill
import Theorems.hex_4b.hex_8c.Thm_UpperTheory_V_K_cardQuotPow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory.TateLimit
namespace UpperTheory.V.K
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (X : Type) [AddCommGroup X] [Module ℤ_[l] X] [Finite X] (c : ℕ) (Y : Submodule ℤ_[l] X), (∀ y ∈ Y, (l : ℤ_[l]) ^ c • y = 0) → Nat.card Y ≤ Nat.card (X ⧸ lpow l X 1) ^ c := by
  intro l _ X _ _ _ c Y hY
  refine le_trans ?_ (UpperTheory.V.K.cardQuotPow l X c)
  let f : X →ₗ[ℤ_[l]] X := LinearMap.lsmul ℤ_[l] X ((l : ℤ_[l]) ^ c)
  have hr : lpow l X c = LinearMap.range f := rfl
  have hYk : Y ≤ LinearMap.ker f := fun y hy => hY y hy
  have h1 : Nat.card Y ≤ Nat.card (LinearMap.ker f) :=
    Nat.card_le_card_of_injective (Submodule.inclusion hYk) (Submodule.inclusion_injective hYk)
  have h2 := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker f)
  have h3 := Submodule.card_eq_card_quotient_mul_card (LinearMap.range f)
  have h4 : Nat.card (X ⧸ LinearMap.ker f) = Nat.card (LinearMap.range f) :=
    Nat.card_congr f.quotKerEquivRange.toEquiv
  have hpos : 0 < Nat.card (LinearMap.range f) := Nat.card_pos
  rw [hr]
  refine h1.trans (le_of_eq (Nat.eq_of_mul_eq_mul_left hpos ?_))
  rw [h4] at h2
  rw [← h3, h2, mul_comm]
end UpperTheory.V.K
