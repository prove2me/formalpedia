-- Prove2me | solution 1 for KStar.Ram.IsImagQuad.values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:53:36.898183+00:00
-- url     : https://prove2.me/submissions/e277e938-40fe-4d88-85f5-cf0a2e782007

import Definitions.hex_90.hex_b1.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_CondDvd
import Definitions.hex_01.hex_b0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Average
import Definitions.hex_f3.hex_02.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_QuadraticCharacterLegendreSymbol
import Theorems.hex_f8.hex_cd.Thm_KStar_Ram_IsImagQuad_primitiveCharacter_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N]
namespace KStar.Ram
namespace IsImagQuad
theorem _root_.solution {d q₁ : ℕ} (hd : d.Prime) (hq : q₁.Prime) (hd8 : d % 8 = 7)
    (hq8 : q₁ % 8 = 3) {ch ps : DirichletCharacter ℂ N} (hch : IsImagQuad ch d)
    (hps : IsImagQuad ps q₁) :
    SplitsFor 2 ch ∧ ps.primitiveCharacter ((2 : ℕ) : ZMod ps.conductor) = -1 ∧
      (SplitsFor q₁ ch → ps.primitiveCharacter (d : ZMod ps.conductor) = -1) := by
  have : Fact d.Prime := ⟨hd⟩
  have : Fact q₁.Prime := ⟨hq⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold SplitsFor
    rw [hch.primitiveCharacter_eq]
    have : legendreSym d ((2 : ℕ) : ℤ) = 1 := by
      rw [Nat.cast_ofNat, legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight,
        if_neg (by omega), if_pos (by omega)]
    rw [this]; simp
  · rw [hps.primitiveCharacter_eq]
    have : legendreSym q₁ ((2 : ℕ) : ℤ) = -1 := by
      rw [Nat.cast_ofNat, legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight,
        if_neg (by omega), if_neg (by omega)]
    rw [this]; simp
  · unfold SplitsFor
    rw [hch.primitiveCharacter_eq, hps.primitiveCharacter_eq]
    intro h
    rw [legendreSym.quadratic_reciprocity_three_mod_four (p := d) (q := q₁) (by omega) (by omega)]
    push_cast
    rw [h]
end IsImagQuad
end KStar.Ram
