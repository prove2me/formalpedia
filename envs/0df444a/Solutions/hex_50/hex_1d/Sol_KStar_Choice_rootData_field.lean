-- Prove2me | solution 1 for KStar.Choice.rootData_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:28:45.118019+00:00
-- url     : https://prove2.me/submissions/77b7d64d-0d6b-4dbd-ba16-e58dfc8c0dbf

import Definitions.hex_df.hex_36.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_LtHalfPredOfLog
import Definitions.hex_30.hex_be.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_NCField
import Theorems.hex_f6.hex_04.Thm_KStar_Choice_rootDeg_dvd
import Theorems.hex_a7.hex_e0.Thm_KStar_Choice_RamLE_pred_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField
namespace KStar.Choice
variable (E : Type*) [Field E] [NumberField E] {l : ℕ}
private theorem rootNu_pos_iff (hl : l.Prime) : 0 < rootNu E l ↔ l ∣ Units.torsionOrder E := by
  have := Fact.mk hl
  unfold rootNu
  rw [Nat.pos_iff_ne_zero, ne_eq, padicValNat.eq_zero_iff]
  have h1 := hl.one_lt
  have h2 := Units.torsionOrder_pos E
  constructor
  · intro h
    by_contra h'
    exact h (Or.inr (Or.inr h'))
  · rintro h (h' | h' | h')
    · omega
    · omega
    · exact h' h
end KStar.Choice
end

set_option autoImplicit false
open NumberField
open KStar KStar.Choice
variable (E : Type*) [Field E] [NumberField E] {l : ℕ}
namespace KStar.Choice
theorem _root_.solution {S L : Finset ℕ} (hS : ∀ l ∈ S, l.Prime)
    (hunr : ∀ l, l.Prime → l ≠ 2 → l ∉ S → l ∉ L → RamLE E l 1)
    (hL : ∀ l ∈ L, l.Prime ∧ 3 < l ∧ RamLE E l 2) :
    RootData S L (rootNu E) (rootDeg E) where
  prime_small := hS
  nu_two := (rootNu_pos_iff E Nat.prime_two).2 (Units.even_torsionOrder E).two_dvd
  one_lt := fun l hl h0 => by
    obtain ⟨h1, h2⟩ := rootDeg_dvd E hl
    have h3 := hl.two_le
    have h4 : 0 < rootDeg E l := Nat.pos_of_dvd_of_pos h1 (by omega)
    have h5 : rootDeg E l ≠ 1 := fun h => by have := h2.1 h; omega
    omega
  unramified := fun l hl h2 h3 h4 => by
    obtain ⟨h5, h6⟩ := rootDeg_dvd E hl
    have h7 := (hunr l hl h2 h3 h4).pred_le hl
    have h8 := hl.two_le
    have h9 := Nat.le_of_dvd (by omega) h5
    refine ⟨?_, by omega⟩
    by_contra h0
    have := h6.2 (Nat.pos_of_ne_zero h0)
    omega
  large := fun l hm => by
    obtain ⟨hl, h3, h4⟩ := hL l hm
    have h7 := h4.pred_le hl
    refine ⟨?_, by omega⟩
    by_contra h0
    have := (rootDeg_dvd E hl).2.2 (Nat.pos_of_ne_zero h0)
    omega
  small := fun l hm => (rootDeg_dvd E (hS l hm)).1
end KStar.Choice
