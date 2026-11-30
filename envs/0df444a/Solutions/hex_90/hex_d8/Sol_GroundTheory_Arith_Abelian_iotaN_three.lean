-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.iotaN_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:33:06.44611+00:00
-- url     : https://prove2.me/submissions/4ee729e4-ea1e-4b6c-9db7-49dc7fae237a

import Mathlib
import Definitions.hex_28.hex_f3.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronReduction
import Definitions.hex_0f.hex_ce.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronSplitVal
import Theorems.hex_35.hex_e1.Thm_GroundTheory_Arith_Abelian_top_ne_two_mul
import Theorems.hex_ac.hex_56.Thm_GroundTheory_Arith_Abelian_iotaN_of_le
import Theorems.hex_ec.hex_08.Thm_GroundTheory_Arith_Abelian_iotaN_of_lt
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
open IsDiscreteValuationRing
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {n : ℕ} {N a₁ b₁ m₁ a₂ b₂ m₂ a₃ b₃ m₃ : ℕ∞} (hN : 1 ≤ N)
    (c₁ : (a₁ < b₁ ∧ a₁ = N ∧ m₁ = N) ∨ (b₁ ≤ a₁ ∧ b₁ = min m₁ N))
    (c₂ : (a₂ < b₂ ∧ a₂ = N ∧ m₂ = N) ∨ (b₂ ≤ a₂ ∧ b₂ = min m₂ N))
    (c₃ : (a₃ < b₃ ∧ a₃ = N ∧ m₃ = N) ∨ (b₃ ≤ a₃ ∧ b₃ = min m₃ N))
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hm₃ : 1 ≤ m₃)
    (s₁ : a₁ < b₁ → (n : ℕ∞) < 3 * N → a₁ + b₁ = n)
    (s₂ : a₂ < b₂ → (n : ℕ∞) < 3 * N → a₂ + b₂ = n)
    (s₃ : a₃ < b₃ → (n : ℕ∞) < 3 * N → a₃ + b₃ = n)
    (hsm : 2 * N < n → m₁ + m₂ + m₃ = 2 * N)
    (hsb : (3 * N < n → b₁ + b₂ + b₃ = 3 * N) ∧ ((n : ℕ∞) < 3 * N → b₁ + b₂ + b₃ = n) ∧
      (3 * N = n → (n : ℕ∞) ≤ b₁ + b₂ + b₃)) :
    iotaN n a₁ b₁ + iotaN n a₂ b₂ + iotaN n a₃ b₃ = 0 := by
  rcases lt_or_ge (n : ℕ∞) (3 * N) with hlt | hge
  ·
    have e := hsb.2.1 hlt
    have hb : ∀ {b : ℕ∞}, b ≤ b₁ + b₂ + b₃ → b ≠ ⊤ := fun h ht => by
      rw [e, ht] at h; simp at h
    have key : ∀ {a b m : ℕ∞}, ((a < b ∧ a = N ∧ m = N) ∨ (b ≤ a ∧ b = min m N)) →
        (a < b → (n : ℕ∞) < 3 * N → a + b = n) → b ≠ ⊤ → iotaN n a b = ((b.toNat : ℕ) : ZMod n) := by
      intro a b m c s hbt
      rcases c with ⟨hab, ha, -⟩ | ⟨hba, -⟩
      · rw [iotaN_of_lt hab]
        have h1 := s hab hlt
        have hat : a ≠ ⊤ := hab.ne_top
        lift a to ℕ using hat
        lift b to ℕ using hbt
        simp only [ENat.toNat_natCast]
        have h2 : a + b = n := by exact_mod_cast h1
        rw [neg_eq_iff_add_eq_zero, ← Nat.cast_add, show a + b = n by omega, ZMod.natCast_self]
      · rw [iotaN_of_le hba]
    have hb₁ : b₁ ≠ ⊤ := hb (by rw [add_assoc]; exact le_self_add)
    have hb₂ : b₂ ≠ ⊤ := hb (by rw [add_comm b₁, add_assoc]; exact le_self_add)
    have hb₃ : b₃ ≠ ⊤ := hb le_add_self
    rw [key c₁ s₁ hb₁, key c₂ s₂ hb₂, key c₃ s₃ hb₃]
    lift b₁ to ℕ using hb₁
    lift b₂ to ℕ using hb₂
    lift b₃ to ℕ using hb₃
    simp only [ENat.toNat_natCast]
    have : b₁ + b₂ + b₃ = n := by exact_mod_cast e
    rw [← Nat.cast_add, ← Nat.cast_add, this, ZMod.natCast_self]
  · have hNt : N ≠ ⊤ := by rintro rfl; simp at hge
    lift N to ℕ using hNt
    have hN1 : 1 ≤ N := by exact_mod_cast hN
    have h3 : 3 * N ≤ n := by exact_mod_cast hge
    have em := hsm (by exact_mod_cast (show 2 * N < n by omega))
    have hm₁t : m₁ ≠ ⊤ := by rintro rfl; simp at em; exact absurd em (top_ne_two_mul N)
    have hm₂t : m₂ ≠ ⊤ := by rintro rfl; simp at em; exact absurd em (top_ne_two_mul N)
    have hm₃t : m₃ ≠ ⊤ := by rintro rfl; simp at em; exact absurd em (top_ne_two_mul N)
    lift m₁ to ℕ using hm₁t
    lift m₂ to ℕ using hm₂t
    lift m₃ to ℕ using hm₃t
    have em' : m₁ + m₂ + m₃ = 2 * N := by exact_mod_cast em
    have h1 : 1 ≤ m₁ := by exact_mod_cast hm₁
    have h2 : 1 ≤ m₂ := by exact_mod_cast hm₂
    have h3' : 1 ≤ m₃ := by exact_mod_cast hm₃
    have hb3 : 3 * N ≤ b₁ + b₂ + b₃ := by
      rcases lt_or_eq_of_le h3 with h | h
      · rw [hsb.1 (by exact_mod_cast h)]
      · have := hsb.2.2 (by exact_mod_cast h)
        rw [← h] at this; exact_mod_cast this
    have mincast : ∀ m : ℕ, min (m : ℕ∞) (N : ℕ∞) = ((min m N : ℕ) : ℕ∞) := fun m => by
      norm_cast
    rcases c₁ with ⟨l₁, a₁e, m₁e⟩ | ⟨l₁, b₁e⟩ <;> rcases c₂ with ⟨l₂, a₂e, m₂e⟩ | ⟨l₂, b₂e⟩ <;>
      rcases c₃ with ⟨l₃, a₃e, m₃e⟩ | ⟨l₃, b₃e⟩
    · have : m₁ = N := by exact_mod_cast m₁e
      have : m₂ = N := by exact_mod_cast m₂e
      omega
    · have : m₁ = N := by exact_mod_cast m₁e
      have : m₂ = N := by exact_mod_cast m₂e
      omega
    · have : m₁ = N := by exact_mod_cast m₁e
      have : m₃ = N := by exact_mod_cast m₃e
      omega
    · have hm1 : m₁ = N := by exact_mod_cast m₁e
      rw [iotaN_of_lt l₁, iotaN_of_le l₂, iotaN_of_le l₃, a₁e, b₂e, b₃e, mincast, mincast]
      simp only [ENat.toNat_natCast]
      rw [show min m₂ N = m₂ by omega, show min m₃ N = m₃ by omega, add_assoc, neg_add_eq_zero,
        ← Nat.cast_add, show m₂ + m₃ = N by omega]
    · have : m₂ = N := by exact_mod_cast m₂e
      have : m₃ = N := by exact_mod_cast m₃e
      omega
    · have hm2 : m₂ = N := by exact_mod_cast m₂e
      rw [iotaN_of_le l₁, iotaN_of_lt l₂, iotaN_of_le l₃, a₂e, b₁e, b₃e, mincast, mincast]
      simp only [ENat.toNat_natCast]
      rw [show min m₁ N = m₁ by omega, show min m₃ N = m₃ by omega, add_right_comm,
        add_neg_eq_zero, ← Nat.cast_add, show m₁ + m₃ = N by omega]
    · have hm3 : m₃ = N := by exact_mod_cast m₃e
      rw [iotaN_of_le l₁, iotaN_of_le l₂, iotaN_of_lt l₃, a₃e, b₁e, b₂e, mincast, mincast]
      simp only [ENat.toNat_natCast]
      rw [show min m₁ N = m₁ by omega, show min m₂ N = m₂ by omega, add_neg_eq_zero,
        ← Nat.cast_add, show m₁ + m₂ = N by omega]
    · exfalso
      rw [b₁e, b₂e, b₃e, mincast, mincast, mincast] at hb3
      have : 3 * N ≤ min m₁ N + min m₂ N + min m₃ N := by exact_mod_cast hb3
      omega
end GroundTheory.Arith.Abelian
