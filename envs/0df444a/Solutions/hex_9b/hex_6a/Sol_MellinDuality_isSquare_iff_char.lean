-- Prove2me | solution 1 for MellinDuality.isSquare_iff_char
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T00:49:48.488926+00:00
-- url     : https://prove2.me/submissions/9986a6ff-8990-47ee-bd7a-3ae66daf3b28

module
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Definitions.hex_53.hex_ec.Def_MellinDuality_Basic
public import Theorems.hex_10.hex_08.Thm_MellinDuality_gi_re
public import Theorems.hex_12.hex_37.Thm_MellinDuality_gi_im
public import Theorems.hex_17.hex_7d.Thm_MellinDuality_gi_sq
public import Theorems.hex_96.hex_32.Thm_MellinDuality_pm_gi_pow_odd
public import Theorems.hex_74.hex_52.Thm_MellinDuality_exists_generator
public import Theorems.hex_71.hex_f4.Thm_MellinDuality_quartic_values
public import Theorems.hex_e0.hex_df.Thm_MellinDuality_quartic_apply_generator
attribute [local simp] MellinDuality.gi_re
attribute [local simp] MellinDuality.gi_im

set_option autoImplicit true
@[expose] public section
public section
open MellinDuality
variable {p : ℕ} [hp : Fact p.Prime]
variable {χ : MulChar (ZMod p) GaussianInt} (hχ : orderOf χ = 4)
include hχ
namespace MellinDuality
theorem _root_.solution {x : ZMod p} (hx : x ≠ 0) : IsSquare x ↔ (χ x = 1 ∨ χ x = -1) := by
  constructor
  · rintro ⟨m, rfl⟩
    have hm : m ≠ 0 := by rintro rfl; simp at hx
    rw [map_mul]
    rcases quartic_values χ hχ hm with h | h | h | h <;> rw [h]
    · left; ring
    · right; rw [← sq, gi_sq]
    · left; ring
    · right; rw [neg_mul_neg, ← sq, gi_sq]
  · intro h
    obtain ⟨g, -, hg⟩ := exists_generator (p := p)
    obtain ⟨j, hj⟩ := hg (Units.mk0 x hx)
    have hxj : x = (g : ZMod p) ^ j := by
      have := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hj
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0] at this
      exact this.symm
    rcases Nat.even_or_odd j with ⟨i, rfl⟩ | hoddj
    · exact ⟨(g : ZMod p) ^ i, by rw [hxj, pow_add]⟩
    · exfalso
      have h' := pm_gi_pow_odd (quartic_apply_generator χ hχ hg) hoddj
      rw [← map_pow, ← hxj] at h'
      rcases h with h | h <;> rcases h' with h' | h' <;> rw [h] at h' <;> revert h' <;> decide
end MellinDuality
