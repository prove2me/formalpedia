-- Prove2me | solution 1 for Auto.D3_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:23:42.38059+00:00
-- url     : https://prove2.me/submissions/05a80171-f2d8-47df-aeca-3cd3f41d29ce

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_b1.hex_50.Thm_Auto_D3_eq

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
namespace Auto
theorem _root_.solution {h t₁ t₂ t₃ ε₁ ε₂ ε₃ : ℝ} (hh : 0 < h)
    (h12 : 2 * h ≤ t₂ - t₁) (h23 : 2 * h ≤ t₃ - t₂)
    (he₁ : |ε₁| ≤ h ^ 2) (he₂ : |ε₂| ≤ h ^ 2) (he₃ : |ε₃| ≤ h ^ 2) :
    2 * h ^ 2 * (t₃ - t₁) ≤ D3 t₁ t₂ t₃ ε₁ ε₂ ε₃ := by
  rw [D3_eq]
  obtain ⟨he₁a, he₁b⟩ := abs_le.mp he₁
  obtain ⟨he₂a, he₂b⟩ := abs_le.mp he₂
  obtain ⟨he₃a, he₃b⟩ := abs_le.mp he₃
  have hd₁ : 0 < t₂ - t₁ := by nlinarith
  have hd₂ : 0 < t₃ - t₂ := by nlinarith
  have hsum : t₃ - t₁ = (t₂ - t₁) + (t₃ - t₂) := by ring
  have hprod : 4 * h ^ 2 ≤ (t₂ - t₁) * (t₃ - t₂) := by nlinarith
  nlinarith [hprod, hd₁, hd₂, sq_nonneg h]
end Auto
