-- Prove2me | solution 1 for Auto.lintegral_enorm_Kker_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:58:34.4032+00:00
-- url     : https://prove2.me/submissions/31a8a265-e630-43d0-8c0f-b99943ebe297

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_8a.hex_ab.Thm_Auto_Kker_eq_tsum_psiPer
public import Theorems.hex_8f.hex_88.Thm_Auto_lintegral_periodization_le
public import Theorems.hex_14.hex_31.Thm_Auto_lintegral_enorm_psiPer_eq

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory Set
open scoped ContDiff
namespace Auto
theorem _root_.solution (s : ℕ) :
    ∫⁻ θ in Set.Ioc (0:ℝ) 1, ‖Kker s θ‖ₑ ≤ ∫⁻ y, ‖psiPer 0 y‖ₑ := by
  have hcongr : ∀ θ : ℝ, ‖Kker s θ‖ₑ = ‖∑' n : ℤ, psiPer s (θ + n)‖ₑ := by
    intro θ
    rw [Kker_eq_tsum_psiPer]
  rw [lintegral_congr hcongr, ← lintegral_enorm_psiPer_eq s]
  exact lintegral_periodization_le (SchwartzMap.continuous (psiPer s)).measurable
end Auto
