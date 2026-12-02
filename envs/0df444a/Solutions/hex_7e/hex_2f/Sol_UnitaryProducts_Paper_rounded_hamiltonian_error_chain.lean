-- Prove2me | solution 1 for UnitaryProducts.Paper.rounded_hamiltonian_error_chain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:54:41.862503+00:00
-- url     : https://prove2.me/submissions/a98bd3f1-953e-44ca-a98c-0c9df6c5df0a

module
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Theorems.hex_21.hex_09.Thm_UnitaryProducts_Paper_rounded_clock_error_and_tie
public import Theorems.hex_a0.hex_d2.Thm_UnitaryProducts_Paper_rounded_clock_sample_mem
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_f7.hex_5c.Thm_UnitaryProducts_norm_sub_le_of_derivWithin_le
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Set MeasureTheory Real
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
open UnitStepsProse
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution {H Hd : ℝ → 𝕄} {N : ℕ}
    {h : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ h) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) N) :
    ‖H ((⌊t + 1 / 2⌋ : ℝ) / N) - H (t / N)‖ ≤
        h * |t - (⌊t + 1 / 2⌋ : ℝ)| / N ∧
      h * |t - (⌊t + 1 / 2⌋ : ℝ)| / N ≤ h / (2 * N) := by
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hh : 0 ≤ h := (norm_nonneg _).trans (hbd 0 ⟨le_rfl, zero_le_one⟩)
  have ht' : t / N ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 hn, div_le_one_of_le₀ ht.2 hn⟩
  constructor
  · have hb := UnitaryProducts.norm_sub_le_of_derivWithin_le hd hbd
      _ ht' _ (rounded_clock_sample_mem (N := N) ht)
    rwa [← sub_div, abs_div, abs_of_nonneg hn, abs_sub_comm, ← mul_div_assoc] at hb
  · calc h * |t - (⌊t + 1 / 2⌋ : ℝ)| / N ≤ h * (1 / 2) / N :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (by simpa only [abs_sub_comm] using (rounded_clock_error_and_tie t).1) hh) hn
      _ = h / (2 * N) := by ring
end UnitaryProducts.Paper
