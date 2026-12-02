-- Prove2me | solution 1 for UnitaryProducts.Paper.rounded_duhamel_quarter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:39:46.612421+00:00
-- url     : https://prove2.me/submissions/39073e9e-5c0e-4b78-b23f-8db067f33766

module
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Theorems.hex_9a.hex_55.Thm_UnitaryProducts_Paper_UnitStepsProse_rounded_evolution_unit_steps
public import Theorems.hex_92.hex_b4.Thm_UnitaryProducts_Paper_rescaled_evolution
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
theorem _root_.solution {H Hd U V : ℝ → 𝕄} {N : ℕ} {h : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ h)
    (hU : IsEvolution (fun t ↦ H (t / N)) U 0 N)
    (hV : IsEvolution (fun t ↦ H ((⌊t + 1 / 2⌋ : ℝ) / N)) V 0 N) :
    ‖V N - U N‖ ≤ h / 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hh := (norm_nonneg _).trans (hbd 0 ⟨le_rfl, zero_le_one⟩)
    simpa [hU.2.1, hV.2.1] using div_nonneg hh (by norm_num : (0 : ℝ) ≤ 4)
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖H x - H s‖ ≤ h * |x - s| :=
    fun x hx s hs ↦ UnitaryProducts.norm_sub_le_of_derivWithin_le hd hbd s hs x hx
  have hu' : IsEvolution (fun s ↦ (N : ℝ) • H s) (fun s ↦ U (N * s)) 0 1 := by
    simpa only [div_self hn.ne', div_one] using rescaled_evolution hU hn
  have hv : IsEvolution (fun t ↦ H (sample N (t / N))) V 0 N := by
    simpa only [sample, clock, mul_div_cancel₀ _ hn.ne'] using hV
  have hv' : IsEvolution (fun s ↦ (N : ℝ) • H (sample N s))
      (fun s ↦ V (N * s)) 0 1 := by
    simpa only [div_self hn.ne', div_one] using
      rescaled_evolution (H := fun s ↦ H (sample N s)) hv hn
  simpa only [mul_one] using rounded_evolution_unit_steps hL hu' hv'
end UnitaryProducts.Paper
