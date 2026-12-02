-- Prove2me | solution 1 for UnitaryProducts.PaperProof.rounded_duhamel_display_chain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:47:49.723192+00:00
-- url     : https://prove2.me/submissions/4879d2aa-0642-4b4b-b5ef-df0f7265f2e8

module
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Definitions.hex_0b.hex_6e.Def_UnitaryProducts_Matrix_ExponentialEigenvectors
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_81.hex_e8.Def_UnitaryProducts_PaperProof_CellEquations
public import Theorems.hex_02.hex_1c.Thm_UnitaryProducts_PaperProof_duhamel_bound
public import Theorems.hex_7c.hex_ce.Thm_UnitaryProducts_Paper_UnitStepsProse_clock_error_integrable
public import Theorems.hex_7e.hex_2f.Thm_UnitaryProducts_Paper_rounded_hamiltonian_error_chain
public import Theorems.hex_d3.hex_e9.Thm_UnitaryProducts_Prose_rounded_clock_mean_quarter
public import Theorems.hex_f0.hex_1a.Thm_UnitaryProducts_Regulated_intervalIntegrable_on
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Complex Real Set MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H Hd U V : ℝ → 𝕄} {T : ℕ}
    (hT : 0 < T) {h : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ h)
    (hKr : IsRegulated (fun t ↦ H (t / T)) 0 T)
    (hGr : IsRegulated (fun t ↦ H ((⌊t + 1 / 2⌋ : ℝ) / T)) 0 T)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T)
    (hV : IsEvolution (fun t ↦ H ((⌊t + 1 / 2⌋ : ℝ) / T)) V 0 T) :
    ‖V T - U T‖ ≤ (∫ t in (0 : ℝ)..T,
      ‖H (t / T) - H ((⌊t + 1 / 2⌋ : ℝ) / T)‖) ∧
    (∫ t in (0 : ℝ)..T, ‖H (t / T) - H ((⌊t + 1 / 2⌋ : ℝ) / T)‖) ≤
      h / T * (∫ t in (0 : ℝ)..T, |t - (⌊t + 1 / 2⌋ : ℝ)|) ∧
    h / T * (∫ t in (0 : ℝ)..T, |t - (⌊t + 1 / 2⌋ : ℝ)|) = h / 4 := by
  have ht : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hi := ((hKr.intervalIntegrable_on ht).sub
    (hGr.intervalIntegrable_on ht)).norm
  have hclock : IntervalIntegrable (fun t : ℝ ↦ |t - (⌊t + 1 / 2⌋ : ℝ)|)
      volume 0 T := by
    simpa only [UnitStepsProse.clock, abs_sub_comm] using
      (UnitStepsProse.clock_error_integrable 0 T)
  refine ⟨duhamel_bound ht hKr hGr hU hV, ?_, ?_⟩
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on ht hi (hclock.const_mul (h / T))
    intro t hmem
    have hpoint := (rounded_hamiltonian_error_chain hd hbd hmem).1
    simpa only [norm_sub_rev, mul_div_right_comm] using hpoint
  · have hmean := Prose.rounded_clock_mean_quarter hT
    calc
      h / T * (∫ t in (0 : ℝ)..T, |t - (⌊t + 1 / 2⌋ : ℝ)|) =
          h * ((∫ t in (0 : ℝ)..T, |t - (⌊t + 1 / 2⌋ : ℝ)|) / T) := by ring
      _ = h / 4 := by rw [hmean]; ring
end UnitaryProducts.PaperProof
