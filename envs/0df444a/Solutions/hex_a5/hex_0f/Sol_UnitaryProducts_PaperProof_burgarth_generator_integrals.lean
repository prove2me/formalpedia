-- Prove2me | solution 1 for UnitaryProducts.PaperProof.burgarth_generator_integrals
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:50:02.458661+00:00
-- url     : https://prove2.me/submissions/1b6a4d11-461c-422d-a001-203f4e2b148e

module
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Definitions.hex_33.hex_37.Def_UnitaryProducts_PaperProof_BurgarthScaling
public import Theorems.hex_d5.hex_0e.Thm_UnitaryProducts_Paper_norm_le_unitSupNorm
public import Theorems.hex_a0.hex_d2.Thm_UnitaryProducts_Paper_rounded_clock_sample_mem
public import Theorems.hex_61.hex_b3.Thm_UnitaryProducts_Paper_rounded_hamiltonian_regulated
public import Theorems.hex_96.hex_ae.Thm_UnitaryProducts_Prose_regulated_of_continuousOn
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
noncomputable section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Real Set Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H : ℝ → 𝕄}
    (hc : ContinuousOn H (Icc (0 : ℝ) 1)) {T : ℕ} (hT : 0 < T) :
    (∫ t in (0 : ℝ)..T, ‖H (t / T)‖) = (T : ℝ) * ∫ s in (0 : ℝ)..1, ‖H s‖ ∧
    (∫ t in (0 : ℝ)..T, ‖H (t / T)‖) ≤ (T : ℝ) * unitSupNorm H ∧
    (∫ t in (0 : ℝ)..T, ‖H ((⌊t + 1 / 2⌋ : ℝ) / T)‖) ≤ (T : ℝ) * unitSupNorm H := by
  have hTr : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hKc : ContinuousOn (fun t ↦ H (t / T)) (Icc (0 : ℝ) T) :=
    hc.comp (continuous_id.div_const (T : ℝ)).continuousOn
      (fun _ ht ↦ ⟨div_nonneg ht.1 hTr.le, (div_le_one hTr).mpr ht.2⟩)
  have hKi := ((Prose.regulated_of_continuousOn hKc).intervalIntegrable_on hTr.le).norm
  have hGi := ((rounded_hamiltonian_regulated H T).intervalIntegrable_on hTr.le).norm
  refine ⟨?_, ?_, ?_⟩
  · simpa only [zero_div, div_self hTr.ne', smul_eq_mul] using
      intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := (T : ℝ))
        (fun s ↦ ‖H s‖) hTr.ne'
  · calc
      _ ≤ ∫ _t in (0 : ℝ)..T, unitSupNorm H :=
        intervalIntegral.integral_mono_on hTr.le hKi intervalIntegrable_const
          (fun _ ht ↦ norm_le_unitSupNorm hc
            ⟨div_nonneg ht.1 hTr.le, (div_le_one hTr).mpr ht.2⟩)
      _ = _ := by simp
  · calc
      _ ≤ ∫ _t in (0 : ℝ)..T, unitSupNorm H :=
        intervalIntegral.integral_mono_on hTr.le hGi intervalIntegrable_const
          (fun _ ht ↦ norm_le_unitSupNorm hc (rounded_clock_sample_mem ht))
      _ = _ := by simp
end UnitaryProducts.PaperProof
