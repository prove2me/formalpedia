-- Prove2me | solution 1 for UnitaryProducts.PaperProof.primitive_cell_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:32:39.025453+00:00
-- url     : https://prove2.me/submissions/7736cc2a-c84f-4061-9d16-b847d54ed880

module
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Definitions.hex_33.hex_37.Def_UnitaryProducts_PaperProof_BurgarthScaling
public import Theorems.hex_23.hex_39.Thm_UnitaryProducts_PaperProof_rounded_cell_integral
public import Theorems.hex_61.hex_b3.Thm_UnitaryProducts_Paper_rounded_hamiltonian_regulated
public import Theorems.hex_4d.hex_64.Thm_UnitaryProducts_Prose_quadrature_local_orders
public import Theorems.hex_96.hex_ae.Thm_UnitaryProducts_Prose_regulated_of_continuousOn
public import Theorems.hex_f0.hex_1a.Thm_UnitaryProducts_Regulated_intervalIntegrable_on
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
noncomputable section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Real Set Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H Hd : ℝ → 𝕄} {T j : ℕ} (hT : 0 < T) (hj : j < T)
    {D L : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hD : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ D)
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Hd t - Hd s‖ ≤ L * |t - s|) :
    ‖∫ t in (j : ℝ)..(j + 1 : ℝ), H (t / T) - H ((⌊t + 1 / 2⌋ : ℝ) / T)‖ ≤
      3 * L / (4 * (T : ℝ) ^ 2) := by
  have hTr : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hpath : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖H t - H s‖ ≤ D * |t - s| :=
    fun s hs t ht ↦ norm_sub_le_of_derivWithin_le hd hD s hs t ht
  have hb := (quadrature_local_orders hT hj hd hpath hlip).2
  have hHc : ContinuousOn H (Icc (0 : ℝ) 1) := fun s hs ↦ (hd s hs).continuousWithinAt
  have hKc : ContinuousOn (fun t ↦ H (t / T)) (Icc (0 : ℝ) T) :=
    hHc.comp (continuous_id.div_const (T : ℝ)).continuousOn
      (fun _ ht ↦ ⟨div_nonneg ht.1 hTr.le, (div_le_one hTr).mpr ht.2⟩)
  have hKi : IntervalIntegrable (fun t ↦ H (t / T)) volume j (j + 1) := by
    apply (Prose.regulated_of_continuousOn hKc).intervalIntegrable_on hTr.le |>.mono_set
    rw [uIcc_of_le (by linarith), uIcc_of_le hTr.le]
    exact Icc_subset_Icc (Nat.cast_nonneg j) (by exact_mod_cast hj)
  have hGi : IntervalIntegrable (fun t ↦ H ((⌊t + 1 / 2⌋ : ℝ) / T)) volume j (j + 1) := by
    apply (rounded_hamiltonian_regulated H T).intervalIntegrable_on hTr.le |>.mono_set
    rw [uIcc_of_le (by linarith), uIcc_of_le hTr.le]
    exact Icc_subset_Icc (Nat.cast_nonneg j) (by exact_mod_cast hj)
  rw [intervalIntegral.integral_sub hKi hGi, rounded_cell_integral H hj, norm_sub_rev]
  have hchange := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := 1)
    (fun x ↦ H (x / T)) (j : ℝ)
  simp only [add_zero] at hchange
  rw [hchange] at hb
  exact hb
end UnitaryProducts.PaperProof
