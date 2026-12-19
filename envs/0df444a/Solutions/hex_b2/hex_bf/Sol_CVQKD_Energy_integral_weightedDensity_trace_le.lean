-- Prove2me | solution 1 for CVQKD.Energy.integral_weightedDensity_trace_le
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:41.983011+00:00
-- url     : https://prove2.me/submissions/f5da3e95-1b88-402f-9c0d-bfde624228ad

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_09.hex_72.Def_CVQKD_Energy_Definitions_GaussExt
import Definitions.hex_6f.hex_20.Def_CVQKD_Energy_OpticalDensity
import Definitions.hex_f3.hex_1e.Def_CVQKD_Energy_OpticalDensity_GaussExt
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_4b.hex_d4.Def_CVQKD_Heterodyne_Resolution
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Theorems.hex_aa.hex_70.Thm_CVQKD_Energy_integrable_opticalDensity_volume
import Theorems.hex_07.hex_5e.Thm_CVQKD_Energy_integrable_weightedDensity
import Theorems.hex_e9.hex_54.Thm_CVQKD_Energy_integral_opticalDensity_trace

noncomputable section

/-! Generic finite-mode optical output fields, with arbitrary separable Eve.
The actual optical bra and its full retained resolution are reused. Weighted
fields use ordinary volume and the fixed coefficient from Energy.Definitions. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {M E : Type*} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [SeparableSpace E]

theorem solution {a : Amplitudes M → ℝ} (ha : Measurable a)
    (hb : ∀ α, 0 ≤ a α ∧ a α ≤ 1)
    {ρ : HermitianTC (EveSpace (Occupation M) E)} (hρ : Positive ρ) :
    (∫ α, realTrace (weightedDensity M a ρ α)) ≤ realTrace ρ := by
  have hu := integral_opticalDensity_trace hρ
  rw [opticalMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hu
  rw [← hu, ← integral_const_mul]
  apply integral_mono
    ((traceCLM (H := E)).integrable_comp (integrable_weightedDensity ha hb ρ))
    (((traceCLM (H := E)).integrable_comp (integrable_opticalDensity_volume ρ)).const_mul _)
  intro α
  change realTrace ((a α * (Real.pi ^ Fintype.card M)⁻¹) • opticalDensity ρ α) ≤ _
  rw [map_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (by simpa using (mul_le_mul_of_nonneg_right (hb α).2
      (show 0 ≤ (Real.pi ^ Fintype.card M)⁻¹ from by positivity)))
    (opticalDensity_positive hρ α).trace_nonneg
