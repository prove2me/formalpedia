-- Prove2me | solution 1 for CVQKD.Discrete.readout_form
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:01:37.1898+00:00
-- url     : https://prove2.me/submissions/f79e8e26-6160-4005-9bb5-460193144a1c

import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_02.hex_b6.Def_CVQKD_Discrete_Protocol_Attenuation
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_27.hex_b5.Def_CVQKD_Discrete_Protocol_Density
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_4b.hex_42.Def_CVQKD_Discrete_Recovery_Field
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_ba.hex_c8.Def_CVQKD_Discrete_Recovery_Integrated
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_94.hex_e0.Def_CVQKD_Energy_PhotonTruncation
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_c9.hex_4d.Def_CVQKD_TraceClass_TraceNormSandwichContinuity
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_e6.hex_17.Thm_CVQKD_Discrete_closed_integrated_branch
import Theorems.hex_ef.hex_1b.Thm_CVQKD_Discrete_measurable_read_norm
import Theorems.hex_c8.hex_bd.Thm_CVQKD_Discrete_upperDensity_integral

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}
open CVQKD.Energy CVQKD.TraceClass.HermitianTC TopologicalSpace
variable {l K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)

theorem solution {s : ℝ} (hs : 0 ≤ s) (ha : T.a^2 ≤ T.h)
    (hL : T.DiskBound s L) (ψ : Joint n E) :
    (∫⁻ z, ENNReal.ofReal (‖readout T L z ψ‖^2) ∂sampleMeasure n m) ≤
      ENNReal.ofReal (Real.exp (T.exponent s) * twoModeForm s T.h T.a ψ) := by
  have he (y : Outcome n) : (∑ r : Words n m, ENNReal.ofReal (‖readout T L (y,r) ψ‖^2)) =
      branchDensity T L 1 ψ (ContinuousLinearMap.id ℂ E) y := by
    apply Finset.sum_congr rfl
    intro r _
    by_cases h : y ∈ T.accepted r <;>
      simp [readout,h,sampleVector,unrotated_action,mass]
  have hi := closed_integrated_branch T hs ha L hL 1 ψ (ContinuousLinearMap.id ℂ E)
  rw [upperDensity_integral hs ha] at hi
  rw [sampleMeasure,lintegral_smul_measure,smul_eq_mul,
    lintegral_prod _ (measurable_read_norm T L ψ).aemeasurable]
  simp_rw [lintegral_count,tsum_fintype,he]
  refine (mul_le_mul_right hi _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (by positivity)]
  unfold twoModeForm
  rw [two_mul,pow_add]
  congr 1
  ring
