-- Prove2me | solution 1 for CVQKD.Discrete.coherent_test
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:24:59.014212+00:00
-- url     : https://prove2.me/submissions/2e5dcf4f-635a-4be9-8ab6-0115b0b6a1e9

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_19.hex_0c.Def_CVQKD_Discrete_Gaussian_Recovered
import Definitions.hex_fe.hex_6b.Def_CVQKD_Discrete_Moment_Spectra
import Definitions.hex_2b.hex_73.Def_CVQKD_Discrete_Moment_Values
import Theorems.hex_d5.hex_b9.Thm_CVQKD_Discrete_coherent_smul
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

theorem solution {b : X → ℂ} {v : X → H} (hb : MemLp b 2 μ) (hv : MemLp v 2 μ)
    (R : H →L[ℂ] G) {c : ℝ} (hc : (∫ x, ‖b x‖^2 ∂μ) ≤ c) :
    ‖R (∫ x, b x • v x ∂μ)‖^2 ≤ c * ∫ x, ‖R (v x)‖^2 ∂μ := by
  rw [← R.integral_comp_comm (coherent_smul hb hv).1]
  simp only [map_smul]
  have hi : MemLp (fun x => R (v x)) 2 μ := R.comp_memLp' hv
  exact (coherent_smul hb hi).2.trans
    (mul_le_mul_of_nonneg_right hc (integral_nonneg (fun _ => sq_nonneg _)))
