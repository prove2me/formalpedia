-- Prove2me | solution 1 for CVQKD.Discrete.tilted_synthesis
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:47:46.421031+00:00
-- url     : https://prove2.me/submissions/70acba07-fd4b-4e99-9f35-5db0fb02bdd3

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_4a.hex_9d.Def_CVQKD_Discrete_Radial_Duplicates
import Definitions.hex_7a.hex_b2.Def_CVQKD_Discrete_Radial_Lift
import Definitions.hex_36.hex_8a.Def_CVQKD_Discrete_Radial_Shift
import Definitions.hex_ac.hex_86.Def_CVQKD_Discrete_Radial_Units
import Definitions.hex_4b.hex_42.Def_CVQKD_Discrete_Recovery_Field
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_6e.hex_ce.Def_CVQKD_Discrete_Synthesis_Family
import Definitions.hex_c8.hex_a2.Def_CVQKD_Discrete_Synthesis_Integrate
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_a6.hex_9a.Thm_CVQKD_Discrete_eveBra_fiber
import Theorems.hex_1f.hex_11.Thm_CVQKD_Discrete_integrable_tiltedMass
import Theorems.hex_ca.hex_ec.Thm_CVQKD_Discrete_pairShift_isometry
import Theorems.hex_53.hex_f5.Thm_CVQKD_Discrete_row_synthesis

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
variable {K q : ℕ}

theorem solution (hn : 0 < n) {s h a : ℝ} (hs : 0 ≤ s) (ha : a^2 ≤ h)
    (x : Fin K × Fin q → Joint n (CanonicalCopy n)) :
    twoModeForm s h a (∑ i, copyUnit n i.1 i.2 (x i)) ≤
      q * ∑ i, twoModeForm s h a (x i) := by
  let ψ := ∑ i, copyUnit n i.1 i.2 (x i)
  have he (z : Outcome n × Outcome n) : tiltedMass s h a ψ z ≤
      (q:ℝ) * ∑ i, tiltedMass s h a (x i) z := by
    have hu := row_synthesis _ (pairShift_isometry hn) (fun i => recordVector (x i) z)
    have hv : recordVector ψ z =
        ∑ i, matrixUnit (pairShift n) i.1 i.2 (recordVector (x i) z) := by
      simp only [ψ,recordVector,copyUnit,map_sum,eveBra_fiber]
    unfold tiltedMass
    rw [hv,← Finset.mul_sum,mul_left_comm (q:ℝ)]
    exact mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le
  have hi := fun i => integrable_tiltedMass hs ha (x i)
  have hu := integral_mono (integrable_tiltedMass hs ha ψ)
    ((integrable_finsetSum _ (fun i _ => hi i)).const_mul (q:ℝ)) he
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)] at hu
  unfold twoModeForm
  rw [← Finset.mul_sum,mul_left_comm (q:ℝ)]
  exact mul_le_mul_of_nonneg_left hu (by positivity)
