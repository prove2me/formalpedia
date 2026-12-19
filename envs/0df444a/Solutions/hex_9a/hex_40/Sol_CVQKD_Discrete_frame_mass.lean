-- Prove2me | solution 1 for CVQKD.Discrete.frame_mass
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:25:52.680217+00:00
-- url     : https://prove2.me/submissions/dcc93068-73ed-4c13-8d34-e16667a4e7c8

import Definitions.hex_e3.hex_c8.Def_CVQKD_Discrete_Assembly_Emission
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Theorems.hex_df.hex_27.Thm_CVQKD_Discrete_hs_flip
import Theorems.hex_61.hex_b2.Thm_CVQKD_Discrete_rotated_frame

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

theorem solution (d : HilbertBasis I ℂ (Space (Fin n))) (L : Levels m →L[ℂ] Levels m)
    (U : Space (Fin n) ≃ₗᵢ[ℂ] Space (Fin n)) (A : Space (Fin n) →L[ℂ] H) :
    (∑ r : Words n m, mass (A (star (U (aliceSample L r))))) ≤
      ENNReal.ofReal ((‖L‖^2)^n) * ∑' i, mass (A (d i)) := by
  let b := chosenBasis H
  let v (r : Words n m) := A (star (U (aliceSample L r)))
  have he (r : Words n m) : mass (v r) =
      ∑' k, ENNReal.ofReal (‖inner ℂ (v r) (b k)‖^2) := by
    rw [mass,hilbertBasis_norm_sq_ofReal b]
    exact tsum_congr fun k => by rw [norm_inner_symm]
  change ∑ r, mass (v r) ≤ _ * ∑' i, ENNReal.ofReal (‖A (d i)‖^2)
  rw [← tsum_fintype (L := SummationFilter.unconditional _),hs_flip b d A,← ENNReal.tsum_mul_left]
  simp_rw [he]
  rw [ENNReal.tsum_comm]
  apply ENNReal.tsum_le_tsum
  intro k
  rw [tsum_fintype,← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (rotated_frame L U A (b k))
