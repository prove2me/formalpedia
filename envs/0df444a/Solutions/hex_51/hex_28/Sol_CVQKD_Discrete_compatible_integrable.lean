-- Prove2me | solution 1 for CVQKD.Discrete.compatible_integrable
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:28:05.473487+00:00
-- url     : https://prove2.me/submissions/efdc4ce1-1a89-4373-a439-cf5db8a2b0fd

import Definitions.hex_a4.hex_e9.Def_CVQKD_Discrete_Projection_Cap
import Definitions.hex_6d.hex_f6.Def_CVQKD_Discrete_Projection_Pair
import Definitions.hex_44.hex_7a.Def_CVQKD_Discrete_Projection_Shrink
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Theorems.hex_d2.hex_e2.Thm_CVQKD_Discrete_Compatible_mass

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
open CVQKD.Energy
variable {x y d : X → HermitianTC H}

theorem solution (hx : Integrable x μ) (hd : Integrable d μ)
    (hy : AEStronglyMeasurable y μ) (h : ∀ z, Compatible (x z) (y z) (d z)) :
    Integrable y μ := by
  refine integrable_of_positive_trace hy (Eventually.of_forall fun z => (h z).right) ?_
  have h1 := (traceCLM.integrable_comp hx).const_mul (2:ℝ)
  have h2 := (traceCLM.integrable_comp hd).const_mul (2:ℝ)
  refine (h1.add h2).mono' (traceCLM.continuous.comp_aestronglyMeasurable hy) ?_
  filter_upwards with z
  change ‖realTrace (y z)‖ ≤ 2 * realTrace (x z) + 2 * realTrace (d z)
  rw [Real.norm_of_nonneg (h z).right.trace_nonneg]
  exact (h z).mass
