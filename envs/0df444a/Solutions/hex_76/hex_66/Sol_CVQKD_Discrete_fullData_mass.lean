-- Prove2me | solution 1 for CVQKD.Discrete.fullData_mass
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:14:35.034825+00:00
-- url     : https://prove2.me/submissions/19af6f04-4fb3-4473-aa3f-394b8aa52cee

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_d9.hex_59.Def_CVQKD_Discrete_Matching_FullData
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_ee.hex_2c.Def_CVQKD_Discrete_Protocol_Cutoff
import Definitions.hex_27.hex_b5.Def_CVQKD_Discrete_Protocol_Density
import Definitions.hex_91.hex_7b.Def_CVQKD_Discrete_Protocol_JointFilter
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_4c.hex_82.Def_CVQKD_Discrete_Protocol_Security
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_12.hex_5b.Thm_CVQKD_Discrete_integrable_fullData
import Theorems.hex_7b.hex_a7.Thm_CVQKD_Discrete_prepareMeasure_normalized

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
variable {K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (C : Constellation m) (M : Mixing m) (N : BlockChannel n E)
variable [SeparableSpace E]

theorem solution :
    (∫ z, realTrace (fullData C N z) ∂sampleMeasure n m) = 1 := by
  rw [sample_integral (fun z => realTrace (fullData C N z))
    (traceCLM.integrable_comp (integrable_fullData C N))]
  refine Eq.trans ?_ (prepareMeasure_normalized C N)
  apply Finset.sum_congr rfl
  intro r _
  apply integral_congr_ae
  filter_upwards with y
  rw [fullData,map_smul,smul_eq_mul,inv_mul_cancel_left₀ (by positivity)]
