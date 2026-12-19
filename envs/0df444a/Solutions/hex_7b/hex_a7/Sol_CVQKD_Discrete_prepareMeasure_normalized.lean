-- Prove2me | solution 1 for CVQKD.Discrete.prepareMeasure_normalized
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:44:17.831997+00:00
-- url     : https://prove2.me/submissions/ca5a222b-f6eb-4a8b-92c0-b2923fc5a67d

import Definitions.hex_d0.hex_f5.Def_CVQKD_Channels_Normal
import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_fb.hex_33.Def_CVQKD_Discrete_Protocol_Attack
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_27.hex_b5.Def_CVQKD_Discrete_Protocol_Density
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_6f.hex_20.Def_CVQKD_Energy_OpticalDensity
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_4b.hex_d4.Def_CVQKD_Heterodyne_Resolution
import Definitions.hex_42.hex_ba.Def_CVQKD_Parallel_SourceReplacement_Law
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_e9.hex_54.Thm_CVQKD_Energy_integral_opticalDensity_trace

noncomputable section

section
/-! Literal counting on discrete words and volume on Bob's complex record. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}

open CVQKD.TraceClass.HermitianTC CVQKD.Energy TopologicalSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (C : Constellation m) (N : BlockChannel n E)

variable [SeparableSpace E]

private theorem word_mass (r : Words n m) :
    (∫ y, realTrace (prepareMeasure C N r y)) = wordProb C r := by
  let e := conjugationIsometry n
  let ρ := N.hermitian (rankOneHermitian (opticalCoherent (sent C r)))
  have ht := integral_opticalDensity_trace (show Positive ρ from
    N.hermitian_positive (rankOneHermitian_positive _))
  rw [opticalMeasure, Fintype.card_fin, integral_smul_measure, ENNReal.toReal_ofReal
    (by positivity), smul_eq_mul] at ht
  have he := e.measurePreserving.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun z => realTrace (opticalDensity ρ z))
  change (∫ y, realTrace ((Real.pi ^ n)⁻¹ • (wordProb C r • opticalDensity ρ (e y)))) = _
  simp only [map_smul, smul_eq_mul, integral_const_mul]
  rw [he, mul_left_comm, ht]
  simp [ρ, opticalCoherent_norm]
end CVQKD.Discrete
end

/-! Literal counting on discrete words and volume on Bob's complex record. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}
open CVQKD.TraceClass.HermitianTC CVQKD.Energy TopologicalSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (C : Constellation m) (N : BlockChannel n E)
variable [SeparableSpace E]

theorem solution :
    (∑ r, ∫ y, realTrace (prepareMeasure C N r y)) = 1 := by
  simp_rw [word_mass]
  exact wordProb_total C n
