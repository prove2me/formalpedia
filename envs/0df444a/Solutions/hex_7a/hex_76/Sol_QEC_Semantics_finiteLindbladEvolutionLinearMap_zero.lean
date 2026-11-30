-- Prove2me | solution 1 for QEC.Semantics.finiteLindbladEvolutionLinearMap_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:23:27.391032+00:00
-- url     : https://prove2.me/submissions/779490e2-aa90-4866-ba9d-70dbe3de7bdb

import Definitions.hex_56.hex_22.Def_QEC_Semantics_Channels_TraceNorm
import Definitions.hex_67.hex_d7.Def_QEC_Semantics_Channels_Kraus
import Definitions.hex_20.hex_30.Def_QEC_Semantics_Dynamics_LieTrotter
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Definitions.hex_1f.hex_90.Def_QEC_Semantics_Dynamics_Lindblad

set_option autoImplicit false
universe u v
open QEC QEC.Semantics
open scoped BigOperators ComplexOrder
noncomputable section
variable {H : Type u} {ι : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace Complex H] [FiniteQuantumSystem H]
attribute [local instance] QEC.Semantics.finiteQuantumSystemComplete
namespace QEC.Semantics
theorem _root_.solution [Fintype ι]
    (hamiltonian : Operator H) (J : ι → Operator H) :
    finiteLindbladEvolutionLinearMap hamiltonian J 0 = LinearMap.id := by
  unfold finiteLindbladEvolutionLinearMap
  change asOperatorSuperoperator
    (finiteLindbladEvolutionContinuous hamiltonian J (0 : Complex)) = LinearMap.id
  rw [finiteLindbladEvolutionContinuous_zero, asOperatorSuperoperator_one]
end QEC.Semantics
