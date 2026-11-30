-- Prove2me | solution 1 for QEC.Semantics.CompletelyPositive.intervalIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T12:03:46.283414+00:00
-- url     : https://prove2.me/submissions/3f452d05-1c43-4f67-9967-b046196b89a6

import Definitions.hex_56.hex_22.Def_QEC_Semantics_Channels_TraceNorm
import Definitions.hex_67.hex_d7.Def_QEC_Semantics_Channels_Kraus
import Definitions.hex_20.hex_30.Def_QEC_Semantics_Dynamics_LieTrotter
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Definitions.hex_1f.hex_90.Def_QEC_Semantics_Dynamics_Lindblad
import Theorems.hex_a1.hex_d1.Thm_QEC_Semantics_intervalIntegral_comp_comm
import Theorems.hex_95.hex_32.Thm_QEC_Semantics_intervalIntegral_preserves_adjoint_blocks
import Theorems.hex_9b.hex_1a.Thm_QEC_Semantics_QuantumChannel_comp_apply
import Theorems.hex_e5.hex_80.Thm_QEC_Semantics_QuantumChannel_id_apply
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
import Theorems.hex_2c.hex_4a.Thm_QEC_Semantics_traceNorm_neg
attribute [local simp] QEC.Semantics.QuantumChannel.comp_apply
attribute [local simp] QEC.Semantics.QuantumChannel.id_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Semantics.traceNorm_neg



set_option autoImplicit false
universe u v
open QEC QEC.Semantics
open scoped BigOperators ComplexOrder
noncomputable section
variable {H : Type u} {ι : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace Complex H] [FiniteQuantumSystem H]
attribute [local instance] QEC.Semantics.finiteQuantumSystemComplete
open QEC.Semantics.CompletelyPositive
set_option maxHeartbeats 800000
namespace QEC.Semantics.CompletelyPositive
theorem _root_.solution
    (f : Real → ContinuousSuperoperator H) (a b : Real) (hab : a ≤ b)
    (hf : IntervalIntegrable f MeasureTheory.volume a b)
    (hcp : ∀ s ∈ Set.Icc a b,
      CompletelyPositive (asOperatorSuperoperator (f s))) :
    CompletelyPositive (asOperatorSuperoperator (∫ s in a..b, f s)) := by
  intro n M hM
  constructor
  · intro i j
    exact intervalIntegral_preserves_adjoint_blocks f a b hf hab (M i j) (M j i)
      (fun s hs => (hcp s hs n M hM).1 i j)
  · intro x
    let q := completelyPositiveQuadraticFunctional n M x
    have hnonneg : 0 ≤ ∫ s in a..b, q (f s) :=
      intervalIntegral.integral_nonneg hab fun s hs => by
        simpa [q, completelyPositiveQuadraticFunctional_apply, OperatorMatrix.map] using
          (hcp s hs n M hM).2 x
    rw [intervalIntegral_comp_comm q f a b hf] at hnonneg
    simpa [q, completelyPositiveQuadraticFunctional_apply, OperatorMatrix.map] using hnonneg
end QEC.Semantics.CompletelyPositive
