-- Prove2me | solution 1 for HaarUnitaryCLM.continuous_unitaryConj_tensor_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:56:06.694976+00:00
-- url     : https://prove2.me/submissions/ba04d482-0d3a-4f50-b671-d8473cff865b

import Mathlib.Algebra.Central.Basic
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Star.Unitary
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Definitions.hex_d4.hex_ed.Def_Quantum_TraceInequality_GeneralizedPerspectiveFunction_IntegralJensen
import Definitions.hex_23.hex_5d.Def_Quantum_TraceInequality_LiebAndo_PositiveDefiniteGeometry
import Definitions.hex_b7.hex_8d.Def_Quantum_QuantumEntropy_HaarUnitaryMeasureCore
import Theorems.hex_7f.hex_73.Thm_HaarUnitaryCLM_continuous_tensorMap_right

set_option autoImplicit true
open QuantumState QuantumChannel TensorCFC
open MeasureTheory MeasureTheory.Measure
open GeneralizedPerspectiveFunction
open scoped ComplexOrder TensorProduct
open HaarUnitaryCLM
universe u
variable {ℋ₁ : Type u} {ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂]
variable [Nontrivial ℋ₁] [Nontrivial ℋ₂]
omit [Nontrivial ℋ₁] [Nontrivial ℋ₂]
namespace HaarUnitaryCLM
theorem _root_.solution
    (X : B (ℋ₁ ⊗[ℂ] ℋ₂)) :
    Continuous (fun u : unitary (B ℋ₂) =>
      tensorMap (1 : B ℋ₁) (u : B ℋ₂) * X *
        tensorMap (1 : B ℋ₁) (star (u : B ℋ₂))) := by
  have hleft : Continuous (fun u : unitary (B ℋ₂) =>
      tensorMap (1 : B ℋ₁) (u : B ℋ₂)) :=
    (continuous_tensorMap_right (1 : B ℋ₁)).comp continuous_subtype_val
  have hright : Continuous (fun u : unitary (B ℋ₂) =>
      tensorMap (1 : B ℋ₁) (star (u : B ℋ₂))) :=
    (continuous_tensorMap_right (1 : B ℋ₁)).comp
      (continuous_star.comp continuous_subtype_val)
  exact (hleft.mul continuous_const).mul hright
end HaarUnitaryCLM
