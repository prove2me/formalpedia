-- Prove2me | solution 1 for Young.eLpNorm_convolution_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:39:44.539365+00:00
-- url     : https://prove2.me/submissions/e91ffecc-254c-4919-a032-6524393ea205

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.

Young's convolution inequality, in the forms used in this repository.

The proof is the Carleson project's (`Young/Carleson/`, copied verbatim apart from the module
prefix; Apache 2.0, © the Carleson project authors). This file restates it for scalar-valued
functions and proves the discrete case on a countable discrete group with counting measure
(for instance `ℤ` or `ZMod q`), where convolution is the sum `∑ y, f y * g (x - y)`.
-/
import Definitions.hex_39.hex_02.Def_Young_Carleson_Data_ENNReal
import Definitions.hex_01.hex_e8.Def_Young_Carleson_ENorm
import Definitions.hex_bd.hex_83.Def_Young_Carleson_MeasureTheory_Integral_Periodic
import Definitions.hex_f0.hex_9d.Def_Young_Carleson_MeasureTheory_Measure_Haar_Unique
import Definitions.hex_e8.hex_98.Def_Young_Carleson_Misc
import Definitions.hex_ad.hex_fe.Def_Young_Convolution
import Theorems.hex_44.hex_f6.Thm_ENNReal_eLpNorm_convolution_le_of_norm_le_mul_prime
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Analysis.Fourier.AddCircle

open MeasureTheory ENNReal
open scoped Convolution

namespace Young

variable {𝕜 : Type*} [RCLike 𝕜]
  {G : Type*} [MeasurableSpace G] [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
  {μ : Measure G} [μ.IsAddHaarMeasure] [μ.IsAddRightInvariant]









end Young



open MeasureTheory ENNReal
open scoped Convolution
open Young
variable {𝕜 : Type*} [RCLike 𝕜]
  {G : Type*} [MeasurableSpace G] [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
  {μ : Measure G} [μ.IsAddHaarMeasure] [μ.IsAddRightInvariant]

/-- **Young's convolution inequality** for scalar-valued functions on a locally compact,
second countable group with a (right-invariant) Haar measure: if `1 ≤ p, q, r` and
`1/p + 1/q = 1/r + 1`, then `‖f ⋆ g‖_r ≤ ‖f‖_p ‖g‖_q`. -/
theorem solution {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + q⁻¹ = r⁻¹ + 1) {f g : G → 𝕜} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm (f ⋆[ContinuousLinearMap.mul 𝕜 𝕜, μ] g) r μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  have h := ENNReal.eLpNorm_convolution_le_of_norm_le_mul_prime (ContinuousLinearMap.mul 𝕜 𝕜)
    (μ := μ) hp hq hr hpqr hf hg 1 (fun x y => by simp)
  simpa using h
