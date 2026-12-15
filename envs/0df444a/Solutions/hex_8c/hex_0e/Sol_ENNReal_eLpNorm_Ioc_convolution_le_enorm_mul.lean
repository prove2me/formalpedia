-- Prove2me | solution 1 for ENNReal.eLpNorm_Ioc_convolution_le_enorm_mul
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:40:50.219761+00:00
-- url     : https://prove2.me/submissions/72e4b39c-96b8-408a-a423-1bf4808f0e53


import Definitions.hex_39.hex_02.Def_Young_Carleson_Data_ENNReal
import Definitions.hex_01.hex_e8.Def_Young_Carleson_ENorm
import Definitions.hex_bd.hex_83.Def_Young_Carleson_MeasureTheory_Integral_Periodic
import Definitions.hex_f0.hex_9d.Def_Young_Carleson_MeasureTheory_Measure_Haar_Unique
import Definitions.hex_e8.hex_98.Def_Young_Carleson_Misc
import Theorems.hex_6b.hex_17.Thm_ENNReal_eLpNorm_Ioc_convolution_le_of_norm_le_mul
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

section

-- Upstreaming status: results seems useful; proofs may need polish
-- Needs dependencies to be upstreamed first.

open NNReal ENNReal MeasureTheory Finset

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

namespace ENNReal



-- Add after `lintegral_prod_norm_pow_le`






end ENNReal


section Convolution

open scoped Convolution

-- Used in the proof of Young's convolution inequality


namespace ENNReal

universe u𝕜 uG uE uE' uF

variable {𝕜 : Type u𝕜} {G : Type uG} [MeasurableSpace G] {μ : Measure G}
  {E : Type uE} {E' : Type uE'} {F : Type uF}

variable [NormedAddCommGroup E] [NormedAddCommGroup E'] [NormedAddCommGroup F]
  {f : G → E} {g : G → E'}

-- Used in the proof of `enorm_convolution_le_eLpNorm_mul_eLpNorm_mul_eLpNorm`


variable [NontriviallyNormedField 𝕜]

variable [NormedSpace 𝕜 E] [NormedSpace 𝕜 E'] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
variable {L : E →L[𝕜] E' →L[𝕜] F}

-- Used to handle trivial case `c ≤ 0` when proving versions of Young's convolution inequality
-- assuming `∀ (x y : G), ‖L (f x) (g y)‖ ≤ c * ‖f x‖ * ‖g y‖)`


-- Auxiliary inequality used to prove inequalities with simpler conditions on f and g.


variable [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [BorelSpace G]
  [μ.IsAddHaarMeasure] [LocallyCompactSpace G] [SecondCountableTopology G]





-- Auxiliary inequality used to prove versions with simpler conditions on `f` and `g`






-- Auxiliary inequality used to prove versions with simpler conditions on `f` and `g`






-- Auxiliary result to prove the following versions with simpler assumptions on `f` and `g`


variable (L)















end ENNReal

end Convolution

end

open NNReal ENNReal MeasureTheory Finset
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
open scoped Convolution
open ENNReal
universe u𝕜 uG uE uE' uF
variable {𝕜 : Type u𝕜} {G : Type uG} [MeasurableSpace G] {μ : Measure G}
  {E : Type uE} {E' : Type uE'} {F : Type uF}
variable [NormedAddCommGroup E] [NormedAddCommGroup E'] [NormedAddCommGroup F]
  {f : G → E} {g : G → E'}
variable [NontriviallyNormedField 𝕜]
variable [NormedSpace 𝕜 E] [NormedSpace 𝕜 E'] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
variable {L : E →L[𝕜] E' →L[𝕜] F}
variable [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [BorelSpace G]
  [μ.IsAddHaarMeasure] [LocallyCompactSpace G] [SecondCountableTopology G]
variable (L)

open Set in
/-- **Young's convolution inequality** on (a, a + T]: the `L^r` seminorm of the convolution
of `T`-periodic functions over (a, a + T] is bounded by `‖L‖ₑ` times the product of
the `L^p` and `L^q` seminorms on that interval, where `1 / p + 1 / q = 1 / r + 1`. -/
theorem solution (a : ℝ) {T : ℝ} [hT : Fact (0 < T)]
    {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (hpqr : p⁻¹ + q⁻¹ = r⁻¹ + 1)
    {f : ℝ → E} {g : ℝ → E'} (hgT : g.Periodic T)
    (hf : AEStronglyMeasurable f) (hg : AEStronglyMeasurable g) :
    eLpNorm (fun x ↦ ∫ y in a..a+T, L (f y) (g (x - y))) r (volume.restrict (Ioc a (a + T))) ≤
    ‖L‖ₑ * eLpNorm f p (volume.restrict (Ioc a (a + T)))
      * eLpNorm g q (volume.restrict (Ioc a (a + T))) := by
  rw [← enorm_norm, Real.enorm_of_nonneg (norm_nonneg L)]
  exact eLpNorm_Ioc_convolution_le_of_norm_le_mul L a hp hq hr hpqr hgT hf hg ‖L‖ <| fun x y ↦
    ((L (f x)).le_opNorm (g y)).trans <| mul_le_mul_of_nonneg_right (L.le_opNorm _) (norm_nonneg _)
