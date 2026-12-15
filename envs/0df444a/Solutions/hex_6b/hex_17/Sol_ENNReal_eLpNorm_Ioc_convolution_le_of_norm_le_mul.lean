-- Prove2me | solution 1 for ENNReal.eLpNorm_Ioc_convolution_le_of_norm_le_mul
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:39:43.990947+00:00
-- url     : https://prove2.me/submissions/c41b71ab-82c0-473b-ad18-b823af241d66


import Definitions.hex_39.hex_02.Def_Young_Carleson_Data_ENNReal
import Definitions.hex_01.hex_e8.Def_Young_Carleson_ENorm
import Definitions.hex_bd.hex_83.Def_Young_Carleson_MeasureTheory_Integral_Periodic
import Definitions.hex_f0.hex_9d.Def_Young_Carleson_MeasureTheory_Measure_Haar_Unique
import Definitions.hex_e8.hex_98.Def_Young_Carleson_Misc
import Theorems.hex_9d.hex_27.Thm_AddCircle_eLpNorm_liftIoc_prime
import Theorems.hex_c6.hex_39.Thm_AddCircle_liftIoc_convolution_liftIoc
import Theorems.hex_44.hex_f6.Thm_ENNReal_eLpNorm_convolution_le_of_norm_le_mul_prime
import Theorems.hex_bb.hex_e3.Thm_MeasureTheory_AEStronglyMeasurable_liftIoc
import Theorems.hex_9c.hex_1b.Thm_MeasureTheory_quasiMeasurePreserving_coe_addCircle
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
attribute [fun_prop] MeasureTheory.AEStronglyMeasurable.liftIoc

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









open Set AddCircle in
lemma eLpNorm_Ioc_convolution_le_of_norm_le_mul_aux (a : ℝ) {T : ℝ} [hT : Fact (0 < T)]
    {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (hpqr : p⁻¹ + q⁻¹ = r⁻¹ + 1)
    {f : ℝ → E} {g : ℝ → E'} (hfT : f.Periodic T) (hgT : g.Periodic T)
    (hf : AEStronglyMeasurable f) (hg : AEStronglyMeasurable g)
    (c : ℝ) (hL : ∀ (x y : ℝ), ‖L (f x) (g y)‖ ≤ c * ‖f x‖ * ‖g y‖) :
    eLpNorm (fun x ↦ ∫ y in a..a+T, L (f y) (g (x - y))) r (volume.restrict (Ioc a (a + T))) ≤
    .ofReal c * eLpNorm f p (volume.restrict (Ioc a (a + T))) *
      eLpNorm g q (volume.restrict (Ioc a (a + T))) :=
  calc
    _ = eLpNorm (liftIoc T a fun x ↦ ∫ (y : ℝ) in a..a + T, (L (f y)) (g (x - y))) r := by
      rw [← eLpNorm_liftIoc_prime T a]
      · apply AEStronglyMeasurable.sub
        · apply AEStronglyMeasurable.integral_prod_right' (f := fun z ↦ L (f z.2) (g (z.1 - z.2)))
          apply L.aestronglyMeasurable_comp₂ hf.restrict.comp_snd
          exact hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub _ _)
        · have empty_interval := Set.Ioc_eq_empty_of_le ((le_add_iff_nonneg_right a).mpr hT.out.le)
          simpa [empty_interval] using aestronglyMeasurable_const
    _ = eLpNorm (liftIoc T a f ⋆[L] liftIoc T a g) r := by
      rw [← liftIoc_convolution_liftIoc L a hfT hgT]
    _ ≤ .ofReal c * eLpNorm (liftIoc T a f) p * eLpNorm (liftIoc T a g) q := by
      exact eLpNorm_convolution_le_of_norm_le_mul_prime L hp hq hr hpqr (hf.liftIoc T a) (hg.liftIoc T a)
        c (by intros; apply hL)
    _ = _ := by
      rw [← eLpNorm_liftIoc_prime T a hf, ← eLpNorm_liftIoc_prime T a hg]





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

open Set AddCircle in
/-- **Young's convolution inequality** on (a, a + T]: the `L^r` seminorm of the convolution
of `T`-periodic functions over (a, a + T] is bounded by `‖L‖ₑ` times the product of
the `L^p` and `L^q` seminorms on that interval, where `1 / p + 1 / q = 1 / r + 1`. Here `‖L‖ₑ`
is replaced with a bound for `L` restricted to the ranges of `f` and `g`; see
`eLpNorm_Ioc_convolution_le_enorm_mul` for a version using `‖L‖ₑ` explicitly. -/
theorem solution (a : ℝ) {T : ℝ} [hT : Fact (0 < T)]
    {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (hpqr : p⁻¹ + q⁻¹ = r⁻¹ + 1)
    {f : ℝ → E} {g : ℝ → E'} (hgT : g.Periodic T)
    (hf : AEStronglyMeasurable f) (hg : AEStronglyMeasurable g)
    (c : ℝ) (hL : ∀ (x y : ℝ), ‖L (f x) (g y)‖ ≤ c * ‖f x‖ * ‖g y‖) :
    eLpNorm (fun x ↦ ∫ y in a..a+T, L (f y) (g (x - y))) r (volume.restrict (Ioc a (a + T))) ≤
    .ofReal c * eLpNorm f p (volume.restrict (Ioc a (a + T))) *
      eLpNorm g q (volume.restrict (Ioc a (a + T))) := by
  let f' := AddCircle.liftIoc T a f
  let f'' := fun (x : ℝ) ↦ f' x
  have hfT : f''.Periodic T := by simp [Function.Periodic, f'']
  have : eLpNorm (fun x ↦ ∫ y in a..a+T, L (f'' y) (g (x - y))) r
        (volume.restrict (Ioc a (a + T))) ≤
      .ofReal c * eLpNorm f'' p (volume.restrict (Ioc a (a + T))) *
      eLpNorm g q (volume.restrict (Ioc a (a + T))) := by
    apply eLpNorm_Ioc_convolution_le_of_norm_le_mul_aux L a hp hq hr hpqr hfT hgT _ hg
    · intro x y
      simp only [liftIoc, Function.comp_apply, domRestrict_apply, f'', f']
      apply hL
    have A : AEStronglyMeasurable f'
        (Measure.map (fun (x : ℝ) ↦ (x : AddCircle T)) (volume : Measure ℝ)) :=
      AEStronglyMeasurable.mono_ac (quasiMeasurePreserving_coe_addCircle T).absolutelyContinuous
        (by fun_prop)
    exact A.comp_measurable (by fun_prop)
  convert this using 3 with x
  · rw [intervalIntegral.integral_of_le (by linarith [hT.out]),
      intervalIntegral.integral_of_le (by linarith [hT.out])]
    apply setIntegral_congr_fun measurableSet_Ioc (fun y hy ↦ ?_)
    congr 2
    exact (AddCircle.liftIoc_coe_apply hy).symm
  · apply eLpNorm_congr_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with y hy
    exact (AddCircle.liftIoc_coe_apply hy).symm
