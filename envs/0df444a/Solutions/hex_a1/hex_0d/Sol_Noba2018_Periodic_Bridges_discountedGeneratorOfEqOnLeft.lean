-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.discountedGeneratorOfEqOnLeft
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:31:52.169251+00:00
-- url     : https://prove2.me/submissions/7f1f583f-f550-4cb4-88ff-edeb432c33b3

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q x : ℝ) (f g : ℝ → ℝ)
    (h : EqOn f g (Iic x)) (hF : ContDiffAt ℝ 2 f x) (hG : ContDiffAt ℝ 2 g x) :
    (L.GeneratorIntegrable f x ↔ L.GeneratorIntegrable g x) ∧
      discountedGenerator L q f x = discountedGenerator L q g x := by
  have hx : x ∈ Iic x := mem_Iic.mpr le_rfl
  have hUx : UniqueDiffWithinAt ℝ (Iic x) x := uniqueDiffWithinAt_Iic x
  have hD (t : ℝ) (ht : t ≤ x) (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
      deriv f t = deriv g t := by
    have hu : UniqueDiffWithinAt ℝ (Iic x) t := (uniqueDiffWithinAt_Iic t).mono (Iic_subset_Iic.mpr ht)
    have H := hg.hasDerivAt.hasDerivWithinAt.congr_of_mem (fun z hz => h hz) ht
    calc
      deriv f t = derivWithin f (Iic x) t := (hf.hasDerivAt.hasDerivWithinAt.derivWithin hu).symm
      _ = deriv g t := H.derivWithin hu
  have hd0 := hD x le_rfl (hF.differentiableAt (by norm_num)) (hG.differentiableAt (by norm_num))
  have hfD : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ f t :=
    (hF.eventually (by norm_num)).mono
      (fun _ ht => ht.differentiableAt (by norm_num))
  have hgD : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ g t :=
    (hG.eventually (by norm_num)).mono
      (fun _ ht => ht.differentiableAt (by norm_num))
  have hdEq : deriv f =ᶠ[𝓝[Iic x] x] deriv g := by
    filter_upwards [hfD.filter_mono nhdsWithin_le_nhds,hgD.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t hf hg ht
    exact hD t ht hf hg
  have hFd : DifferentiableAt ℝ (deriv f) x := (hF.derivWithin (m := 1) (by decide)).differentiableAt (by norm_num)
  have hGd : DifferentiableAt ℝ (deriv g) x := (hG.derivWithin (m := 1) (by decide)).differentiableAt (by norm_num)
  have hIt (p : ℝ → ℝ) : iteratedDeriv 2 p = deriv (deriv p) := by
    simpa only [iteratedDeriv_one] using (iteratedDeriv_succ (n := 1) (f := p))
  have hd2 : iteratedDeriv 2 f x = iteratedDeriv 2 g x := by
    rw [hIt f,hIt g]
    have H := hGd.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq hdEq hd0
    calc
      deriv (deriv f) x = derivWithin (deriv f) (Iic x) x :=
        (hFd.hasDerivAt.hasDerivWithinAt.derivWithin hUx).symm
      _ = deriv (deriv g) x := H.derivWithin hUx
  have hJ : EqOn (SpectrallyNegativeLevy.generatorIntegrand f x)
      (SpectrallyNegativeLevy.generatorIntegrand g x) (Iio (0:ℝ)) := by
    intro z hz
    dsimp [SpectrallyNegativeLevy.generatorIntegrand]
    rw [hd0,h hx,h (show x+z ≤ x by linarith [show z < 0 from hz])]
  constructor
  · exact integrableOn_congr_fun hJ measurableSet_Iio
  · unfold discountedGenerator SpectrallyNegativeLevy.generator
    rw [hd0,hd2,h hx,setIntegral_congr_fun measurableSet_Iio hJ]
