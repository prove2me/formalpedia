-- Prove2me | solution 1 for DeGiorgi.zeroExtend_memW01p_p
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:08:21.7079+00:00
-- url     : https://prove2.me/submissions/de7dbee8-627c-470a-a7d8-0331914b1877

import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
import Theorems.hex_12.hex_f6.Thm_DeGiorgi_MemW01p_memW1p
import Theorems.hex_30.hex_c9.Thm_DeGiorgi_MemW1pWitness_memW1p


set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} (hΩ : IsOpen Ω)
    {p : ℝ} (hp : 1 < p)
    {v : E → ℝ}
    (hv : MemW01p (ENNReal.ofReal p) v Ω) :
    MemW01p (ENNReal.ofReal p) (Ω.indicator v) Set.univ := by
  classical
  have hΩ_meas : MeasurableSet Ω := hΩ.measurableSet
  let hw : MemW1pWitness (ENNReal.ofReal p) v Ω := Classical.choose hv.2
  let hExφ := Classical.choose_spec hv.2
  let φ : ℕ → E → ℝ := Classical.choose hExφ
  have hφspec := Classical.choose_spec hExφ
  have hφ_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) := hφspec.1
  have hφ_compact : ∀ n, HasCompactSupport (φ n) := hφspec.2.1
  have hφ_sub : ∀ n, tsupport (φ n) ⊆ Ω := hφspec.2.2.1
  have hφ_fun :
      Tendsto
        (fun n => eLpNorm (fun x => φ n x - v x) (ENNReal.ofReal p) (volume.restrict Ω))
        atTop (nhds 0) := hφspec.2.2.2.1
  have hφ_grad :
      ∀ i : Fin d,
        Tendsto
          (fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
              (ENNReal.ofReal p) (volume.restrict Ω))
          atTop (nhds 0) := hφspec.2.2.2.2
  let hwExt := zeroExtend_memW1pWitness_p (d := d) hΩ hp hv hw
  refine ⟨hwExt.memW1p, hwExt, φ, hφ_smooth, hφ_compact, ?_, ?_, ?_⟩
  · intro n
    simp
  · have hEq :
        (fun n => eLpNorm (fun x => φ n x - Ω.indicator v x) (ENNReal.ofReal p) volume) =
          fun n => eLpNorm (fun x => φ n x - v x) (ENNReal.ofReal p) (volume.restrict Ω) := by
      funext n
      have hFn :
          (fun x => φ n x - Ω.indicator v x) =
            Ω.indicator (fun x => φ n x - v x) := by
        ext x
        by_cases hx : x ∈ Ω
        · simp [hx]
        · have hφx : φ n x = 0 := zero_outside_of_tsupport_subset (Ω := Ω) (hφ_sub n) hx
          simp [hx, hφx]
      rw [hFn, MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict
        (μ := volume) (s := Ω) (p := ENNReal.ofReal p) hΩ_meas]
    rw [Measure.restrict_univ, hEq]
    simpa using hφ_fun
  · intro i
    have hEq :
        (fun n =>
          eLpNorm
            (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hwExt.weakGrad x i)
            (ENNReal.ofReal p) volume) =
          fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
              (ENNReal.ofReal p) (volume.restrict Ω) := by
      funext n
      have hFn :
          (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hwExt.weakGrad x i) =
            Ω.indicator
              (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i) := by
        ext x
        by_cases hx : x ∈ Ω
        · simp [hwExt, zeroExtend_memW1pWitness_p, hx]
        · have hdx :
              (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) = 0 := by
            exact fderiv_apply_zero_outside_of_tsupport_subset (Ω := Ω) (hf := hφ_smooth n)
              (hsub := hφ_sub n) hx i
          simp [hwExt, zeroExtend_memW1pWitness_p, hx, hdx]
      rw [hFn, MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict
        (μ := volume) (s := Ω) (p := ENNReal.ofReal p) hΩ_meas]
    rw [Measure.restrict_univ, hEq]
    simpa using hφ_grad i
end DeGiorgi
