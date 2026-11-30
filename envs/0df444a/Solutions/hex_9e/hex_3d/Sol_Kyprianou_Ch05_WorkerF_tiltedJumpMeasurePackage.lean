-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.tiltedJumpMeasurePackage
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:00:52.410705+00:00
-- url     : https://prove2.me/submissions/faa1f83c-2a3e-440b-90ac-0e0d1f118b64

import Theorems.hex_6c.hex_f4.Thm_Kyprianou_Ch05_WorkerF_exponentialKernelTailMeasurable
import Theorems.hex_0a.hex_9f.Thm_Kyprianou_Ch05_WorkerF_exponentialKernelNoAtoms
import Theorems.hex_6e.hex_34.Thm_Kyprianou_Ch05_WorkerF_positiveDeficitIntegrable
import Theorems.hex_9d.hex_59.Thm_Kyprianou_Ch05_WorkerF_tiltedTailDifferenceIntegrable
import Theorems.hex_b7.hex_5b.Thm_Kyprianou_Ch05_WorkerF_tiltedKernelLaplaceENN
import Theorems.hex_81.hex_10.Thm_Kyprianou_Ch05_WorkerF_tiltedKernelTailENN
import Theorems.hex_65.hex_67.Thm_Kyprianou_Ch05_WorkerF_kernelDifferenceSplit
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Exp
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Construct the finite positive jump kernel with Lebesgue density. Evaluate its total mass, positive tails and Laplace transforms by the tilted integral identities, preserving nonnegative support and absence of atoms. -/
theorem solution
    (Pi : Measure ℝ) (a : ℝ) (ha : 0 < a)
    (hmin : (∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (min 1 z) ∂Pi) < ⊤)
    (hi : IntegrableOn (fun z : ℝ => Real.exp (a*z)-1) (Ioi 0) Pi) :
    ∃ K : Measure ℝ,
      IsFiniteMeasure K ∧ K (Iio 0) = 0 ∧ (∀ u : ℝ, K {u} = 0) ∧
      K univ = ENNReal.ofReal (∫ z in Ioi (0 : ℝ), Real.exp (a*z)-1 ∂Pi) ∧
      (∀ u : ℝ, 0 ≤ u →
        K (Ioi u) = ENNReal.ofReal (Real.exp (-a*u) *
          (∫ z in Ioi u, Real.exp (a*z)-Real.exp (a*u) ∂Pi))) ∧
      (∀ b : ℝ, 0 ≤ b →
        (∫⁻ v, ENNReal.ofReal (Real.exp (-b*v)) ∂K) =
          ENNReal.ofReal (a/(a+b)) *
            (ENNReal.ofReal (∫ z in Ioi (0 : ℝ), Real.exp (a*z)-1 ∂Pi) +
             ENNReal.ofReal (∫ z in Ioi (0 : ℝ), 1-Real.exp (-b*z) ∂Pi))) := by
  let g : ℝ → ℝ≥0∞ := fun v =>
    ENNReal.ofReal (a*Real.exp (-a*v)) *
      (∫⁻ z in Ioi v, ENNReal.ofReal (Real.exp (a*z)) ∂Pi)
  let K := ((volume : Measure ℝ).restrict (Ioi 0)).withDensity g
  have hg : Measurable g := by
    exact (by fun_prop : Measurable (fun v : ℝ => ENNReal.ofReal (a*Real.exp (-a*v)))).mul
      (Kyprianou.Ch05.WorkerF.exponentialKernelTailMeasurable Pi a)
  have hJ : 0 ≤ᵐ[Pi.restrict (Ioi (0 : ℝ))] (fun z => Real.exp (a*z)-1) := by
    filter_upwards [ae_restrict_mem (μ := Pi) measurableSet_Ioi] with z hz
    exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg ha.le hz.le))
  have hLT (b : ℝ) (hb : 0 ≤ b) :
      (∫⁻ v, ENNReal.ofReal (Real.exp (-b*v)) ∂K) =
        ENNReal.ofReal (a/(a+b)) *
          (ENNReal.ofReal (∫ z in Ioi (0 : ℝ), Real.exp (a*z)-1 ∂Pi) +
           ENNReal.ofReal (∫ z in Ioi (0 : ℝ), 1-Real.exp (-b*z) ∂Pi)) := by
    have hI := Kyprianou.Ch05.WorkerF.positiveDeficitIntegrable Pi b hb hmin
    have hN : 0 ≤ᵐ[Pi.restrict (Ioi (0 : ℝ))] (fun z => 1-Real.exp (-b*z)) := by
      filter_upwards [ae_restrict_mem (μ := Pi) measurableSet_Ioi] with z hz
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) hz.le))
    change (∫⁻ v, ENNReal.ofReal (Real.exp (-b*v)) ∂(((volume : Measure ℝ).restrict (Ioi 0)).withDensity g)) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ hg (by fun_prop)]
    change (∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (a*Real.exp (-a*v)) *
      (∫⁻ z in Ioi v, ENNReal.ofReal (Real.exp (a*z)) ∂Pi) *
      ENNReal.ofReal (Real.exp (-b*v))) = _
    rw [Kyprianou.Ch05.WorkerF.tiltedKernelLaplaceENN Pi a b ha hb,
      ofReal_integral_eq_lintegral_ofReal hi hJ, ofReal_integral_eq_lintegral_ofReal hI hN]
    congr 1
    rw [← lintegral_add_left (by fun_prop)]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro z hz
    exact Kyprianou.Ch05.WorkerF.kernelDifferenceSplit a b z ha.le hb hz
  have hmass : K univ = ENNReal.ofReal (∫ z in Ioi (0 : ℝ), Real.exp (a*z)-1 ∂Pi) := by
    have h := hLT 0 le_rfl
    simpa [ne_of_gt ha] using h
  have hfin : IsFiniteMeasure K := ⟨by rw [hmass]; exact ENNReal.ofReal_lt_top⟩
  have hs : K (Iio 0) = 0 := by
    apply withDensity_absolutelyContinuous
    rw [Measure.restrict_apply measurableSet_Iio]
    have hdis : Iio (0 : ℝ) ∩ Ioi 0 = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_empty_iff_false, iff_false]
      exact fun h => (not_lt_of_ge h.1.le) h.2
    rw [hdis, measure_empty]
  refine ⟨K,hfin,hs,Kyprianou.Ch05.WorkerF.exponentialKernelNoAtoms g,hmass,?_,hLT⟩
  intro u hu
  have hI := Kyprianou.Ch05.WorkerF.tiltedTailDifferenceIntegrable Pi a u ha.le hu hi
  have hn : 0 ≤ᵐ[Pi.restrict (Ioi u)] (fun z => Real.exp (a*z)-Real.exp (a*u)) := by
    filter_upwards [ae_restrict_mem (μ := Pi) measurableSet_Ioi] with z hz
    exact sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.le ha.le))
  change (((volume : Measure ℝ).restrict (Ioi 0)).withDensity g) (Ioi u) = _
  rw [withDensity_apply g measurableSet_Ioi,
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hu)]
  change (∫⁻ v in Ioi u, ENNReal.ofReal (a*Real.exp (-a*v)) *
      (∫⁻ z in Ioi v, ENNReal.ofReal (Real.exp (a*z)) ∂Pi)) = _
  rw [Kyprianou.Ch05.WorkerF.tiltedKernelTailENN Pi a u ha,
    ← ofReal_integral_eq_lintegral_ofReal hI hn,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
