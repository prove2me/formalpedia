-- Prove2me | solution 1 for Kyprianou.Ch05.jumpKernelWeightedLaplaceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:02:22.549732+00:00
-- url     : https://prove2.me/submissions/95f00df8-8cc0-497e-94eb-b203df8d1e54

import Theorems.hex_bc.hex_cc.Thm_Kyprianou_Ch05_jumpPotentialKernelDoubleV1
import Theorems.hex_a2.hex_1a.Thm_Kyprianou_Ch05_positiveLaplaceJumpIntervalV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- Tonelli integrates the crossing indicator over spatial levels first, then factors the resulting exponential interval integral into the potential and jump transforms. -/
theorem solution
    (U Pi : Measure ℝ) [SigmaFinite U] [SigmaFinite Pi]
    (hU : ∀ᵐ v ∂U, 0 < v) (hPi : ∀ᵐ z ∂Pi, 0 < z)
    (θ : ℝ) (hθ : 0 < θ) :
    (∫⁻ x in Ioi (0 : ℝ), jumpPotentialKernel U Pi x (Ioi 0) (Icc 0 x) *
      ENNReal.ofReal (Real.exp (-θ*x)) ∂volume) =
      (∫⁻ v, ENNReal.ofReal (Real.exp (-θ*v)) ∂U) *
      (∫⁻ z, ENNReal.ofReal ((1-Real.exp (-θ*z))/θ) ∂Pi) := by
  classical
  let L := volume.restrict (Ioi (0 : ℝ))
  let w : ℝ → ENNReal := fun x => ENNReal.ofReal (Real.exp (-θ*x))
  let D : ℝ → ℝ → ℝ → ENNReal := fun x v z =>
    if 0 ≤ v ∧ v ≤ x ∧ x < v+z then 1 else 0
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hD : Measurable (fun p : ℝ × ℝ × ℝ => D p.1 p.2.1 p.2.2) := by
    apply Measurable.ite
    · exact (measurableSet_le measurable_const (measurable_fst.comp measurable_snd)).inter
        ((measurableSet_le (measurable_fst.comp measurable_snd) measurable_fst).inter
          (measurableSet_lt measurable_fst
            ((measurable_fst.comp measurable_snd).add (measurable_snd.comp measurable_snd))))
    · exact measurable_const
    · exact measurable_const
  have hEq : ∀ᵐ x ∂L, jumpPotentialKernel U Pi x (Ioi 0) (Icc 0 x) =
      ∫⁻ v, ∫⁻ z, D x v z ∂Pi ∂U := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    exact jumpPotentialKernelDoubleV1 U Pi x hx
  have hfirst : (∫⁻ x, jumpPotentialKernel U Pi x (Ioi 0) (Icc 0 x)*w x ∂L) =
      ∫⁻ x, ∫⁻ vz, D x vz.1 vz.2*w x ∂U.prod Pi ∂L := by
    apply lintegral_congr_ae
    filter_upwards [hEq] with x hx
    rw [hx]
    have hd : Measurable (fun vz : ℝ × ℝ => D x vz.1 vz.2) :=
      hD.comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_prod _ hd.aemeasurable,lintegral_mul_const _ hd]
  have hW : Measurable (fun p : ℝ × ℝ × ℝ => D p.1 p.2.1 p.2.2*w p.1) :=
    hD.mul (hw.comp measurable_fst)
  change (∫⁻ x, jumpPotentialKernel U Pi x (Ioi 0) (Icc 0 x)*w x ∂L) = _
  rw [hfirst,lintegral_lintegral_swap hW.aemeasurable]
  have he : ∀ᵐ vz ∂U.prod Pi,
      (∫⁻ x, D x vz.1 vz.2*w x ∂L) =
        w vz.1 * ENNReal.ofReal ((1-Real.exp (-θ*vz.2))/θ) := by
    have hp : ∀ᵐ vz ∂U.prod Pi, 0 < vz.1 ∧ 0 < vz.2 := by
      apply (Measure.ae_prod_iff_ae_ae ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_const measurable_snd))).2
      filter_upwards [hU] with v hv
      filter_upwards [hPi] with z hz
      exact ⟨hv,hz⟩
    filter_upwards [hp] with vz hp
    exact positiveLaplaceJumpIntervalV1 θ vz.1 vz.2 hθ hp.1 hp.2
  rw [lintegral_congr_ae he]
  rw [lintegral_prod _ (by fun_prop : Measurable (fun vz : ℝ × ℝ =>
    w vz.1 * ENNReal.ofReal ((1-Real.exp (-θ*vz.2))/θ))).aemeasurable]
  have heach (v : ℝ) : (∫⁻ z, w v * ENNReal.ofReal ((1-Real.exp (-θ*z))/θ) ∂Pi) =
      w v * ∫⁻ z, ENNReal.ofReal ((1-Real.exp (-θ*z))/θ) ∂Pi := by
    rw [lintegral_const_mul _ (by fun_prop)]
  simp_rw [heach]
  rw [lintegral_mul_const _ hw]
