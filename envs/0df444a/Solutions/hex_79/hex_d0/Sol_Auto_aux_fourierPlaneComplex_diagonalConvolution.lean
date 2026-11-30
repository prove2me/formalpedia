-- Prove2me | solution 1 for Auto.aux_fourierPlaneComplex_diagonalConvolution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:41:29.656632+00:00
-- url     : https://prove2.me/submissions/b723b1f3-d8b4-4808-9420-f81149e5753b

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    (F : RealPlane → ℂ) (ρ : ℝ → ℂ) (hFcont : Continuous F) (hFint : Integrable F)
    (hρcont : Continuous ρ) (hρint : Integrable ρ)
    (ξ : RealPlane) :
    aux_fourierPlaneComplex (fun v => ∫ p : ℝ, F (v.1 - p, v.2 - p) * ρ p) ξ =
      aux_fourierPlaneComplex F ξ * aux_fourierRealComplex ρ (ξ.1 + ξ.2) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealPlane × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let phase : RealPlane → ℂ := fun v => Complex.exp
    (-((2 : ℂ) * Real.pi * Complex.I * (v.1 * ξ.1 + v.2 * ξ.2)))
  let K : RealPlane × ℝ → ℂ := fun vp =>
    F (vp.1.1 - vp.2, vp.1.2 - vp.2) * ρ vp.2
  have hKmeas : AEStronglyMeasurable K
      ((volume : Measure RealPlane).prod (volume : Measure ℝ)) := by
    apply Continuous.aestronglyMeasurable
    exact
      (hFcont.comp ((continuous_fst.fst.sub continuous_snd).prodMk
        (continuous_fst.snd.sub continuous_snd))).mul (hρcont.comp continuous_snd)
  have hK : Integrable K ((volume : Measure RealPlane).prod (volume : Measure ℝ)) := by
    rw [integrable_prod_iff' hKmeas]
    refine ⟨Filter.Eventually.of_forall fun p => ?_, ?_⟩
    · exact (hFint.comp_sub_right (p, p)).mul_const (ρ p)
    · have hnorm (p : ℝ) :
          (∫ v : RealPlane, ‖K (v, p)‖) = (∫ v : RealPlane, ‖F v‖) * ‖ρ p‖ := by
        simp only [K, norm_mul]
        rw [integral_mul_const]
        congr 1
        exact integral_sub_right_eq_self (fun v : RealPlane => ‖F v‖) (p, p)
      convert hρint.norm.const_mul (∫ v : RealPlane, ‖F v‖) using 1
      ext p
      rw [hnorm]
  have hphase : Continuous phase := by
    dsimp [phase]
    fun_prop
  have hphase_bound (v : RealPlane) : ‖phase v‖ ≤ (1 : ℝ) := by
    have harg : -((2 : ℂ) * Real.pi * Complex.I * (v.1 * ξ.1 + v.2 * ξ.2)) =
        ((-2 * Real.pi * (v.1 * ξ.1 + v.2 * ξ.2) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [show phase v = Complex.exp
      (-((2 : ℂ) * Real.pi * Complex.I * (v.1 * ξ.1 + v.2 * ξ.2))) by rfl,
      harg, Complex.norm_exp]
    norm_num
  have hphase_add (a b : RealPlane) : phase (a + b) = phase a * phase b := by
    dsimp [phase]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  let H : RealPlane × ℝ → ℂ := fun vp => phase vp.1 * K vp
  have hH : Integrable H ((volume : Measure RealPlane).prod (volume : Measure ℝ)) := by
    refine hK.mono ?_ ?_
    · exact (hphase.comp continuous_fst).aestronglyMeasurable.mul hK.aestronglyMeasurable
    · filter_upwards [] with vp
      change ‖phase vp.1 * K vp‖ ≤ ‖K vp‖
      rw [norm_mul]
      simpa using mul_le_mul_of_nonneg_right (hphase_bound vp.1) (norm_nonneg (K vp))
  have htranslate (p : ℝ) :
      (∫ v : RealPlane, phase v * F (v.1 - p, v.2 - p)) =
        phase (p, p) * ∫ v : RealPlane, phase v * F v := by
    let d : RealPlane := (p, p)
    calc
      (∫ v : RealPlane, phase v * F (v.1 - p, v.2 - p)) =
          ∫ v : RealPlane, (fun w => phase (w + d) * F w) (v - d) := by
            apply integral_congr_ae
            filter_upwards [] with v
            change phase v * F (v - d) = phase ((v - d) + d) * F (v - d)
            congr 2
            abel
      _ = ∫ w : RealPlane, phase (w + d) * F w :=
        integral_sub_right_eq_self (fun w => phase (w + d) * F w) d
      _ = phase d * ∫ w : RealPlane, phase w * F w := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [] with w
        rw [hphase_add w d]
        ring
      _ = phase (p, p) * ∫ v : RealPlane, phase v * F v := by rfl
  have hphase_integral :
      (∫ v : RealPlane, phase v * F v) = ∫ v : RealPlane, F v * phase v := by
    apply integral_congr_ae
    filter_upwards [] with v
    ring
  have hcore :
      (∫ v : RealPlane, (∫ p : ℝ, K (v, p)) * phase v) =
        (∫ v : RealPlane, F v * phase v) *
          ∫ p : ℝ, ρ p * phase (p, p) := by
    calc
      (∫ v : RealPlane, (∫ p : ℝ, K (v, p)) * phase v) =
        ∫ v : RealPlane, ∫ p : ℝ, phase v * K (v, p) := by
          apply integral_congr_ae
          filter_upwards [] with v
          rw [mul_comm, ← integral_const_mul]
      _ = ∫ p : ℝ, ∫ v : RealPlane, phase v * K (v, p) := by
        simpa [H] using integral_integral_swap hH
      _ = ∫ p : ℝ, (phase (p, p) * ∫ v : RealPlane, phase v * F v) * ρ p := by
        apply integral_congr_ae
        filter_upwards [] with p
        calc
          (∫ v : RealPlane, phase v * K (v, p)) =
              (∫ v : RealPlane, phase v * F (v.1 - p, v.2 - p)) * ρ p := by
                rw [← integral_mul_const]
                apply integral_congr_ae
                filter_upwards [] with v
                simp [K]
                ring
          _ = _ := by rw [htranslate p]
      _ = (∫ v : RealPlane, F v * phase v) *
          ∫ p : ℝ, ρ p * phase (p, p) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [] with p
        rw [hphase_integral]
        ring
  have hphasep (p : ℝ) : phase (p, p) = Complex.exp
      (-((2 : ℂ) * Real.pi * Complex.I * (p : ℂ) * ((ξ.1 + ξ.2 : ℝ) : ℂ))) := by
    dsimp [phase]
    congr 1
    push_cast
    ring
  simpa only [aux_fourierPlaneComplex, aux_fourierRealComplex, K, phase, hphasep] using hcore
end Auto
