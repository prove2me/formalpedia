-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.tendsto_ratioAt_of_CV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:22:47.905831+00:00
-- url     : https://prove2.me/submissions/2744d57e-7d10-4faf-aee8-49ee21adbdc2

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
import Theorems.hex_b5.hex_ee.Thm_Formalism_MainNotions_S_Gauge_injOn_thetaExp
import Theorems.hex_d5.hex_61.Thm_Formalism_MainNotions_S_Gauge_continuous_chartJac_thetaExp
import Theorems.hex_c7.hex_af.Thm_Formalism_MainNotions_S_Gauge_chartJac_thetaExp_zero
import Theorems.hex_09.hex_3d.Thm_Formalism_MainNotions_S_Gauge_volume_ball_gLie
import Theorems.hex_d8.hex_56.Thm_Formalism_MainNotions_S_Gauge_muG_expBall_of_CV
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal Kronecker Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}
namespace Formalism.MainNotions.S.Gauge
theorem _root_.solution {ε : Fin n → Bool} {c : ℝ} (hc : 0 < c)
    (hcv : ∀ (U : Set (EuclideanSpace ℝ (Fin (dimL ε)))) (Θ : EuclideanSpace ℝ (Fin (dimL ε)) → MP n),
      IsOpen U → ContDiffOn ℝ 1 Θ U → Set.InjOn Θ U → (∀ t ∈ U, Formalism.REAL.inUJ ε (Matrix.of (Θ t))) →
      ∀ φ : Formalism.REAL.UJ ε → ℝ≥0∞, Measurable φ →
        ∫⁻ g in {g : Formalism.REAL.UJ ε | (uMat g : MP n) ∈ Θ '' U}, φ g ∂(Formalism.REAL.muG ε) =
          ENNReal.ofReal c * ∫⁻ t in U, φ (toUJ ε (Matrix.of (Θ t))) * ENNReal.ofReal (chartJac Θ t)) :
    Tendsto (ratioAt ε) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
  obtain ⟨ρ₀, hρ₀, hinj⟩ := injOn_thetaExp ε
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro e he
  set δ : ℝ := min (1 / 2) (e / (2 * c)) with hδ
  have hδpos : 0 < δ := lt_min (by norm_num) (div_pos he (by linarith))
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδe : c * δ < e := by
    have : δ ≤ e / (2 * c) := min_le_right _ _
    calc c * δ ≤ c * (e / (2 * c)) := mul_le_mul_of_nonneg_left this hc.le
      _ = e / 2 := by field_simp
      _ < e := by linarith
  have hJc := (continuous_chartJac_thetaExp ε).continuousAt (x := 0)
  obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.1 hJc δ hδpos
  refine ⟨min η ρ₀, lt_min hη hρ₀, fun ρ hρpos hρd => ?_⟩
  have hρ0 : 0 < ρ := hρpos
  have hρd' : ρ < min η ρ₀ := by
    have : dist ρ 0 < min η ρ₀ := hρd
    rwa [Real.dist_eq, sub_zero, abs_of_pos hρ0] at this
  have hρη : ρ ≤ η := (lt_of_lt_of_le hρd' (min_le_left _ _)).le
  have hρr : ρ ≤ ρ₀ := (lt_of_lt_of_le hρd' (min_le_right _ _)).le
  have hbound : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (dimL ε))) ρ, |chartJac (thetaExp ε) t - 1| < δ := by
    intro t ht
    have := hcont (lt_of_lt_of_le ht hρη)
    rw [chartJac_thetaExp_zero, Real.dist_eq] at this
    exact this
  set V := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (dimL ε))) ρ) with hV
  have hVpos : 0 < V := Metric.measure_ball_pos volume 0 hρ0
  have hVfin : V ≠ ⊤ := measure_ball_lt_top.ne
  set I := ∫⁻ t in Metric.ball (0 : EuclideanSpace ℝ (Fin (dimL ε))) ρ, ENNReal.ofReal (chartJac (thetaExp ε) t) with hI
  have hup : I ≤ ENNReal.ofReal (1 + δ) * V := by
    calc I ≤ ∫⁻ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin (dimL ε))) ρ, ENNReal.ofReal (1 + δ) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
          exact ENNReal.ofReal_le_ofReal (by linarith [(abs_lt.1 (hbound x hx)).2])
      _ = ENNReal.ofReal (1 + δ) * V := setLIntegral_const _ _
  have hlo : ENNReal.ofReal (1 - δ) * V ≤ I := by
    calc ENNReal.ofReal (1 - δ) * V = ∫⁻ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin (dimL ε))) ρ, ENNReal.ofReal (1 - δ) :=
          (setLIntegral_const _ _).symm
      _ ≤ I := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
          exact ENNReal.ofReal_le_ofReal (by linarith [(abs_lt.1 (hbound x hx)).1])
  have hIfin : I ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin) hup
  have hVr : 0 < V.toReal := ENNReal.toReal_pos hVpos.ne' hVfin
  have hupR : I.toReal ≤ (1 + δ) * V.toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin) hup
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at this
  have hloR : (1 - δ) * V.toReal ≤ I.toReal := by
    have := ENNReal.toReal_mono hIfin hlo
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at this
  have hratio : ratioAt ε ρ = c * I.toReal / V.toReal := by
    unfold ratioAt
    rw [muG_expBall_of_CV hcv (hinj.mono (Metric.ball_subset_ball hρr)), volume_ball_gLie, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc.le]
  rw [Real.dist_eq, hratio]
  have key : |c * I.toReal / V.toReal - c| ≤ c * δ := by
    rw [abs_le]
    constructor
    · have : c * ((1 - δ) * V.toReal) ≤ c * I.toReal := mul_le_mul_of_nonneg_left hloR hc.le
      rw [le_sub_iff_add_le, le_div_iff₀ hVr]
      nlinarith
    · have : c * I.toReal ≤ c * ((1 + δ) * V.toReal) := mul_le_mul_of_nonneg_left hupR hc.le
      rw [sub_le_iff_le_add, div_le_iff₀ hVr]
      nlinarith
  exact lt_of_le_of_lt key hδe
end Formalism.MainNotions.S.Gauge
