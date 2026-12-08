-- Prove2me | solution 1 for Noba2018.Periodic.zero_classical_barrier_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:55:59.964621+00:00
-- url     : https://prove2.me/submissions/853efb3b-344f-4c2f-8c87-4a038d18d3a3

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_98.hex_37.Thm_Noba2018_Periodic_proposition4_1
import Theorems.hex_30.hex_03.Thm_Noba2018_Periodic_remark4_2
import Theorems.hex_f3.hex_46.Thm_Noba2018_Periodic_remark3_2
import Theorems.hex_45.hex_3e.Thm_Noba2018_Periodic_resolvent
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_c5.hex_88.Thm_Noba2018_Periodic_rootParameterLimits
import Theorems.hex_96.hex_eb.Thm_Noba2018_Periodic_Bridges_boundedActualOrigin
import Theorems.hex_14.hex_d4.Thm_Noba2018_Periodic_Bridges_unboundedActualOrigin
import Theorems.hex_82.hex_eb.Thm_Noba2018_Periodic_Bridges_finiteActivityActualOriginSecant
import Theorems.hex_0b.hex_2b.Thm_Noba2018_Periodic_Bridges_finiteActivityCoefficientLimit
import Theorems.hex_63.hex_2b.Thm_Noba2018_Periodic_Bridges_zeroBarrierResolventAlgebra
import Theorems.hex_14.hex_e5.Thm_Noba2018_Periodic_Bridges_cmScaleKernelMassBounds
import Theorems.hex_95.hex_2c.Thm_AvramDividend_Classical_bv_exponent_negative_jump_deficit_exact
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

private theorem finiteCorrection {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hBV : L.BoundedVariation) (hfinite : L.ν (Iio (0:ℝ)) < ⊤) :
    Tendsto (fun θ : ℝ => L.drift*θ-L.ψ θ) atTop
      (𝓝 ((L.ν (Iio (0:ℝ))).toReal)) := by
  let ν := L.ν.restrict (Iio (0 : ℝ))
  letI : IsFiniteMeasure ν := ⟨by
    change L.ν.restrict (Iio (0:ℝ)) univ < ⊤
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact hfinite⟩
  have ht : ∀ᵐ t ∂ν, t < 0 := ae_restrict_mem measurableSet_Iio
  let F (θ t : ℝ) := 1-Real.exp (θ*t)
  have D : Tendsto (fun θ => ∫ t, F θ t ∂ν) atTop (𝓝 (∫ _ : ℝ, (1:ℝ) ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    · exact Eventually.of_forall (fun θ =>
        (show Continuous (F θ) by unfold F; fun_prop).aestronglyMeasurable)
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with θ hθ
      filter_upwards [ht] with t ht'
      have h := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hθ ht'.le)
      rw [Real.norm_eq_abs, show F θ t = _ from rfl,abs_of_nonneg (sub_nonneg.mpr h)]
      exact sub_le_self _ (Real.exp_nonneg _)
    · exact integrable_const _
    · filter_upwards [ht] with t ht'
      have H : Tendsto (fun θ : ℝ => θ*t) atTop atBot :=
        (tendsto_mul_const_atBot_of_neg ht').2 tendsto_id
      simpa only [F,sub_zero,Function.comp_def] using
        (tendsto_const_nhds (x := (1:ℝ))).sub (Real.tendsto_exp_atBot.comp H)
  have hM : (∫ _ : ℝ, (1:ℝ) ∂ν) = (L.ν (Iio (0:ℝ))).toReal := by
    rw [integral_const,smul_eq_mul,mul_one,Measure.real]
    change (L.ν.restrict (Iio (0:ℝ)) univ).toReal = _
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
  rw [hM] at D
  apply D.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with θ hθ
  exact (bv_exponent_negative_jump_deficit_exact L hBV θ hθ).symm

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hcm : KLP2012.CompletelyMonotoneDensity L)
    (V : ℝ → ℝ → ℝ) (hV : ∀ r > 0, IsScaleFunction L (q+r) (V r)) :
    classicalBarrier W = 0 →
    let A : ℝ → ℝ → ℝ → ℝ := (fun r b x => W x+r*convolution W (V r) b x-r*W b*Wbar (V r) (x-b)-V r (x-b)*g L q r W b/phi L (q+r))
    (∀ r > 0, candidate L q r W = 0) ∧
    (¬ L.BoundedVariation → ∀ r > 0, ∀ x ≥ 0, A r 0 x = 0) ∧
    (L.BoundedVariation →
      L.ν (Iio (0 : ℝ)) < ⊤ ∧
      Tendsto (fun r => r/(phi L (q+r)*(phi L (q+r)-r*W 0)))
        atTop (𝓝 (divE 1 (derivZeroPlus W))) ∧
      ∀ x ≥ 0, Tendsto (fun r => A r 0 x/W 0) atTop (𝓝 1)) := by
  intro hc
  let θ (r : ℝ) := phi L (q+r)
  let A (r b x : ℝ) := W x+r*convolution W (V r) b x-r*W b*Wbar (V r) (x-b)-V r (x-b)*g L q r W b/θ r
  let C (r x : ℝ) := r*(V r x/θ r-Wbar (V r) x)
  have hPos (p : ℝ) (hp : 0 < p) := Bridges.positive_root_and_scale_transform_domain L hL p hp
  have hRoot (p : ℝ) (hp : 0 < p) :
      0 < phi L p ∧ L.ψ (phi L p) = p ∧ ∀ a ≥ 0, (phi L p < a ↔ p < L.ψ a) :=
    ⟨(hPos p hp).1,(hPos p hp).2.1.1.2,(hPos p hp).2.2⟩
  have hθ (r : ℝ) (hr : 0 < r) : 0 < θ r := (hRoot (q+r) (add_pos hq hr)).1
  have hθT : Tendsto θ atTop atTop := (rootParameterLimits L.ψ (phi L) q hq hRoot).2.1
  have hCand (r : ℝ) (hr : 0 < r) : candidate L q r W = 0 := by
    obtain ⟨h0,h1,_,_⟩ := proposition4_1 L hL q r hq hr W (V r) hW (hV r hr) hcm
    exact le_antisymm (h1.trans_eq hc) h0
  have hA (r : ℝ) (hr : 0 < r) (x : ℝ) : A r 0 x = W 0*C r x := by
    have H := Bridges.zeroBarrierResolventAlgebra L q r W (V r) x (hθ r hr).ne'
      ((resolvent L hL q r hq hr W (V r) hW (hV r hr)).1 x)
    simpa only [A,C,θ,sub_zero] using H
  refine ⟨hCand,?_,?_⟩
  · intro hb r hr x hx
    change A r 0 x = 0
    rw [hA r hr x,Bridges.unboundedActualOrigin L q hq W hW hb,zero_mul]
  · intro hb
    let d := L.drift
    let k := q+(L.ν (Iio (0:ℝ))).toReal
    have hv1 := hV 1 zero_lt_one
    have hFinite : L.ν (Iio (0:ℝ)) < ⊤ := by
      rcases (remark4_2 L hL q 1 hq zero_lt_one W (V 1) hW hv1 hcm).mp
        (hCand 1 zero_lt_one) with hσ|hν
      · exact (hσ.1.ne' hb.1).elim
      · exact hν.2.1
    have hd : 0 < d := lt_of_not_ge (fun hl => hL.1 ⟨hb,Or.inl hl⟩)
    have hk : 0 < k := add_pos_of_pos_of_nonneg hq ENNReal.toReal_nonneg
    have hW0 := Bridges.boundedActualOrigin L hL q W hW hb
    have hW0n : W 0 ≠ 0 := by rw [hW0]; exact div_ne_zero one_ne_zero hd.ne'
    have hD : derivZeroPlus W = ((k/d^2 : ℝ) : EReal) :=
      (remark3_2 L hL q 1 hq zero_lt_one W (V 1) hW hv1 hcm).2.2.2.2.1.trans
        (Bridges.finiteActivityActualOriginSecant L hL q hq W hW hb hFinite)
    have hK : Tendsto (fun r => d*θ r-r) atTop (𝓝 k) := by
      apply ((tendsto_const_nhds (x := q)).add ((finiteCorrection L hb hFinite).comp hθT)).congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
      change q+(d*θ r-L.ψ (θ r)) = _
      rw [show L.ψ (θ r) = q+r from (hRoot (q+r) (add_pos hq hr)).2.1]
      ring
    obtain ⟨hR,hCoeff⟩ := Bridges.finiteActivityCoefficientLimit θ d k hd hk.ne' hθT hK
    refine ⟨hFinite,?_,?_⟩
    · have hDiv : divE 1 (derivZeroPlus W) = d^2/k := by
        rw [hD]
        simp [divE,one_div,inv_div]
      rw [hDiv]
      simpa only [hW0,θ,d,div_eq_mul_inv,one_mul] using hCoeff
    · intro x hx
      have hCM : Tendsto (fun r => C r x) atTop (𝓝 1) := by
        refine tendsto_order.2 ⟨?_,?_⟩
        · intro a ha
          filter_upwards [eventually_gt_atTop (0:ℝ),hR.eventually (Ioi_mem_nhds ha)] with r hr hrr
          have hbnd := (Bridges.cmScaleKernelMassBounds L hL q r hq hr (V r) (hV r hr) hcm x hx).1
          rw [Bridges.boundedActualOrigin L hL (q+r) (V r) (hV r hr) hb] at hbnd
          have he : r*((1/d)/θ r) = r/(θ r*d) := by
            simp only [div_eq_mul_inv,one_mul,mul_inv_rev]
          exact hrr.trans_le (he ▸ hbnd)
        · intro a ha
          filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
          exact ((Bridges.cmScaleKernelMassBounds L hL q r hq hr (V r) (hV r hr) hcm x hx).2.trans
            ((div_le_iff₀ (add_pos hq hr)).2 (by linarith))).trans_lt ha
      apply hCM.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
      change C r x = A r 0 x / W 0
      rw [hA r hr x]
      field_simp [hW0n]
