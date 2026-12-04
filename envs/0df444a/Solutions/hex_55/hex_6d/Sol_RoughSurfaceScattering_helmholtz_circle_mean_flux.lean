-- Prove2me | solution 1 for RoughSurfaceScattering.helmholtz_circle_mean_flux
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T08:03:31.125494+00:00
-- url     : https://prove2.me/submissions/424f4ade-46b5-4fb3-a300-1b24e0d31c07

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_24.hex_ec.Thm_RoughSurfaceScattering_divergence_annulus

open MeasureTheory Filter Topology Set InnerProductSpace
open RoughSurfaceScattering

namespace CMFF

lemma pt10_eq : pt 1 0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [pt]

lemma pt01_eq : pt 0 1 = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [pt]

lemma lap_eq (f : R2 → ℂ) (y : R2) :
    Laplacian.laplacian f y =
      fderiv ℝ (fderiv ℝ f) y (pt 1 0) (pt 1 0) + fderiv ℝ (fderiv ℝ f) y (pt 0 1) (pt 0 1) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [iteratedFDeriv_two_apply, Fin.sum_univ_two, EuclideanSpace.basisFun_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, pt10_eq, pt01_eq]

lemma pt_lin (a b : ℝ) : pt a b = a • pt 1 0 + b • pt 0 1 := by
  ext i; fin_cases i <;> simp [pt]

lemma pt_smul (s a b : ℝ) : pt (s * a) (s * b) = s • pt a b := by
  ext i; fin_cases i <;> simp [pt]

lemma norm_pt_polar (s θ : ℝ) : ‖pt (s * Real.cos θ) (s * Real.sin θ)‖ = |s| := by
  rw [EuclideanSpace.norm_eq]
  simp only [pt, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq_eq_abs]

lemma polar (f : R2 → ℂ) :
    ∫ y, f y = ∫ q in polarCoord.target, q.1 • f (pt (q.1 * Real.cos q.2) (q.1 * Real.sin q.2)) := by
  set E : R2 ≃ᵐ ℝ × ℝ := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hE : MeasurePreserving E volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)
  have hEs : ∀ z : ℝ × ℝ, E.symm z = pt z.1 z.2 := by
    intro z; ext i; fin_cases i <;> rfl
  rw [← hE.symm.integral_comp' f, ← integral_comp_polarCoord_symm]
  refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun q _ => ?_
  simp only [hEs, polarCoord, OpenPartialHomeomorph.mk_coe_symm, PartialEquiv.coe_symm_mk]


lemma cont_pt_polar : Continuous fun q : ℝ × ℝ => pt (q.1 * Real.cos q.2) (q.1 * Real.sin q.2) := by
  have e : (fun q : ℝ × ℝ => pt (q.1 * Real.cos q.2) (q.1 * Real.sin q.2)) =
      fun q => (q.1 * Real.cos q.2) • pt 1 0 + (q.1 * Real.sin q.2) • pt 0 1 := by
    funext q; ext i; fin_cases i <;> simp [pt]
  rw [e]; fun_prop

lemma cont_c : Continuous fun θ : ℝ => pt (Real.cos θ) (Real.sin θ) := by
  have e : (fun θ : ℝ => pt (Real.cos θ) (Real.sin θ)) =
      fun θ => Real.cos θ • pt 1 0 + Real.sin θ • pt 0 1 := by
    funext θ; exact pt_lin _ _
  rw [e]; fun_prop

lemma norm_c (θ : ℝ) : ‖pt (Real.cos θ) (Real.sin θ)‖ = 1 := by
  have := norm_pt_polar 1 θ
  simpa using this

end CMFF

set_option maxHeartbeats 1000000 in
open CMFF in
theorem solution (k : ℝ) (V : Set R2) (hV : IsOpen V) (w : R2 → ℂ)
    (hw : ContDiffOn ℝ 2 w V) (hH : IsHelmholtzOn V k w) (x : R2) (R : ℝ) (hR : 0 < R)
    (hxR : Metric.closedBall x R ⊆ V) :
    ContinuousOn (fun s => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        w (x + pt (s * Real.cos θ) (s * Real.sin θ))) (Icc 0 R) ∧
      ∀ s ∈ Ioo 0 R, ∃ d : ℂ,
        HasDerivAt (fun s => ∫ θ in (0 : ℝ)..(2 * Real.pi),
          w (x + pt (s * Real.cos θ) (s * Real.sin θ))) d s ∧
        (s : ℂ) * d = -((k : ℂ) ^ 2) * ∫ t in (0 : ℝ)..s, (t : ℂ) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), w (x + pt (t * Real.cos θ) (t * Real.sin θ)) := by
  set M : ℝ → ℂ := fun s => ∫ θ in (0 : ℝ)..(2 * Real.pi),
    w (x + pt (s * Real.cos θ) (s * Real.sin θ)) with hM
  set Φ : ℝ → ℂ := fun s => ∫ θ in (0 : ℝ)..(2 * Real.pi),
    fderiv ℝ w (x + pt (s * Real.cos θ) (s * Real.sin θ)) (pt (Real.cos θ) (Real.sin θ)) with hΦ
  have hwc : ContinuousOn w V := hw.continuousOn
  have hDc : ContinuousOn (fderiv ℝ w) V := hw.continuousOn_fderiv_of_isOpen hV (by norm_num)
  have hdiff : ∀ y ∈ V, HasFDerivAt w (fderiv ℝ w y) y := fun y hy =>
    ((hw.differentiableOn (by norm_num)) y hy).differentiableAt (hV.mem_nhds hy) |>.hasFDerivAt
  have memV : ∀ s θ : ℝ, |s| ≤ R → x + pt (s * Real.cos θ) (s * Real.sin θ) ∈ V := by
    intro s θ hs
    apply hxR
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_pt_polar]; exact hs
  have memB : ∀ r s θ : ℝ, |s| ≤ r →
      x + pt (s * Real.cos θ) (s * Real.sin θ) ∈ Metric.closedBall x r := by
    intro r s θ hs
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_pt_polar]; exact hs
  have contθ : ∀ s, |s| ≤ R → Continuous fun θ => w (x + pt (s * Real.cos θ) (s * Real.sin θ)) :=
    fun s hs => hwc.comp_continuous
      (continuous_const.add (cont_pt_polar.comp (continuous_const.prodMk continuous_id)))
      fun θ => memV s θ hs
  have contθ' : ∀ s, |s| ≤ R → Continuous fun θ =>
      fderiv ℝ w (x + pt (s * Real.cos θ) (s * Real.sin θ)) (pt (Real.cos θ) (Real.sin θ)) :=
    fun s hs => (hDc.comp_continuous
      (continuous_const.add (cont_pt_polar.comp (continuous_const.prodMk continuous_id)))
      fun θ => memV s θ hs).clm_apply cont_c
  -- (1) continuity
  have Mcont : ContinuousOn M (Icc 0 R) := by
    set cl : ℝ → ℝ := fun s => max 0 (min R s) with hcl
    have clc : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
    have clb : ∀ s, |cl s| ≤ R := fun s => by
      rw [abs_of_nonneg (le_max_left _ _)]; exact max_le hR.le (min_le_left _ _)
    have hg : Continuous fun p : ℝ × ℝ => w (x + pt (cl p.1 * Real.cos p.2) (cl p.1 * Real.sin p.2)) :=
      hwc.comp_continuous (continuous_const.add (cont_pt_polar.comp
        ((clc.comp continuous_fst).prodMk continuous_snd))) fun p => memV _ _ (clb p.1)
    have hMt : Continuous fun s => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        w (x + pt (cl s * Real.cos θ) (cl s * Real.sin θ)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg _ _
    refine hMt.continuousOn.congr fun s hs => ?_
    simp only [hM, hcl, min_eq_right hs.2, max_eq_right hs.1]
  -- (2) derivative
  have Mder : ∀ s ∈ Ioo 0 R, HasDerivAt M (Φ s) s := by
    intro s0 hs0
    set η := min s0 (R - s0) / 2 with hη
    have hη0 : 0 < η := by have := lt_min hs0.1 (sub_pos.mpr hs0.2); positivity
    have hηs : s0 + η < R := by have := min_le_right s0 (R - s0); linarith
    obtain ⟨C, hC⟩ := (isCompact_closedBall x (s0 + η)).exists_bound_of_continuousOn
      (hDc.mono ((Metric.closedBall_subset_closedBall hηs.le).trans hxR))
    have inS : ∀ s ∈ Metric.ball s0 η, |s| ≤ s0 + η := by
      intro s hs
      rw [Metric.mem_ball, Real.dist_eq] at hs
      have := abs_sub_abs_le_abs_sub s s0
      rw [abs_of_pos hs0.1] at this
      linarith
    have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := 0) (b := 2 * Real.pi) (bound := fun _ => C)
      (F := fun s θ => w (x + pt (s * Real.cos θ) (s * Real.sin θ)))
      (F' := fun s θ => fderiv ℝ w (x + pt (s * Real.cos θ) (s * Real.sin θ))
        (pt (Real.cos θ) (Real.sin θ)))
      (x₀ := s0) (Metric.ball_mem_nhds s0 hη0) ?_ ?_ ?_ ?_ ?_ ?_
    · exact hres.2
    · filter_upwards [Metric.ball_mem_nhds s0 hη0] with s hs
      exact (contθ s ((inS s hs).trans hηs.le)).aestronglyMeasurable
    · exact (contθ s0 (by rw [abs_of_pos hs0.1]; exact hs0.2.le)).intervalIntegrable _ _
    · exact (contθ' s0 (by rw [abs_of_pos hs0.1]; exact hs0.2.le)).aestronglyMeasurable
    · refine Eventually.of_forall fun θ _ s hs => ?_
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_c, mul_one]
      exact hC _ (memB _ s θ (inS s hs))
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun θ _ s hs => ?_
      have hy := memV s θ ((inS s hs).trans hηs.le)
      have hγ : HasDerivAt (fun s : ℝ => x + pt (s * Real.cos θ) (s * Real.sin θ))
          (pt (Real.cos θ) (Real.sin θ)) s := by
        have e : (fun s : ℝ => x + pt (s * Real.cos θ) (s * Real.sin θ)) =
            fun s => x + s • pt (Real.cos θ) (Real.sin θ) := by
          funext s; rw [pt_smul]
        rw [e]
        simpa using ((hasDerivAt_id s).smul_const (pt (Real.cos θ) (Real.sin θ))).const_add x
      exact (hdiff _ hy).comp_hasDerivAt s hγ
  -- (3) annulus flux identity
  have hPc : ∀ u : R2, ContDiffOn ℝ 1 (fun y => fderiv ℝ w y u) V := fun u =>
    (hw.fderiv_of_isOpen hV (m := 1) (by norm_num)).clm_apply contDiffOn_const
  have divw : ∀ y ∈ V, fderiv ℝ (fun y => fderiv ℝ w y (pt 1 0)) y (pt 1 0) +
      fderiv ℝ (fun y => fderiv ℝ w y (pt 0 1)) y (pt 0 1) = -((k : ℂ) ^ 2) * w y := by
    intro y hy
    have ddw : DifferentiableAt ℝ (fderiv ℝ w) y :=
      ((hw.fderiv_of_isOpen hV (m := 1) (by norm_num)).differentiableOn one_ne_zero y hy).differentiableAt
        (hV.mem_nhds hy)
    have hD : ∀ u : R2, HasFDerivAt (fun y => fderiv ℝ w y u) ((fderiv ℝ (fderiv ℝ w) y).flip u) y :=
      fun u => by simpa using ddw.hasFDerivAt.clm_apply (hasFDerivAt_const u y)
    rw [(hD _).fderiv, (hD _).fderiv]
    simp only [ContinuousLinearMap.flip_apply]
    have := hH y hy
    rw [lap_eq] at this
    linear_combination this
  have Lr : ∀ r : ℝ, (∫ ψ in (0 : ℝ)..(2 * Real.pi),
      (Real.cos ψ • fderiv ℝ w (x + pt (r * Real.cos ψ) (r * Real.sin ψ)) (pt 1 0) +
        Real.sin ψ • fderiv ℝ w (x + pt (r * Real.cos ψ) (r * Real.sin ψ)) (pt 0 1)) * r) =
      r * Φ r := by
    intro r
    rw [hΦ, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ψ _ => ?_
    rw [pt_lin (Real.cos ψ) (Real.sin ψ), map_add, map_smul, map_smul]
    simp only [Complex.real_smul]
    ring
  have hnm : Measurable (fun y : R2 => ‖y - x‖) :=
    (continuous_norm.comp (continuous_id.sub continuous_const)).measurable
  have hper : ∀ s : ℝ, Function.Periodic (fun θ => w (x + pt (s * Real.cos θ) (s * Real.sin θ)))
      (2 * Real.pi) := fun s θ => by
    simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have polarA : ∀ a b : ℝ, 0 < a → a < b → b < R →
      ∫ y in {y : R2 | a < ‖y - x‖ ∧ ‖y - x‖ < b}, w y = ∫ t in a..b, (t : ℂ) * M t := by
    intro a b ha hab hbR
    set A : Set R2 := {y : R2 | a < ‖y - x‖ ∧ ‖y - x‖ < b} with hA
    have hAm : MeasurableSet A :=
      (measurableSet_lt measurable_const hnm).inter (measurableSet_lt hnm measurable_const)
    rw [← integral_indicator hAm, ← integral_add_left_eq_self (A.indicator w) x, polar,
      polarCoord_target, Measure.volume_eq_prod]
    set g : ℝ × ℝ → ℂ := fun q => q.1 • A.indicator w (x + pt (q.1 * Real.cos q.2) (q.1 * Real.sin q.2))
      with hg
    have memA : ∀ q : ℝ × ℝ, 0 < q.1 →
        (x + pt (q.1 * Real.cos q.2) (q.1 * Real.sin q.2) ∈ A ↔ q.1 ∈ Ioo a b) := by
      intro q hq
      simp only [hA, mem_setOf_eq, add_sub_cancel_left, norm_pt_polar, abs_of_pos hq, mem_Ioo]
    set S : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo (-Real.pi) Real.pi with hSdef
    have hSm : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
    have hgc : ContinuousOn (fun q : ℝ × ℝ => q.1 • w (x + pt (q.1 * Real.cos q.2) (q.1 * Real.sin q.2)))
        (Icc a b ×ˢ Icc (-Real.pi) Real.pi) := by
      refine continuousOn_fst.smul (hwc.comp (continuous_const.add cont_pt_polar).continuousOn ?_)
      intro q hq
      exact memV _ _ (by rw [abs_of_pos (ha.trans_le hq.1.1)]; exact hq.1.2.trans hbR.le)
    have hint : IntegrableOn g (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
      have h1 : IntegrableOn g S (volume.prod volume) := by
        refine ((hgc.integrableOn_compact (μ := volume.prod volume)
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).congr_fun ?_ hSm
        intro q hq
        simp only [hg, indicator_of_mem ((memA q (ha.trans hq.1.1)).2 hq.1)]
      refine h1.of_forall_diff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo) fun q hq => ?_
      have : q.1 ∉ Ioo a b := fun h => hq.2 ⟨h, hq.1.2⟩
      simp only [hg, indicator_of_notMem (fun h => this ((memA q hq.1.1).1 h)), smul_zero]
    rw [setIntegral_prod g hint]
    have inner : ∀ s ∈ Ioi (0 : ℝ), ∫ θ in Ioo (-Real.pi) Real.pi, g (s, θ) =
        (Ioo a b).indicator (fun s => (s : ℂ) * M s) s := by
      intro s hs
      by_cases hsab : s ∈ Ioo a b
      · rw [indicator_of_mem hsab]
        have e : ∀ θ, g (s, θ) = (s : ℂ) * w (x + pt (s * Real.cos θ) (s * Real.sin θ)) := by
          intro θ
          simp only [hg, indicator_of_mem ((memA (s, θ) hs).2 hsab), Complex.real_smul]
        simp_rw [e]
        rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
        congr 1
        have := (hper s).intervalIntegral_add_eq (-Real.pi) 0
        rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at this
        rw [this]
      · rw [indicator_of_notMem hsab]
        have e : ∀ θ, g (s, θ) = 0 := by
          intro θ
          simp only [hg, indicator_of_notMem (fun h => hsab ((memA (s, θ) hs).1 h)), smul_zero]
        simp [e]
    rw [setIntegral_congr_fun measurableSet_Ioi inner, setIntegral_indicator measurableSet_Ioo,
      show Ioi (0 : ℝ) ∩ Ioo a b = Ioo a b from inter_eq_right.mpr (fun t ht => ha.trans ht.1),
      intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  have flux : ∀ a b : ℝ, 0 < a → a < b → b < R →
      (b : ℂ) * Φ b - a * Φ a = -((k : ℂ) ^ 2) * ∫ t in a..b, (t : ℂ) * M t := by
    intro a b ha hab hbR
    have hsub : {y : R2 | a ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ b} ⊆ V := fun y hy =>
      hxR (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hy.2.trans hbR.le)
    have hd := divergence_annulus x a b ha hab V hV hsub _ _ (hPc (pt 1 0)) (hPc (pt 0 1))
    rw [Lr, Lr] at hd
    rw [hd, ← polarA a b ha hab hbR, ← integral_const_mul]
    have hAm : MeasurableSet {y : R2 | a < ‖y - x‖ ∧ ‖y - x‖ < b} :=
      (measurableSet_lt measurable_const hnm).inter (measurableSet_lt hnm measurable_const)
    refine setIntegral_congr_fun hAm fun y hy => divw y (hsub ⟨hy.1.le, hy.2.le⟩)
  refine ⟨Mcont, fun s hs => ⟨Φ s, Mder s hs, ?_⟩⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall x s).exists_bound_of_continuousOn
    (hDc.mono ((Metric.closedBall_subset_closedBall hs.2.le).trans hxR))
  have Φb : ∀ a ∈ Ioo 0 s, ‖Φ a‖ ≤ C * |2 * Real.pi - 0| := by
    intro a ha
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_c, mul_one]
    exact hC _ (memB s a θ (by rw [abs_of_pos ha.1]; exact ha.2.le))
  have t1 : Tendsto (fun a : ℝ => (a : ℂ) * Φ a) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (?_ : Tendsto (fun a : ℝ => a * (C * |2 * Real.pi - 0|)) _ _)
    · filter_upwards [Ioo_mem_nhdsGT hs.1] with a ha
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.1.le]
      exact mul_le_mul_of_nonneg_left (Φb a ha) ha.1.le
    · have : Tendsto (fun a : ℝ => a * (C * |2 * Real.pi - 0|)) (𝓝 0) (𝓝 (0 * (C * |2 * Real.pi - 0|))) :=
        (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
  have hfi : IntegrableOn (fun t : ℝ => (t : ℂ) * M t) (uIcc 0 s) := by
    rw [uIcc_of_le hs.1.le]
    exact (Complex.continuous_ofReal.continuousOn.mul
      (Mcont.mono (Icc_subset_Icc le_rfl hs.2.le))).integrableOn_compact isCompact_Icc
  have t2 : Tendsto (fun a : ℝ => ∫ t in a..s, (t : ℂ) * M t) (𝓝[>] 0)
      (𝓝 (∫ t in (0 : ℝ)..s, (t : ℂ) * M t)) := by
    have hc := intervalIntegral.continuousOn_primitive_interval_left hfi
    rw [uIcc_of_le hs.1.le] at hc
    rw [← nhdsWithin_Ioo_eq_nhdsGT hs.1]
    exact (hc 0 ⟨le_rfl, hs.1.le⟩).tendsto.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
  have tA : Tendsto (fun a : ℝ => (s : ℂ) * Φ s - a * Φ a) (𝓝[>] 0) (𝓝 ((s : ℂ) * Φ s - 0)) :=
    tendsto_const_nhds.sub t1
  have tB : Tendsto (fun a : ℝ => (s : ℂ) * Φ s - a * Φ a) (𝓝[>] 0)
      (𝓝 (-((k : ℂ) ^ 2) * ∫ t in (0 : ℝ)..s, (t : ℂ) * M t)) := by
    refine (t2.const_mul _).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hs.1] with a ha
    exact (flux a s ha.1 ha.2 hs.2).symm
  have := tendsto_nhds_unique tA tB
  rw [sub_zero] at this
  exact this
