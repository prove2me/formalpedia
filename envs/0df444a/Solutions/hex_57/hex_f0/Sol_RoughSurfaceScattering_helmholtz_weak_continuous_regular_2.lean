-- Prove2me | solution 2 for RoughSurfaceScattering.helmholtz_weak_continuous_regular
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T05:39:58.473303+00:00
-- url     : https://prove2.me/submissions/205e26aa-98a7-4a22-8d7f-46f9adee4688
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_c0.hex_76.Thm_RoughSurfaceScattering_helmholtz_mollify_classical_gen
import Theorems.hex_ec.hex_d6.Thm_RoughSurfaceScattering_helmholtz_radial_mean

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped Convolution
open RoughSurfaceScattering

namespace WRF

lemma lap_zero_off (φ : R2 → ℂ) (x : R2) (h : x ∉ tsupport φ) : Laplacian.laplacian φ x = 0 := by
  have hev : φ =ᶠ[𝓝 x] fun _ => (0:ℂ) := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds h] with z hz
    exact image_eq_zero_of_notMem_tsupport hz
  rw [(laplacian_congr_nhds hev).eq_of_nhds]
  simp [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]

lemma conv_eq (ρ : ContDiffBump (0:R2)) (g : R2 → ℂ) (x : R2) :
    ((ρ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x =
      ∫ y, (ρ.normed volume y : ℂ) * g (x - y) := by
  rw [convolution_def]
  simp [Complex.real_smul]

end WRF

open WRF in
theorem solution (k : ℝ) (U : Set R2) (hU : IsOpen U) (u : R2 → ℂ)
    (hc : ContinuousOn u U)
    (hw : ∀ φ : R2 → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, u x * (Laplacian.laplacian φ x + ((k : ℂ) ^ 2) * φ x) = 0) :
    ContDiffOn ℝ 2 u U ∧ IsHelmholtzOn U k u := by
  have loc : ∀ x0 ∈ U, ∃ r > 0, ∃ g : R2 → ℂ, ContDiffOn ℝ 2 g (Metric.ball x0 r) ∧
      IsHelmholtzOn (Metric.ball x0 r) k g ∧ ∀ x ∈ Metric.ball x0 r, u x = g x := by
    intro x0 hx0
    obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU x0 hx0
    obtain ⟨δ0, hδ0, hmean⟩ := helmholtz_radial_mean k
    set δ := min (R / 4) δ0 with hδ
    have hδp : 0 < δ := lt_min (by linarith) hδ0
    have hδR : 3 * δ < R := by have := min_le_left (R / 4) δ0; linarith
    set K := Metric.closedBall x0 (3 * δ) with hK
    have hKU : K ⊆ U := fun z hz => hRU (Metric.closedBall_subset_ball hδR hz)
    set W := Metric.ball x0 (3 * δ) with hW
    have hWK : W ⊆ K := Metric.ball_subset_closedBall
    set ut : R2 → ℂ := K.indicator u with hut
    have hut_eq : ∀ z ∈ W, ut z = u z := fun z hz => indicator_of_mem (hWK hz) u
    have hutc : ContinuousOn ut W :=
      (hc.mono (hWK.trans hKU)).congr fun z hz => hut_eq z hz
    obtain ⟨M, hM⟩ := (isCompact_closedBall x0 (3 * δ)).exists_bound_of_continuousOn (hc.mono hKU)
    have hutM : ∀ z, ‖ut z‖ ≤ M := by
      intro z
      by_cases hz : z ∈ K
      · rw [hut, indicator_of_mem hz]; exact hM z hz
      · rw [hut, indicator_of_notMem hz, norm_zero]
        exact (norm_nonneg _).trans (hM x0 (Metric.mem_closedBall_self (by linarith)))
    have hutI : Integrable ut := by
      rw [hut, integrable_indicator_iff measurableSet_closedBall]
      exact (hc.mono hKU).integrableOn_compact (isCompact_closedBall _ _)
    have weakW : ∀ a : ℂ, ∀ φ : R2 → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ W →
        ∫ x, (a * ut x) * (Laplacian.laplacian φ x + ((k : ℂ) ^ 2) * φ x) = 0 := by
      intro a φ h1 h2 h3
      have e : ∀ x, (a * ut x) * (Laplacian.laplacian φ x + ((k : ℂ) ^ 2) * φ x) =
          a * (u x * (Laplacian.laplacian φ x + ((k : ℂ) ^ 2) * φ x)) := by
        intro x
        by_cases hx : x ∈ tsupport φ
        · rw [hut_eq x (h3 hx)]; ring
        · rw [lap_zero_off φ x hx, image_eq_zero_of_notMem_tsupport hx]; ring
      simp_rw [e]
      rw [integral_const_mul, hw φ h1 h2 (h3.trans (hWK.trans hKU)), mul_zero]
    have hδ2 : 0 < δ ^ 2 := pow_pos hδp 2
    let ψ : ContDiffBump (0 : ℝ) := ⟨δ ^ 2 / 4, δ ^ 2 / 2, by positivity, by linarith⟩
    have ψ_zero : ∀ s : ℝ, δ ^ 2 ≤ s → ψ s = 0 := by
      intro s hs
      apply ψ.zero_of_le_dist
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
      show δ ^ 2 / 2 ≤ s
      linarith
    have ρ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : R2 => ψ (‖y‖ ^ 2)) :=
      ψ.contDiff.comp (contDiff_norm_sq ℝ)
    have ρ_zero : ∀ y : R2, δ ≤ ‖y‖ → ψ (‖y‖ ^ 2) = 0 := fun y hy =>
      ψ_zero _ (pow_le_pow_left₀ hδp.le hy 2)
    have ρ_nn : ∀ y : R2, 0 ≤ ψ (‖y‖ ^ 2) := fun y => ψ.nonneg
    have ρ_cont : Continuous (fun y : R2 => ψ (‖y‖ ^ 2)) := ρ_cd.continuous
    have ρ_hcs : HasCompactSupport (fun y : R2 => ψ (‖y‖ ^ 2)) :=
      HasCompactSupport.intro (isCompact_closedBall (0 : R2) δ) fun y hy => ρ_zero y (by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy; exact hy.le)
    have ρ_int : Integrable (fun y : R2 => ψ (‖y‖ ^ 2)) := ρ_cont.integrable_of_hasCompactSupport ρ_hcs
    have ρ_pos : 0 < ∫ y : R2, ψ (‖y‖ ^ 2) := by
      rw [integral_pos_iff_support_of_nonneg (fun y => ρ_nn y) ρ_int]
      refine lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : R2) (half_pos hδp)) (measure_mono ?_)
      intro y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      have h1 : ψ (‖y‖ ^ 2) = 1 := by
        apply ψ.one_of_mem_closedBall
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
        show ‖y‖ ^ 2 ≤ δ ^ 2 / 4
        have : ‖y‖ ^ 2 ≤ (δ / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy.le 2
        nlinarith
      rw [Function.mem_support, h1]; exact one_ne_zero
    obtain ⟨c, hc0, hcm⟩ := hmean δ hδp (min_le_right _ _) ψ ψ.contDiff (fun s => ψ.nonneg)
      ψ_zero ρ_pos
    let ρn : ℕ → ContDiffBump (0 : R2) := fun n => ⟨δ / (2 * ((n : ℝ) + 2)), δ / ((n : ℝ) + 2),
      by positivity, by
        have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        rw [div_lt_div_iff_of_pos_left hδp (by positivity) this]; linarith⟩
    have hρn : Tendsto (fun n => (ρn n).rOut) atTop (𝓝 0) := by
      show Tendsto (fun n : ℕ => δ / ((n : ℝ) + 2)) atTop (𝓝 0)
      exact tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    have hrn : ∀ n, (ρn n).rOut ≤ δ / 2 := fun n => by
      show δ / ((n : ℝ) + 2) ≤ δ / 2
      exact div_le_div_of_nonneg_left hδp.le (by norm_num)
        (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
    set wn : ℕ → R2 → ℂ := fun n x => ∫ y, ((ρn n).normed volume y : ℂ) * ut (x - y) with hwn
    have wn_lim : ∀ z ∈ W, Tendsto (fun n => wn n z) atTop (𝓝 (ut z)) := by
      intro z hz
      have := ContDiffBump.convolution_tendsto_right (μ := volume) (φ := ρn)
        (g := fun _ => ut) (k := fun _ => z) hρn
        (Eventually.of_forall fun _ => hutI.aestronglyMeasurable)
        ((hutc.continuousAt (Metric.isOpen_ball.mem_nhds hz)).tendsto.comp tendsto_snd)
        tendsto_const_nhds
      simpa only [conv_eq] using this
    have wn_cl : ∀ n, ContDiffOn ℝ 2 (wn n) (Metric.ball x0 (2 * δ)) ∧
        IsHelmholtzOn (Metric.ball x0 (2 * δ)) k (wn n) := by
      intro n
      have hut1 : ∀ φ : R2 → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ W →
          ∫ x, ut x * (Laplacian.laplacian φ x + ((k : ℂ) ^ 2) * φ x) = 0 := fun φ h1 h2 h3 => by
        simpa using weakW 1 φ h1 h2 h3
      obtain ⟨h1, h2⟩ := helmholtz_mollify_classical_gen k W Metric.isOpen_ball ut hutc hut1
        ((ρn n).normed volume) ((ρn n).contDiff_normed) (ρn n).rOut (ρn n).rOut_pos (fun y hy => by
          rw [← Function.notMem_support, (ρn n).support_normed_eq, Metric.mem_ball, dist_zero_right]
          exact not_lt.mpr hy)
      have hsub : Metric.ball x0 (2 * δ) ⊆ {x | Metric.closedBall x (ρn n).rOut ⊆ W} := by
        intro x hx z hz
        rw [Metric.mem_closedBall] at hz
        rw [Metric.mem_ball] at hx
        rw [hW, Metric.mem_ball]
        have := hrn n
        calc dist z x0 ≤ dist z x + dist x x0 := dist_triangle _ _ _
          _ < 3 * δ := by linarith
      exact ⟨h1.mono hsub, fun x hx => h2 x (hsub hx)⟩
    have ball_sub : ∀ x ∈ Metric.ball x0 δ, Metric.closedBall x δ ⊆ Metric.ball x0 (2 * δ) := by
      intro x hx z hz
      rw [Metric.mem_closedBall] at hz
      rw [Metric.mem_ball] at hx ⊢
      calc dist z x0 ≤ dist z x + dist x x0 := dist_triangle _ _ _
          _ < 2 * δ := by linarith
    have mv : ∀ n, ∀ x ∈ Metric.ball x0 δ,
        ∫ y, (ψ (‖y‖ ^ 2) : ℂ) * wn n (x - y) = c * wn n x := fun n x hx =>
      hcm (Metric.ball x0 (2 * δ)) (wn n) Metric.isOpen_ball (wn_cl n).1 (wn_cl n).2 x
        (ball_sub x hx)
    have wnM : ∀ n z, ‖wn n z‖ ≤ M := by
      intro n z
      calc ‖wn n z‖ ≤ ∫ y, ‖((ρn n).normed volume y : ℂ) * ut (z - y)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y, (ρn n).normed volume y * M := by
            apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              ((ρn n).integrable_normed.mul_const M)
            refine Eventually.of_forall fun y => ?_
            dsimp only
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ((ρn n).nonneg_normed y)]
            exact mul_le_mul_of_nonneg_left (hutM _) ((ρn n).nonneg_normed y)
        _ = M := by rw [integral_mul_const, (ρn n).integral_normed, one_mul]
    have wn_cont : ∀ n, Continuous (wn n) := by
      intro n
      have := ((ρn n).hasCompactSupport_normed (μ := volume)).continuous_convolution_left
        (ContinuousLinearMap.lsmul ℝ ℝ) (ρn n).continuous_normed hutI.locallyIntegrable
      have e : wn n = (ρn n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ut := by
        funext x; rw [conv_eq]
      rw [e]; exact this
    have hxW : ∀ x ∈ Metric.ball x0 δ, x ∈ W := fun x hx => by
      rw [Metric.mem_ball] at hx; rw [hW, Metric.mem_ball]; linarith
    have lhs_lim : ∀ x ∈ Metric.ball x0 δ,
        Tendsto (fun n => ∫ y, (ψ (‖y‖ ^ 2) : ℂ) * wn n (x - y)) atTop
          (𝓝 (∫ y, (ψ (‖y‖ ^ 2) : ℂ) * ut (x - y))) := by
      intro x hx
      refine tendsto_integral_of_dominated_convergence (fun y => ψ (‖y‖ ^ 2) * M)
        (fun n => ?_) (ρ_int.mul_const M)
        (fun n => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
      · exact ((Complex.continuous_ofReal.comp ρ_cont).mul
          ((wn_cont n).comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ρ_nn y)]
        exact mul_le_mul_of_nonneg_left (wnM n _) (ρ_nn y)
      · by_cases hy : y ∈ Metric.ball (0 : R2) δ
        · apply Tendsto.const_mul
          apply wn_lim
          rw [Metric.mem_ball] at hx hy
          rw [dist_zero_right] at hy
          rw [hW, Metric.mem_ball]
          calc dist (x - y) x0 ≤ dist (x - y) x + dist x x0 := dist_triangle _ _ _
            _ = ‖y‖ + dist x x0 := by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
            _ < 3 * δ := by linarith
        · have : ψ (‖y‖ ^ 2) = 0 := by
            apply ρ_zero
            rw [Metric.mem_ball, dist_zero_right, not_lt] at hy; exact hy
          simp [this]
    have hcl := helmholtz_mollify_classical_gen k W Metric.isOpen_ball (fun z => c⁻¹ * ut z)
      (continuousOn_const.mul hutc) (fun φ h1 h2 h3 => weakW c⁻¹ φ h1 h2 h3)
      (fun y => ψ (‖y‖ ^ 2)) ρ_cd δ hδp ρ_zero
    have hsub : Metric.ball x0 δ ⊆ {x | Metric.closedBall x δ ⊆ W} := fun x hx =>
      (ball_sub x hx).trans (Metric.ball_subset_ball (by linarith))
    refine ⟨δ, hδp, fun x => ∫ y, (ψ (‖y‖ ^ 2) : ℂ) * (c⁻¹ * ut (x - y)),
      hcl.1.mono hsub, fun x hx => hcl.2 x (hsub hx), ?_⟩
    intro x hx
    have h1 := tendsto_nhds_unique (lhs_lim x hx)
      (((wn_lim x (hxW x hx)).const_mul c).congr fun n => (mv n x hx).symm)
    rw [← hut_eq x (hxW x hx)]
    have e : (fun y => (ψ (‖y‖ ^ 2) : ℂ) * (c⁻¹ * ut (x - y))) =
        fun y => c⁻¹ * ((ψ (‖y‖ ^ 2) : ℂ) * ut (x - y)) := by
      funext y; ring
    simp only [e]
    rw [integral_const_mul, h1, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
  constructor
  · apply contDiffOn_of_locally_contDiffOn
    intro x hx
    obtain ⟨r, hr, g, hg1, -, hg3⟩ := loc x hx
    exact ⟨Metric.ball x r, Metric.isOpen_ball, Metric.mem_ball_self hr,
      (hg1.mono inter_subset_right).congr fun z hz => hg3 z hz.2⟩
  · intro x hx
    obtain ⟨r, hr, g, -, hg2, hg3⟩ := loc x hx
    have hev : u =ᶠ[𝓝 x] g := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with z hz
      exact hg3 z hz
    rw [(laplacian_congr_nhds hev).eq_of_nhds, hg3 x (Metric.mem_ball_self hr)]
    exact hg2 x (Metric.mem_ball_self hr)
