-- Prove2me | solution 1 for Arxiv1801_00461.kramers_kronig_omega_permittivity
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T22:02:38.175492+00:00
-- url     : https://prove2.me/submissions/407b7276-cb2e-47fb-bfc7-c866d77404a6

import Mathlib
import Definitions.hex_02.hex_70.Def_Arxiv1801_00461_Basic
import Theorems.hex_d2.hex_74.Thm_Arxiv1801_00461_kramers_kronig_conductivity
import Theorems.hex_f0.hex_86.Thm_Arxiv1801_00461_omega_permDev_lower_half_plane

open MeasureTheory Filter Topology Arxiv1801_00461

/-! ### Part 1: Bounds and continuity for `permDev` -/

private lemma norm_exp_neg_I_mul_of_im_nonpos {ω : ℂ} (hω : ω.im ≤ 0) {τ : ℝ} (hτ : 0 < τ) :
    ‖Complex.exp (-(Complex.I * ω * τ))‖ ≤ 1 := by
  rw [Complex.norm_exp]
  have hre : (-(Complex.I * ω * (τ : ℂ))).re = ω.im * τ := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hω hτ.le)

private lemma integrableOn_permDev_integrand (eps0 : ℝ) (chi : ℝ → ℝ)
    (hchi : IntegrableOn chi (Set.Ioi 0)) {ω : ℂ} (hω : ω.im ≤ 0) :
    IntegrableOn (fun τ : ℝ => ((eps0 * chi τ : ℝ) : ℂ) * Complex.exp (-(Complex.I * ω * τ)))
      (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun τ : ℝ => |eps0| * |chi τ|) (Set.Ioi 0) :=
    (hchi.norm).const_mul |eps0|
  refine Integrable.mono' hdom ?_ ?_
  · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hchi.aestronglyMeasurable.const_mul eps0)).mul
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).neg)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    calc ‖((eps0 * chi τ : ℝ) : ℂ) * Complex.exp (-(Complex.I * ω * τ))‖
        = |eps0| * |chi τ| * ‖Complex.exp (-(Complex.I * ω * τ))‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      _ ≤ |eps0| * |chi τ| * 1 := by
          gcongr
          exact norm_exp_neg_I_mul_of_im_nonpos hω hτ
      _ = |eps0| * |chi τ| := mul_one _

private lemma norm_permDev_le (eps0 : ℝ) (chi : ℝ → ℝ) (hchi : IntegrableOn chi (Set.Ioi 0))
    {ω : ℂ} (hω : ω.im ≤ 0) :
    ‖permDev eps0 chi ω‖ ≤ ∫ τ in Set.Ioi (0 : ℝ), |eps0| * |chi τ| := by
  unfold permDev causalFT
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_ae (integrableOn_permDev_integrand eps0 chi hchi hω).norm
    ((hchi.norm).const_mul |eps0|) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  calc ‖((eps0 * chi τ : ℝ) : ℂ) * Complex.exp (-(Complex.I * ω * τ))‖
      = |eps0| * |chi τ| * ‖Complex.exp (-(Complex.I * ω * τ))‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    _ ≤ |eps0| * |chi τ| * 1 := by
        gcongr
        exact norm_exp_neg_I_mul_of_im_nonpos hω hτ
    _ = |eps0| * |chi τ| := mul_one _

private lemma continuousOn_permDev (eps0 : ℝ) (chi : ℝ → ℝ)
    (hchi : IntegrableOn chi (Set.Ioi 0)) :
    ContinuousOn (permDev eps0 chi) {ω : ℂ | ω.im ≤ 0} := by
  have hdom : IntegrableOn (fun τ : ℝ => |eps0| * |chi τ|) (Set.Ioi 0) :=
    (hchi.norm).const_mul |eps0|
  refine continuousOn_of_dominated (bound := fun τ : ℝ => |eps0| * |chi τ|) ?_ ?_ hdom ?_
  · intro ω _
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hchi.aestronglyMeasurable.const_mul eps0)).mul
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).neg)).aestronglyMeasurable
  · intro ω hω
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    calc ‖((eps0 * chi τ : ℝ) : ℂ) * Complex.exp (-(Complex.I * ω * τ))‖
        = |eps0| * |chi τ| * ‖Complex.exp (-(Complex.I * ω * τ))‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      _ ≤ |eps0| * |chi τ| * 1 := by
          gcongr
          exact norm_exp_neg_I_mul_of_im_nonpos hω hτ
      _ = |eps0| * |chi τ| := mul_one _
  · refine Filter.Eventually.of_forall fun τ => ?_
    exact (continuous_const.mul
      (Complex.continuous_exp.comp
        (((continuous_const.mul continuous_id).mul continuous_const).neg))).continuousOn

/-! ### Part 2: Phragmén–Lindelöf maximum principle and uniform decay in the lower half-plane -/

private lemma sq_norm_one_add_I_mul {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hw : w.im ≤ 0) :
    1 + ε ^ 2 * ‖w‖ ^ 2 ≤ ‖(1 : ℂ) + Complex.I * (ε : ℂ) * w‖ ^ 2 := by
  have hre : ((1 : ℂ) + Complex.I * (ε : ℂ) * w).re = 1 - ε * w.im := by
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have him : ((1 : ℂ) + Complex.I * (ε : ℂ) * w).im = ε * w.re := by
    simp [Complex.mul_re, Complex.mul_im]
  have hsq1 : ‖(1 : ℂ) + Complex.I * (ε : ℂ) * w‖ ^ 2 = (1 - ε * w.im) ^ 2 + (ε * w.re) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    ring
  have hsq2 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hsq1, hsq2]
  have hnonneg : 0 ≤ -(2 * ε * w.im) := by nlinarith
  nlinarith

private lemma norm_le_of_lhp_linear_growth {H : ℂ → ℂ} {C M : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hdiff : DifferentiableOn ℂ H {z : ℂ | z.im < 0})
    (hcont : ContinuousOn H {z : ℂ | z.im ≤ 0})
    (hgrow : ∀ z : ℂ, z.im ≤ 0 → ‖H z‖ ≤ M * (1 + ‖z‖))
    (hreal : ∀ x : ℝ, ‖H x‖ ≤ C) :
    ∀ z : ℂ, z.im ≤ 0 → ‖H z‖ ≤ C := by
  intro z hz
  rcases eq_or_lt_of_le hz with hzero | hneg
  · have hz_eq : z = (z.re : ℂ) := by
      apply Complex.ext <;> simp [hzero]
    rw [hz_eq]
    exact hreal z.re
  · refine le_of_forall_pos_le_add fun η hη => ?_
    set C' : ℝ := C + η
    have hC' : 0 < C' := by linarith
    have hstep : ∀ ε : ℝ, 0 < ε → ‖H z / ((1 : ℂ) + Complex.I * (ε : ℂ) * z) ^ 2‖ ≤ C' := by
      intro ε hε
      let Hε : ℂ → ℂ := fun w => H w / ((1 : ℂ) + Complex.I * (ε : ℂ) * w) ^ 2
      have hden_ne : ∀ w : ℂ, w.im ≤ 0 → ((1 : ℂ) + Complex.I * (ε : ℂ) * w) ^ 2 ≠ 0 := by
        intro w hw
        have hpos : 0 < ‖(1 : ℂ) + Complex.I * (ε : ℂ) * w‖ ^ 2 := by
          have := sq_norm_one_add_I_mul hε hw
          nlinarith [sq_nonneg (ε * ‖w‖)]
        exact pow_ne_zero 2 (norm_pos_iff.mp (by nlinarith [norm_nonneg ((1 : ℂ) + Complex.I * (ε : ℂ) * w)]))
      set R : ℝ := max (max ‖z‖ 1) (2 * M / (ε ^ 2 * C')) + 1
      have hR_gt_z : ‖z‖ < R := by
        have := le_max_left (max ‖z‖ 1) (2 * M / (ε ^ 2 * C'))
        have := le_max_left ‖z‖ 1
        linarith
      have hR_gt_1 : 1 < R := by
        have := le_max_left (max ‖z‖ 1) (2 * M / (ε ^ 2 * C'))
        have := le_max_right ‖z‖ 1
        linarith
      have hR_pos : 0 < R := by linarith
      have hR_gt_M : 2 * M / (ε ^ 2 * C') < R := by
        have := le_max_right (max ‖z‖ 1) (2 * M / (ε ^ 2 * C'))
        linarith
      let U : Set ℂ := Set.Ioo (-R) R ×ℂ Set.Ioo (-R) 0
      have hU_bdd : Bornology.IsBounded U :=
        (Metric.isBounded_Ioo (-R) R).reProdIm (Metric.isBounded_Ioo (-R) 0)
      have hclU : closure U = Set.Icc (-R) R ×ℂ Set.Icc (-R) 0 := by
        unfold U
        rw [Complex.closure_reProdIm, closure_Ioo (by linarith), closure_Ioo (by linarith)]
      have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
      have hU_sub_lt : U ⊆ {w : ℂ | w.im < 0} := fun w hw => hw.2.2
      have hclU_sub_le : closure U ⊆ {w : ℂ | w.im ≤ 0} := by
        rw [hclU]
        exact fun w hw => hw.2.2
      have hHε_diff : DifferentiableOn ℂ Hε U := by
        refine (hdiff.mono hU_sub_lt).div ?_ (fun w hw => hden_ne w (hU_sub_lt hw).le)
        exact ((differentiable_const (1 : ℂ)).add
          ((differentiable_const (Complex.I * (ε : ℂ))).mul differentiable_id)).pow 2 |>.differentiableOn
      have hHε_cont : ContinuousOn Hε (closure U) := by
        refine (hcont.mono hclU_sub_le).div ?_ (fun w hw => hden_ne w (hclU_sub_le hw))
        exact (by fun_prop : Continuous fun w : ℂ => ((1 : ℂ) + Complex.I * (ε : ℂ) * w) ^ 2).continuousOn
      have hz_mem : z ∈ closure U := by
        rw [hclU]
        have hre_le : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
        have him_le : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
        rw [abs_le] at hre_le him_le
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, hz⟩⟩
      have hfront : ∀ w ∈ frontier U, ‖Hε w‖ ≤ C' := by
        intro w hw
        have hw_cl : w ∈ closure U := hw.1
        have hw_not_U : w ∉ U := by
          rw [← hU_open.interior_eq]
          exact hw.2
        have hw_im : w.im ≤ 0 := hclU_sub_le hw_cl
        have hsq := sq_norm_one_add_I_mul hε hw_im
        have hnorm_sq : ‖((1 : ℂ) + Complex.I * (ε : ℂ) * w) ^ 2‖ =
            ‖(1 : ℂ) + Complex.I * (ε : ℂ) * w‖ ^ 2 := norm_pow _ 2
        by_cases hw0 : w.im = 0
        · have hw_real : w = (w.re : ℂ) := by
            apply Complex.ext <;> simp [hw0]
          dsimp only [Hε]
          rw [norm_div, hnorm_sq]
          have hge1 : 1 ≤ ‖(1 : ℂ) + Complex.I * (ε : ℂ) * w‖ ^ 2 := by
            nlinarith [sq_nonneg (ε * ‖w‖)]
          calc ‖H w‖ / ‖(1 : ℂ) + Complex.I * (ε : ℂ) * w‖ ^ 2
              ≤ ‖H w‖ / 1 := div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hge1
            _ = ‖H (w.re : ℂ)‖ := by rw [div_one, ← hw_real]
            _ ≤ C := hreal w.re
            _ ≤ C' := by linarith
        · have hw_big : R ≤ ‖w‖ := by
            rw [hclU] at hw_cl
            have h1 : w.re = -R ∨ w.re = R ∨ w.im = -R := by
              by_contra hnone
              push_neg at hnone
              rcases hnone with ⟨h1, h2, h3⟩
              have hlt1 : -R < w.re := lt_of_le_of_ne hw_cl.1.1 (Ne.symm h1)
              have hlt2 : w.re < R := lt_of_le_of_ne hw_cl.1.2 h2
              have hlt3 : -R < w.im := lt_of_le_of_ne hw_cl.2.1 (Ne.symm h3)
              have hlt4 : w.im < 0 := lt_of_le_of_ne hw_cl.2.2 hw0
              exact hw_not_U ⟨⟨hlt1, hlt2⟩, ⟨hlt3, hlt4⟩⟩
            rcases h1 with hre1 | hre2 | him1
            · have := Complex.abs_re_le_norm w
              rw [hre1, abs_neg, abs_of_pos hR_pos] at this
              exact this
            · have := Complex.abs_re_le_norm w
              rw [hre2, abs_of_pos hR_pos] at this
              exact this
            · have := Complex.abs_im_le_norm w
              rw [him1, abs_neg, abs_of_pos hR_pos] at this
              exact this
          have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le hR_pos hw_big
          have hden_ge : ε ^ 2 * ‖w‖ ^ 2 ≤ ‖(1 : ℂ) + Complex.I * (ε : ℂ) * w‖ ^ 2 := by linarith
          dsimp only [Hε]
          rw [norm_div, hnorm_sq]
          have hnum : ‖H w‖ ≤ 2 * M * ‖w‖ := by
            have hg := hgrow w hw_im
            have h1w : 1 + ‖w‖ ≤ 2 * ‖w‖ := by linarith
            calc ‖H w‖ ≤ M * (1 + ‖w‖) := hg
              _ ≤ M * (2 * ‖w‖) := mul_le_mul_of_nonneg_left h1w hM
              _ = 2 * M * ‖w‖ := by ring
          calc ‖H w‖ / ‖(1 : ℂ) + Complex.I * (ε : ℂ) * w‖ ^ 2
              ≤ (2 * M * ‖w‖) / (ε ^ 2 * ‖w‖ ^ 2) :=
                div_le_div₀ (by positivity) hnum (by positivity) hden_ge
            _ = 2 * M / (ε ^ 2 * ‖w‖) := by
                field_simp [hw_pos.ne', hε.ne']
            _ ≤ 2 * M / (ε ^ 2 * R) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (mul_le_mul_of_nonneg_left hw_big (sq_nonneg ε))
            _ ≤ C' := by
                rw [div_le_iff₀ (by positivity)]
                have hmul : 2 * M < R * (ε ^ 2 * C') := by
                  rwa [div_lt_iff₀ (by positivity)] at hR_gt_M
                linarith
      exact Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd ⟨hHε_diff, hHε_cont⟩ hfront hz_mem
    have hlim : Tendsto (fun ε : ℝ => ‖H z / ((1 : ℂ) + Complex.I * (ε : ℂ) * z) ^ 2‖)
        (𝓝[>] (0 : ℝ)) (𝓝 ‖H z‖) := by
      have hc : ContinuousAt (fun ε : ℝ => ‖H z / ((1 : ℂ) + Complex.I * (ε : ℂ) * z) ^ 2‖) 0 := by
        have hden : ((1 : ℂ) + Complex.I * ((0 : ℝ) : ℂ) * z) ^ 2 ≠ 0 := by norm_num
        exact ((continuousAt_const.div
          (((continuousAt_const.add
            ((continuousAt_const.mul Complex.continuous_ofReal.continuousAt).mul continuousAt_const)).pow 2))
          hden)).norm
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto hlim (by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact hstep ε hε)

private lemma uniform_decay_lhp {G : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hdiff : DifferentiableOn ℂ G {z : ℂ | z.im < 0})
    (hcont : ContinuousOn G {z : ℂ | z.im ≤ 0})
    (hgrow : ∀ z : ℂ, z.im ≤ 0 → ‖G z‖ ≤ M * (1 + ‖z‖))
    (hdecay : Tendsto (fun x : ℝ => G x) (cocompact ℝ) (𝓝 0)) :
    ∀ δ : ℝ, 0 < δ → ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ z : ℂ, z.im ≤ 0 → R₀ ≤ ‖z‖ → ‖G z‖ ≤ δ := by
  -- First, G is bounded on ℝ
  have hreal_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, ‖G x‖ ≤ B := by
    have hball : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 zero_lt_one
    have hev := hdecay.eventually hball
    rcases Filter.mem_cocompact.mp hev with ⟨K, hK, hKout⟩
    have hK_bdd : Bornology.IsBounded K := hK.isBounded
    rcases hK_bdd.subset_closedBall (0 : ℝ) with ⟨A, hA⟩
    let A' : ℝ := max A 1
    have hcont_real : Continuous (fun x : ℝ => ‖G x‖) := by
      have hc : Continuous (fun x : ℝ => G x) :=
        hcont.comp_continuous Complex.continuous_ofReal (fun x => by simp)
      exact hc.norm
    have hcompact : IsCompact (Set.Icc (-A') A') := isCompact_Icc
    have hne : (Set.Icc (-A') A').Nonempty := ⟨0, by simp [A']⟩
    rcases hcompact.exists_isMaxOn hne hcont_real.continuousOn with ⟨x₀, _, hx₀⟩
    refine ⟨max ‖G x₀‖ 1, by positivity, fun x => ?_⟩
    by_cases hx : x ∈ Set.Icc (-A') A'
    · exact (hx₀ hx).trans (le_max_left _ _)
    · have hnotK : x ∉ K := by
        intro hxK
        have hmem := hA hxK
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hmem
        have : A ≤ A' := le_max_left A 1
        exact hx ⟨by linarith, by linarith⟩
      have hlt : ‖G x‖ < 1 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hKout hnotK
      exact hlt.le.trans (le_max_right _ _)
  rcases hreal_bdd with ⟨B, hB0, hB⟩
  -- Global bound ‖G z‖ ≤ B on the closed lower half-plane
  have hglobal : ∀ z : ℂ, z.im ≤ 0 → ‖G z‖ ≤ B :=
    norm_le_of_lhp_linear_growth hB0 hM hdiff hcont hgrow hB
  intro δ hδ
  by_cases hBsmall : B ≤ δ / 2
  · refine ⟨1, zero_lt_one, fun z hz _ => ?_⟩
    exact (hglobal z hz).trans (by linarith)
  · push_neg at hBsmall
    have hBpos : 0 < B := by linarith
    -- Choose A ≥ 1 such that |x| ≥ A → ‖G x‖ ≤ δ / 2
    have hA_exists : ∃ A : ℝ, 1 ≤ A ∧ ∀ x : ℝ, A ≤ |x| → ‖G x‖ ≤ δ / 2 := by
      have hball : Metric.ball (0 : ℂ) (δ / 2) ∈ 𝓝 (0 : ℂ) :=
        Metric.ball_mem_nhds 0 (half_pos hδ)
      have hev := hdecay.eventually hball
      rcases Filter.mem_cocompact.mp hev with ⟨K, hK, hKout⟩
      rcases hK.isBounded.subset_closedBall (0 : ℝ) with ⟨A₀, hA₀⟩
      refine ⟨max A₀ 0 + 1, by linarith [le_max_right A₀ 0], fun x hx => ?_⟩
      have hnotK : x ∉ K := by
        intro hxK
        have hmem := hA₀ hxK
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
        have := le_max_left A₀ 0
        linarith
      have hlt : ‖G x‖ < δ / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hKout hnotK
      exact hlt.le
    rcases hA_exists with ⟨A, hA1, hA⟩
    have hApos : 0 < A := by linarith
    set c : ℝ := Real.log (2 * B / δ)
    have hratio_gt : 1 < 2 * B / δ := by
      rw [one_lt_div hδ]
      linarith
    have hc_pos : 0 < c := Real.log_pos hratio_gt
    -- Barrier g(z) = 2 * A / (A + I * z)
    let g : ℂ → ℂ := fun z => (2 * (A : ℂ)) / ((A : ℂ) + Complex.I * z)
    have hden_ne : ∀ z : ℂ, z.im ≤ 0 → (A : ℂ) + Complex.I * z ≠ 0 := by
      intro z hz h0
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_sub, Complex.zero_re] at hre
      linarith
    have hgre_pos : ∀ z : ℂ, z.im ≤ 0 → 0 < (g z).re := by
      intro z hz
      set w : ℂ := (A : ℂ) + Complex.I * z
      have hw_re : w.re = A - z.im := by
        simp [w, Complex.mul_re]
        ring
      have hw_ne : w ≠ 0 := hden_ne z hz
      have hnsq : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw_ne
      have hre : (g z).re = 2 * A * (A - z.im) / Complex.normSq w := by
        dsimp only [g]
        rw [div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Complex.inv_im]
        have h2re : (2 * (A : ℂ)).re = 2 * A := by simp
        have h2im : (2 * (A : ℂ)).im = 0 := by simp
        rw [h2re, h2im, hw_re]
        ring
      rw [hre]
      have : 0 < A - z.im := by linarith
      positivity
    have hgre_ge_one : ∀ x : ℝ, |x| ≤ A → 1 ≤ (g x).re := by
      intro x hx
      set w : ℂ := (A : ℂ) + Complex.I * (x : ℂ)
      have hw_re : w.re = A := by simp [w, Complex.mul_re]
      have hw_im : w.im = x := by simp [w, Complex.mul_im]
      have hnsq : Complex.normSq w = A ^ 2 + x ^ 2 := by
        rw [Complex.normSq_apply, hw_re, hw_im]
        ring
      have hre : (g x).re = 2 * A ^ 2 / (A ^ 2 + x ^ 2) := by
        dsimp only [g]
        rw [div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Complex.inv_im]
        have h2re : (2 * (A : ℂ)).re = 2 * A := by simp
        have h2im : (2 * (A : ℂ)).im = 0 := by simp
        rw [h2re, h2im, hw_re, hnsq]
        ring
      rw [hre, one_le_div (by positivity)]
      have hxsq : x ^ 2 ≤ A ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
      linarith
    -- Apply Phragmén–Lindelöf to H(z) = G(z) * exp (-c * g(z))
    let H : ℂ → ℂ := fun z => G z * Complex.exp (-(c : ℂ) * g z)
    have hH_diff : DifferentiableOn ℂ H {z : ℂ | z.im < 0} := by
      refine hdiff.mul ?_
      refine DifferentiableOn.cexp ?_
      refine (differentiableOn_const (-(c : ℂ))).mul ?_
      exact (differentiableOn_const (2 * (A : ℂ))).div
        ((differentiableOn_const (A : ℂ)).add
          ((differentiableOn_const Complex.I).mul differentiableOn_id))
        (fun z hz => hden_ne z hz.le)
    have hH_cont : ContinuousOn H {z : ℂ | z.im ≤ 0} := by
      refine hcont.mul ?_
      refine ContinuousOn.cexp ?_
      refine continuousOn_const.mul ?_
      exact continuousOn_const.div
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        (fun z hz => hden_ne z hz)
    have hH_grow : ∀ z : ℂ, z.im ≤ 0 → ‖H z‖ ≤ B * (1 + ‖z‖) := by
      intro z hz
      have hexp_le : ‖Complex.exp (-(c : ℂ) * g z)‖ ≤ 1 := by
        rw [Complex.norm_exp]
        have hre : (-(c : ℂ) * g z).re = -(c * (g z).re) := by
          simp [Complex.mul_re]
        rw [hre]
        exact Real.exp_le_one_iff.mpr (by nlinarith [hgre_pos z hz])
      calc ‖H z‖ = ‖G z‖ * ‖Complex.exp (-(c : ℂ) * g z)‖ := norm_mul _ _
        _ ≤ B * 1 := mul_le_mul (hglobal z hz) hexp_le (norm_nonneg _) hB0
        _ = B := mul_one _
        _ ≤ B * (1 + ‖z‖) := by nlinarith [norm_nonneg z]
    have hH_real : ∀ x : ℝ, ‖H x‖ ≤ δ / 2 := by
      intro x
      have hre : (-(c : ℂ) * g x).re = -(c * (g x).re) := by simp [Complex.mul_re]
      by_cases hx : A ≤ |x|
      · have hexp_le : ‖Complex.exp (-(c : ℂ) * g x)‖ ≤ 1 := by
          rw [Complex.norm_exp, hre]
          exact Real.exp_le_one_iff.mpr (by nlinarith [hgre_pos x (by simp)])
        calc ‖H x‖ = ‖G x‖ * ‖Complex.exp (-(c : ℂ) * g x)‖ := norm_mul _ _
          _ ≤ (δ / 2) * 1 := mul_le_mul (hA x hx) hexp_le (norm_nonneg _) (by positivity)
          _ = δ / 2 := mul_one _
      · push_neg at hx
        have hge1 := hgre_ge_one x hx.le
        have hexp_le : Real.exp (-(c * (g x).re)) ≤ δ / (2 * B) := by
          have h1 : -(c * (g x).re) ≤ -c := by nlinarith
          calc Real.exp (-(c * (g x).re)) ≤ Real.exp (-c) := Real.exp_le_exp.mpr h1
            _ = (Real.exp c)⁻¹ := Real.exp_neg c
            _ = (2 * B / δ)⁻¹ := by rw [Real.exp_log (by positivity)]
            _ = δ / (2 * B) := by field_simp [hBpos.ne', hδ.ne']
        calc ‖H x‖ = ‖G x‖ * Real.exp (-(c * (g x).re)) := by
              rw [norm_mul, Complex.norm_exp, hre]
          _ ≤ B * (δ / (2 * B)) :=
              mul_le_mul (hB x) hexp_le (Real.exp_pos _).le hB0
          _ = δ / 2 := by field_simp [hBpos.ne']
    have hH_lhp : ∀ z : ℂ, z.im ≤ 0 → ‖H z‖ ≤ δ / 2 :=
      norm_le_of_lhp_linear_growth (by positivity) hB0 hH_diff hH_cont hH_grow hH_real
    -- Now pick R₀ large enough so exp (c * (g z).re) ≤ 2 for ‖z‖ ≥ R₀
    set R₀ : ℝ := max (2 * A) (4 * A * c / Real.log 2) + 1
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨R₀, by linarith [le_max_left (2 * A) (4 * A * c / Real.log 2)], fun z hz hR => ?_⟩
    have hR_ge_2A : 2 * A ≤ ‖z‖ := by
      have := le_max_left (2 * A) (4 * A * c / Real.log 2)
      linarith
    have hR_ge_log : 4 * A * c / Real.log 2 ≤ ‖z‖ := by
      have := le_max_right (2 * A) (4 * A * c / Real.log 2)
      linarith
    have hz_pos : 0 < ‖z‖ := by linarith
    have hden_lb : ‖z‖ / 2 ≤ ‖(A : ℂ) + Complex.I * z‖ := by
      have htri : ‖Complex.I * z‖ - ‖(A : ℂ)‖ ≤ ‖(A : ℂ) + Complex.I * z‖ := by
        have := norm_sub_norm_le (Complex.I * z) (-(A : ℂ))
        simpa [sub_neg_eq_add, add_comm] using this
      have hIz : ‖Complex.I * z‖ = ‖z‖ := by simp
      have hAnorm : ‖(A : ℂ)‖ = A := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hApos]
      linarith
    have hgre_ub : (g z).re ≤ 4 * A / ‖z‖ := by
      calc (g z).re ≤ |((g z).re)| := le_abs_self _
        _ ≤ ‖g z‖ := Complex.abs_re_le_norm (g z)
        _ = 2 * A / ‖(A : ℂ) + Complex.I * z‖ := by
            dsimp only [g]
            rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos hApos]
        _ ≤ 2 * A / (‖z‖ / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lb
        _ = 4 * A / ‖z‖ := by ring
    have hcu_le : c * (g z).re ≤ Real.log 2 := by
      calc c * (g z).re ≤ c * (4 * A / ‖z‖) := mul_le_mul_of_nonneg_left hgre_ub hc_pos.le
        _ = (4 * A * c) / ‖z‖ := by ring
        _ ≤ Real.log 2 := by
            rw [div_le_iff₀ hz_pos]
            have hmul : 4 * A * c ≤ ‖z‖ * Real.log 2 := by
              rwa [div_le_iff₀ hlog2] at hR_ge_log
            linarith
    have hexp_le_two : Real.exp (c * (g z).re) ≤ 2 := by
      calc Real.exp (c * (g z).re) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hcu_le
        _ = 2 := Real.exp_log two_pos
    have hG_eq : ‖G z‖ = ‖H z‖ * Real.exp (c * (g z).re) := by
      have hre : (-(c : ℂ) * g z).re = -(c * (g z).re) := by simp [Complex.mul_re]
      dsimp only [H]
      rw [norm_mul, Complex.norm_exp, hre, mul_assoc, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, mul_one]
    rw [hG_eq]
    calc ‖H z‖ * Real.exp (c * (g z).re) ≤ (δ / 2) * 2 :=
          mul_le_mul (hH_lhp z hz) hexp_le_two (Real.exp_pos _).le (by positivity)
      _ = δ := by ring

/-! ### Part 3: Rectangle Cauchy theorem implies `∫_{-R}^R permDev → 0` -/

private lemma tendsto_integral_permDev_zero (eps0 : ℝ) (heps0 : 0 < eps0) (chi : ℝ → ℝ)
    (hchi : IntegrableOn chi (Set.Ioi 0))
    (hdecay : Tendsto (fun a : ℝ => (a : ℂ) * permDev eps0 chi a) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun R : ℝ => ∫ x in (-R)..R, permDev eps0 chi x) atTop (𝓝 0) := by
  have hm2 := omega_permDev_lower_half_plane eps0 heps0 chi hchi
  have hG_diff : DifferentiableOn ℂ (fun ω : ℂ => ω * permDev eps0 chi ω) {ω : ℂ | ω.im < 0} :=
    hm2.2.2.1
  have hG_cont : ContinuousOn (fun ω : ℂ => ω * permDev eps0 chi ω) {ω : ℂ | ω.im ≤ 0} :=
    hm2.2.2.2
  set M : ℝ := ∫ τ in Set.Ioi (0 : ℝ), |eps0| * |chi τ|
  have hM : 0 ≤ M := integral_nonneg fun _ => by positivity
  have hG_grow : ∀ z : ℂ, z.im ≤ 0 → ‖z * permDev eps0 chi z‖ ≤ M * (1 + ‖z‖) := by
    intro z hz
    calc ‖z * permDev eps0 chi z‖ = ‖z‖ * ‖permDev eps0 chi z‖ := norm_mul _ _
      _ ≤ ‖z‖ * M := mul_le_mul_of_nonneg_left (norm_permDev_le eps0 chi hchi hz) (norm_nonneg _)
      _ ≤ M * (1 + ‖z‖) := by nlinarith
  have hF_diff : DifferentiableOn ℂ (permDev eps0 chi) {ω : ℂ | ω.im < 0} := by
    have hdiv : DifferentiableOn ℂ (fun ω : ℂ => (ω * permDev eps0 chi ω) / ω) {ω : ℂ | ω.im < 0} :=
      hG_diff.div differentiableOn_id (fun ω hω h0 => by
        have him : ω.im < 0 := hω
        rw [h0, Complex.zero_im] at him
        exact lt_irrefl 0 him)
    refine hdiv.congr fun ω hω => ?_
    have hne : ω ≠ 0 := fun h0 => by
      have him : ω.im < 0 := hω
      rw [h0, Complex.zero_im] at him
      exact lt_irrefl 0 him
    exact (mul_div_cancel_left₀ _ hne).symm
  have hF_cont : ContinuousOn (permDev eps0 chi) {ω : ℂ | ω.im ≤ 0} :=
    continuousOn_permDev eps0 chi hchi
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases uniform_decay_lhp hM hG_diff hG_cont hG_grow hdecay (ε / 5) (by positivity) with
    ⟨R₀, hR₀_pos, hR₀⟩
  refine ⟨R₀, fun R hR => ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le hR₀_pos hR
  rw [dist_zero_right]
  let z : ℂ := ⟨-R, -R⟩
  let w : ℂ := ⟨R, 0⟩
  have hrect_sub_le : Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im ⊆ {ζ : ℂ | ζ.im ≤ 0} := by
    intro ζ hζ
    have him : ζ.im ∈ Set.uIcc (-R) 0 := hζ.2
    rw [Set.uIcc_of_le (by linarith)] at him
    exact him.2
  have hrect_sub_lt : Set.Ioo (min z.re w.re) (max z.re w.re) ×ℂ
      Set.Ioo (min z.im w.im) (max z.im w.im) ⊆ {ζ : ℂ | ζ.im < 0} := by
    intro ζ hζ
    have him : ζ.im < max (-R) 0 := hζ.2.2
    rw [max_eq_right (by linarith)] at him
    exact him
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    (permDev eps0 chi) z w (hF_cont.mono hrect_sub_le) (hF_diff.mono hrect_sub_lt)
  have htop_eq : (∫ x : ℝ in (-R)..R, permDev eps0 chi x) =
      (∫ x : ℝ in (-R)..R, permDev eps0 chi (↑x + (-R : ℝ) * Complex.I)) +
        Complex.I • (∫ y : ℝ in (-R)..0, permDev eps0 chi (↑R + ↑y * Complex.I)) -
        Complex.I • (∫ y : ℝ in (-R)..0, permDev eps0 chi (↑(-R) + ↑y * Complex.I)) := by
    have h0 : (∫ x : ℝ in z.re..w.re, permDev eps0 chi (↑x + ↑w.im * Complex.I)) =
        ∫ x : ℝ in (-R)..R, permDev eps0 chi x := by
      simp [z, w]
    simp only [z, w, Complex.ofReal_neg] at hcauchy ⊢
    rw [← h0]
    linear_combination -hcauchy
  rw [htop_eq]
  have hbound_outer : ∀ ζ : ℂ, ζ.im ≤ 0 → R ≤ ‖ζ‖ → ‖permDev eps0 chi ζ‖ ≤ (ε / 5) / R := by
    intro ζ hζ hζR
    have hG_le : ‖ζ * permDev eps0 chi ζ‖ ≤ ε / 5 := hR₀ ζ hζ (hR.trans hζR)
    rw [norm_mul] at hG_le
    calc ‖permDev eps0 chi ζ‖ = (‖ζ‖ * ‖permDev eps0 chi ζ‖) / ‖ζ‖ := by
          field_simp [(lt_of_lt_of_le hR_pos hζR).ne']
      _ ≤ (ε / 5) / ‖ζ‖ := div_le_div_of_nonneg_right hG_le (lt_of_lt_of_le hR_pos hζR).le
      _ ≤ (ε / 5) / R := div_le_div_of_nonneg_left (by positivity) hR_pos hζR
  have hbot : ‖∫ x : ℝ in (-R)..R, permDev eps0 chi (↑x + (-R : ℝ) * Complex.I)‖ ≤ 2 * (ε / 5) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R)
      (f := fun x : ℝ => permDev eps0 chi (↑x + ((-R : ℝ) : ℂ) * Complex.I))
      (C := (ε / 5) / R) fun x _ => by
        refine hbound_outer _ (by simp; linarith) ?_
        have := Complex.abs_im_le_norm ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)
        simpa [abs_of_pos hR_pos] using this
    calc ‖∫ x : ℝ in (-R)..R, permDev eps0 chi (↑x + (-R : ℝ) * Complex.I)‖
        ≤ (ε / 5) / R * |R - -R| := hle
      _ = (ε / 5) / R * (2 * R) := by
          have : R - -R = 2 * R := by ring
          rw [this, abs_of_pos (by linarith)]
      _ = 2 * (ε / 5) := by field_simp [hR_pos.ne']
  have hright : ‖Complex.I • ∫ y : ℝ in (-R)..0, permDev eps0 chi (↑R + ↑y * Complex.I)‖ ≤ ε / 5 := by
    rw [norm_smul, Complex.norm_I, one_mul]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := 0)
      (f := fun y : ℝ => permDev eps0 chi (↑R + ↑y * Complex.I))
      (C := (ε / 5) / R) fun y hy => by
        rw [Set.uIoc_of_le (by linarith)] at hy
        refine hbound_outer _ (by simp [hy.2]) ?_
        have := Complex.abs_re_le_norm ((R : ℂ) + (y : ℂ) * Complex.I)
        simpa [abs_of_pos hR_pos] using this
    calc ‖∫ y : ℝ in (-R)..0, permDev eps0 chi (↑R + ↑y * Complex.I)‖
        ≤ (ε / 5) / R * |0 - -R| := hle
      _ = (ε / 5) / R * R := by simp [abs_of_pos hR_pos]
      _ = ε / 5 := by field_simp [hR_pos.ne']
  have hleft : ‖Complex.I • ∫ y : ℝ in (-R)..0, permDev eps0 chi (↑(-R) + ↑y * Complex.I)‖ ≤ ε / 5 := by
    rw [norm_smul, Complex.norm_I, one_mul]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := 0)
      (f := fun y : ℝ => permDev eps0 chi (↑(-R) + ↑y * Complex.I))
      (C := (ε / 5) / R) fun y hy => by
        rw [Set.uIoc_of_le (by linarith)] at hy
        refine hbound_outer _ (by simp [hy.2]) ?_
        have := Complex.abs_re_le_norm (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)
        simpa [abs_of_pos hR_pos] using this
    calc ‖∫ y : ℝ in (-R)..0, permDev eps0 chi (↑(-R) + ↑y * Complex.I)‖
        ≤ (ε / 5) / R * |0 - -R| := hle
      _ = (ε / 5) / R * R := by simp [abs_of_pos hR_pos]
      _ = ε / 5 := by field_simp [hR_pos.ne']
  calc ‖(∫ x : ℝ in (-R)..R, permDev eps0 chi (↑x + (-R : ℝ) * Complex.I)) +
          Complex.I • (∫ y : ℝ in (-R)..0, permDev eps0 chi (↑R + ↑y * Complex.I)) -
          Complex.I • (∫ y : ℝ in (-R)..0, permDev eps0 chi (↑(-R) + ↑y * Complex.I))‖
      ≤ ‖(∫ x : ℝ in (-R)..R, permDev eps0 chi (↑x + (-R : ℝ) * Complex.I)) +
          Complex.I • (∫ y : ℝ in (-R)..0, permDev eps0 chi (↑R + ↑y * Complex.I))‖ +
        ‖Complex.I • (∫ y : ℝ in (-R)..0, permDev eps0 chi (↑(-R) + ↑y * Complex.I))‖ :=
        norm_sub_le _ _
    _ ≤ (‖∫ x : ℝ in (-R)..R, permDev eps0 chi (↑x + (-R : ℝ) * Complex.I)‖ +
          ‖Complex.I • (∫ y : ℝ in (-R)..0, permDev eps0 chi (↑R + ↑y * Complex.I))‖) +
        ‖Complex.I • (∫ y : ℝ in (-R)..0, permDev eps0 chi (↑(-R) + ↑y * Complex.I))‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ (2 * (ε / 5) + ε / 5) + ε / 5 := by linarith
    _ < ε := by linarith

/-! ### Part 4: Partial fraction reduction to `kramers_kronig_conductivity` -/

private lemma measurableSet_pvRegion (ω δ : ℝ) : MeasurableSet (pvRegion ω δ) := by
  unfold pvRegion
  exact (measurableSet_lt measurable_const (measurable_id.sub_const ω).abs).inter
    ((measurableSet_lt measurable_const measurable_id.abs).inter
      (measurableSet_lt measurable_id.abs measurable_const))

private lemma tendsto_pvRegion_permDev_zero (eps0 : ℝ) (heps0 : 0 < eps0) (chi : ℝ → ℝ)
    (hchi : IntegrableOn chi (Set.Ioi 0))
    (hdecay : Tendsto (fun a : ℝ => (a : ℂ) * permDev eps0 chi a) (cocompact ℝ) (𝓝 0)) (ω : ℝ) :
    Tendsto (fun δ : ℝ => ∫ a in pvRegion ω δ, permDev eps0 chi a) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  set M : ℝ := ∫ τ in Set.Ioi (0 : ℝ), |eps0| * |chi τ|
  have hM : 0 ≤ M := integral_nonneg fun _ => by positivity
  have hF_cont : Continuous (fun a : ℝ => permDev eps0 chi a) :=
    (continuousOn_permDev eps0 chi hchi).comp_continuous Complex.continuous_ofReal (fun _ => by simp)
  have hfull : Tendsto (fun δ : ℝ => ∫ x in (-(1 / δ))..(1 / δ), permDev eps0 chi x)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcomp := (tendsto_integral_permDev_zero eps0 heps0 chi hchi hdecay).comp
      tendsto_inv_nhdsGT_zero
    refine hcomp.congr fun δ => ?_
    simp [one_div]
  have hdiff : Tendsto (fun δ : ℝ =>
        (∫ x in (-(1 / δ))..(1 / δ), permDev eps0 chi x) -
        (∫ a in pvRegion ω δ, permDev eps0 chi a)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hzero : Tendsto (fun δ : ℝ => 4 * M * δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
      simpa using hid.const_mul (4 * M)
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    have hle : -(1 / δ) ≤ 1 / δ := by
      have : 0 < 1 / δ := one_div_pos.mpr hδ
      linarith
    have hIoo_eq : (∫ x in (-(1 / δ))..(1 / δ), permDev eps0 chi x) =
        ∫ a in Set.Ioo (-(1 / δ)) (1 / δ), permDev eps0 chi a := by
      rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [hIoo_eq]
    have hsub : pvRegion ω δ ⊆ Set.Ioo (-(1 / δ)) (1 / δ) := fun a ha => abs_lt.mp ha.2.2
    have hint_Ioo : IntegrableOn (fun a : ℝ => permDev eps0 chi a) (Set.Ioo (-(1 / δ)) (1 / δ)) :=
      (hF_cont.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    have hint_pv : IntegrableOn (fun a : ℝ => permDev eps0 chi a) (pvRegion ω δ) :=
      hint_Ioo.mono_set hsub
    have hint_diff : IntegrableOn (fun a : ℝ => permDev eps0 chi a)
        (Set.Ioo (-(1 / δ)) (1 / δ) \ pvRegion ω δ) :=
      hint_Ioo.mono_set Set.sdiff_subset
    have hunion : Set.Ioo (-(1 / δ)) (1 / δ) =
        pvRegion ω δ ∪ (Set.Ioo (-(1 / δ)) (1 / δ) \ pvRegion ω δ) :=
      (Set.union_sdiff_cancel hsub).symm
    have hdisj : Disjoint (pvRegion ω δ) (Set.Ioo (-(1 / δ)) (1 / δ) \ pvRegion ω δ) :=
      Set.disjoint_left.mpr fun a ha1 ha2 => ha2.2 ha1
    have hsub_eq : (∫ a in Set.Ioo (-(1 / δ)) (1 / δ), permDev eps0 chi a) -
        (∫ a in pvRegion ω δ, permDev eps0 chi a) =
        ∫ a in Set.Ioo (-(1 / δ)) (1 / δ) \ pvRegion ω δ, permDev eps0 chi a := by
      conv_lhs => rw [hunion]
      rw [setIntegral_union hdisj
            (measurableSet_Ioo.diff (measurableSet_pvRegion ω δ)) hint_pv hint_diff]
      ring
    rw [hsub_eq]
    have hcov : Set.Ioo (-(1 / δ)) (1 / δ) \ pvRegion ω δ ⊆ Set.Icc (ω - δ) (ω + δ) ∪ Set.Icc (-δ) δ := by
      intro a ⟨hIoo, hnpv⟩
      have habs : |a| < 1 / δ := abs_lt.mpr hIoo
      by_cases h1 : |a - ω| ≤ δ
      · left; rw [abs_le] at h1; exact ⟨by linarith, by linarith⟩
      · have h1' : δ < |a - ω| := lt_of_not_ge h1
        right
        have h2 : |a| ≤ δ := le_of_not_gt fun hgt => hnpv ⟨h1', hgt, habs⟩
        exact abs_le.mp h2
    have hvol : (volume (Set.Ioo (-(1 / δ)) (1 / δ) \ pvRegion ω δ)).toReal ≤ 4 * δ := by
      have hv : volume (Set.Icc (ω - δ) (ω + δ) ∪ Set.Icc (-δ) δ) ≤ ENNReal.ofReal (4 * δ) := by
        calc volume (Set.Icc (ω - δ) (ω + δ) ∪ Set.Icc (-δ) δ)
            ≤ volume (Set.Icc (ω - δ) (ω + δ)) + volume (Set.Icc (-δ) δ) := measure_union_le _ _
          _ = ENNReal.ofReal (2 * δ) + ENNReal.ofReal (2 * δ) := by
              rw [Real.volume_Icc, Real.volume_Icc]; ring_nf
          _ = ENNReal.ofReal (4 * δ) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono hcov).trans hv)
    calc ‖∫ a in Set.Ioo (-(1 / δ)) (1 / δ) \ pvRegion ω δ, permDev eps0 chi a‖
        ≤ M * (volume (Set.Ioo (-(1 / δ)) (1 / δ) \ pvRegion ω δ)).toReal :=
          norm_setIntegral_le_of_norm_le_const
            ((measure_mono Set.sdiff_subset).trans_lt measure_Ioo_lt_top)
            (fun a _ => norm_permDev_le eps0 chi hchi (by simp))
      _ ≤ M * (4 * δ) := mul_le_mul_of_nonneg_left hvol hM
      _ = 4 * M * δ := by ring
  have hsub := hfull.sub hdiff
  rw [sub_zero] at hsub
  refine hsub.congr fun δ => ?_
  ring

theorem solution (eps0 : ℝ) (heps0 : 0 < eps0) (chi : ℝ → ℝ)
    (hchi : IntegrableOn chi (Set.Ioi 0))
    (hdecay : Tendsto (fun a : ℝ => (a : ℂ) * permDev eps0 chi a) (cocompact ℝ) (𝓝 0))
    (ω : ℝ) :
    HasHilbert (fun a => a * (permDev eps0 chi a).re) ω (ω * (permDev eps0 chi ω).im) ∧
    HasHilbert (fun a => a * (permDev eps0 chi a).im) ω (-(ω * (permDev eps0 chi ω).re)) := by
  have hint_prod : IntegrableOn (fun t => eps0 * chi t) (Set.Ioi 0) := hchi.const_mul eps0
  have hkk := (kramers_kronig_conductivity (fun _ => eps0) chi hint_prod).2.2.2.2.1 ω
  have hF_cont : Continuous (fun a : ℝ => permDev eps0 chi a) :=
    (continuousOn_permDev eps0 chi hchi).comp_continuous Complex.continuous_ofReal (fun _ => by simp)
  have hint_F_re : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun a : ℝ => (permDev eps0 chi a).re) (pvRegion ω δ) := by
    filter_upwards [self_mem_nhdsWithin] with δ _
    have hsub : pvRegion ω δ ⊆ Set.Icc (-(1 / δ)) (1 / δ) := fun a ha => by
      have hlt := abs_lt.mp ha.2.2
      exact ⟨hlt.1.le, hlt.2.le⟩
    exact ((Complex.continuous_re.comp hF_cont).continuousOn.integrableOn_Icc).mono_set hsub
  have hint_F_im : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun a : ℝ => (permDev eps0 chi a).im) (pvRegion ω δ) := by
    filter_upwards [self_mem_nhdsWithin] with δ _
    have hsub : pvRegion ω δ ⊆ Set.Icc (-(1 / δ)) (1 / δ) := fun a ha => by
      have hlt := abs_lt.mp ha.2.2
      exact ⟨hlt.1.le, hlt.2.le⟩
    exact ((Complex.continuous_im.comp hF_cont).continuousOn.integrableOn_Icc).mono_set hsub
  have hint_F : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun a : ℝ => permDev eps0 chi a) (pvRegion ω δ) := by
    filter_upwards [self_mem_nhdsWithin] with δ _
    have hsub : pvRegion ω δ ⊆ Set.Icc (-(1 / δ)) (1 / δ) := fun a ha => by
      have hlt := abs_lt.mp ha.2.2
      exact ⟨hlt.1.le, hlt.2.le⟩
    exact (hF_cont.continuousOn.integrableOn_Icc).mono_set hsub
  have hlim_pv := tendsto_pvRegion_permDev_zero eps0 heps0 chi hchi hdecay ω
  have hlim_re : Tendsto (fun δ : ℝ => 1 / Real.pi * ∫ a in pvRegion ω δ, (permDev eps0 chi a).re)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 := ((Complex.continuous_re.tendsto 0).comp hlim_pv).const_mul (1 / Real.pi)
    simp only [Complex.zero_re, mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hint_F] with δ hδ
    dsimp only [Function.comp_apply]
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hδ]
    rfl
  have hlim_im : Tendsto (fun δ : ℝ => 1 / Real.pi * ∫ a in pvRegion ω δ, (permDev eps0 chi a).im)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 := ((Complex.continuous_im.tendsto 0).comp hlim_pv).const_mul (1 / Real.pi)
    simp only [Complex.zero_im, mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hint_F] with δ hδ
    dsimp only [Function.comp_apply]
    rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hδ]
    rfl
  have hcond_eq : condDev (fun t => eps0 * chi t) = permDev eps0 chi := rfl
  rw [hcond_eq] at hkk
  constructor
  · constructor
    · filter_upwards [self_mem_nhdsWithin, hint_F_re, hkk.1.1] with δ (hδ : 0 < δ) hF1 hF2
      have hsum : IntegrableOn (fun a : ℝ => (permDev eps0 chi a).re + ω * ((permDev eps0 chi a).re / (a - ω)))
          (pvRegion ω δ) := hF1.add (hF2.const_mul ω)
      refine hsum.congr_fun (fun a ha => ?_) (measurableSet_pvRegion ω δ)
      have hne : a - ω ≠ 0 := by
        have hpos : 0 < |a - ω| := lt_trans hδ ha.1
        exact abs_pos.mp hpos
      field_simp [hne]
      ring
    · have hsum := hlim_re.add (hkk.1.2.const_mul ω)
      rw [zero_add] at hsum
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hint_F_re, hkk.1.1] with δ (hδ : 0 < δ) hF1 hF2
      unfold hilbertTrunc
      have heq : (∫ a in pvRegion ω δ, a * (permDev eps0 chi a).re / (a - ω)) =
          (∫ a in pvRegion ω δ, (permDev eps0 chi a).re) +
          ω * (∫ a in pvRegion ω δ, (permDev eps0 chi a).re / (a - ω)) := by
        rw [← integral_const_mul, ← integral_add hF1 (hF2.const_mul ω)]
        refine setIntegral_congr_fun (measurableSet_pvRegion ω δ) fun a ha => ?_
        have hne : a - ω ≠ 0 := abs_pos.mp (lt_trans hδ ha.1)
        field_simp [hne]
        ring
      rw [heq]
      ring
  · constructor
    · filter_upwards [self_mem_nhdsWithin, hint_F_im, hkk.2.1] with δ (hδ : 0 < δ) hF1 hF2
      have hsum : IntegrableOn (fun a : ℝ => (permDev eps0 chi a).im + ω * ((permDev eps0 chi a).im / (a - ω)))
          (pvRegion ω δ) := hF1.add (hF2.const_mul ω)
      refine hsum.congr_fun (fun a ha => ?_) (measurableSet_pvRegion ω δ)
      have hne : a - ω ≠ 0 := abs_pos.mp (lt_trans hδ ha.1)
      field_simp [hne]
      ring
    · have hsum := hlim_im.add (hkk.2.2.const_mul ω)
      have hval : 0 + ω * -(permDev eps0 chi ω).re = -(ω * (permDev eps0 chi ω).re) := by ring
      rw [hval] at hsum
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hint_F_im, hkk.2.1] with δ (hδ : 0 < δ) hF1 hF2
      unfold hilbertTrunc
      have heq : (∫ a in pvRegion ω δ, a * (permDev eps0 chi a).im / (a - ω)) =
          (∫ a in pvRegion ω δ, (permDev eps0 chi a).im) +
          ω * (∫ a in pvRegion ω δ, (permDev eps0 chi a).im / (a - ω)) := by
        rw [← integral_const_mul, ← integral_add hF1 (hF2.const_mul ω)]
        refine setIntegral_congr_fun (measurableSet_pvRegion ω δ) fun a ha => ?_
        have hne : a - ω ≠ 0 := abs_pos.mp (lt_trans hδ ha.1)
        field_simp [hne]
        ring
      rw [heq]
      ring
