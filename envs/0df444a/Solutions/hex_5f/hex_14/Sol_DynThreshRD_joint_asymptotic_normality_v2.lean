-- Prove2me | solution 1 for DynThreshRD.joint_asymptotic_normality_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:35:04.825167+00:00
-- url     : https://prove2.me/submissions/070d8198-5716-4535-9957-cc050dfa9922
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_53.hex_a0.Thm_DynThreshRD_second_order_bias_v2
import Theorems.hex_c7.hex_be.Thm_DynThreshRD_asymptotic_linearity
import Theorems.hex_02.hex_ee.Thm_DynThreshRD_influence_joint_clt
import Theorems.hex_58.hex_7e.Thm_DynThreshRD_tauHat_measurable
open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
noncomputable section

-- Varying-domain adaptation of Mathlib's tendstoInDistribution_of_tendstoInMeasure_sub.
private abbrev E := EuclideanSpace ℝ (Fin 2)
private lemma transfer {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X Y : ∀ n, Ω n → E} {Z : Ω' → E}
    (hXZ : TendstoInDistribution X atTop Z μ μ')
    (hXY : ∀ ε > 0, Tendsto (fun n => μ n {ω | ε ≤ ‖Y n ω - X n ω‖}) atTop (𝓝 0))
    (hY : ∀ i, AEMeasurable (Y i) (μ i)) : TendstoInDistribution Y atTop Z μ μ' := by
  have hZ : AEMeasurable Z μ' := hXZ.aemeasurable_limit
  have hX : ∀ i, AEMeasurable (X i) (μ i) := hXZ.forall_aemeasurable
  let x₀ : E := 0
  refine ⟨hY, hZ, ?_⟩
  -- We show convergence in distribution by verifying the convergence of integrals of any bounded
  -- Lipschitz function `F`
  suffices ∀ (F : E → ℝ) (hF_bounded : ∃ (C : ℝ), ∀ x y, dist (F x) (F y) ≤ C)
      (hF_lip : ∃ L, LipschitzWith L F),
      Tendsto (fun n ↦ ∫ ω, F ω ∂((μ n).map (Y n))) atTop (𝓝 (∫ ω, F ω ∂(μ'.map Z))) by
    rwa [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro F ⟨M, hF_bounded⟩ ⟨L, hF_lip⟩
  have hF_cont : Continuous F := hF_lip.continuous
  -- If `F` is 0-Lipschitz, then it is constant, and all integrals are equal to that constant
  obtain rfl | hL := eq_zero_or_pos L
  · simp only [LipschitzWith.zero_iff] at hF_lip
    specialize hF_lip x₀
    simp only [← hF_lip, integral_const, smul_eq_mul]
    have h_prob n : IsProbabilityMeasure ((μ n).map (Y n)) := Measure.isProbabilityMeasure_map (hY n)
    have : IsProbabilityMeasure (μ'.map Z) := Measure.isProbabilityMeasure_map hZ
    simpa using! tendsto_const_nhds
  -- now `F` is `L`-Lipschitz with `L > 0`
  simp_rw [Metric.tendsto_nhds, Real.dist_eq]
  suffices ∀ ε > 0, ∀ᶠ n in atTop, |∫ ω, F ω ∂((μ n).map (Y n)) - ∫ ω, F ω ∂(μ'.map Z)| < L * ε by
    intro ε hε
    convert! this (ε / L) (by positivity)
    field_simp
  intro ε hε
  -- We cut the difference into three pieces, two of which are small by the convergence assumptions
  have h_le n : |∫ ω, F ω ∂((μ n).map (Y n)) - ∫ ω, F ω ∂(μ'.map Z)|
      ≤ L * (ε / 2) + M * (μ n).real {ω | ε / 2 ≤ ‖Y n ω - X n ω‖}
        + |∫ ω, F ω ∂((μ n).map (X n)) - ∫ ω, F ω ∂(μ'.map Z)| := by
    refine (abs_sub_le (∫ ω, F ω ∂((μ n).map (Y n))) (∫ ω, F ω ∂((μ n).map (X n)))
      (∫ ω, F ω ∂(μ'.map Z))).trans ?_
    gcongr
    -- `⊢ |∫ ω, F ω ∂(μ.map (Y n)) - ∫ ω, F ω ∂(μ.map (X n))|`
    -- `    ≤ L * (ε / 2) + M * μ.real {ω | ε / 2 ≤ ‖Y n ω - X n ω‖}`
    -- We prove integrability of the functions involved to be able to manipulate the integrals.
    have h_int_Y : Integrable (fun x ↦ F (Y n x)) (μ n) := by
      refine Integrable.of_bound (by fun_prop) (‖F x₀‖ + M) (ae_of_all _ fun a ↦ ?_)
      specialize hF_bounded (Y n a) x₀
      rw [← sub_le_iff_le_add']
      exact (abs_sub_abs_le_abs_sub (F (Y n a)) (F x₀)).trans hF_bounded
    have h_int_X : Integrable (fun x ↦ F (X n x)) (μ n) := by
      refine Integrable.of_bound (by fun_prop) (‖F x₀‖ + M) (ae_of_all _ fun a ↦ ?_)
      specialize hF_bounded (X n a) x₀
      rw [← sub_le_iff_le_add']
      exact (abs_sub_abs_le_abs_sub (F (X n a)) (F x₀)).trans hF_bounded
    have h_int_sub : Integrable (fun a ↦ ‖F (Y n a) - F (X n a)‖) (μ n) := by
      rw [integrable_norm_iff (by fun_prop)]
      exact h_int_Y.sub h_int_X
    -- Now we prove the inequality
    rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
      ← integral_sub h_int_Y h_int_X, ← Real.norm_eq_abs]
    calc ‖∫ a, F (Y n a) - F (X n a) ∂(μ n)‖
    _ ≤ ∫ a, ‖F (Y n a) - F (X n a)‖ ∂(μ n) := norm_integral_le_integral_norm _
    -- Either `‖Y n x - X n x‖` is smaller than `ε / 2`, or it is not
    _ = ∫ a in {x | ‖Y n x - X n x‖ < ε / 2}, ‖F (Y n a) - F (X n a)‖ ∂(μ n)
        + ∫ a in {x | ε / 2 ≤ ‖Y n x - X n x‖}, ‖F (Y n a) - F (X n a)‖ ∂(μ n) := by
      symm
      simp_rw [← not_lt]
      refine integral_add_compl₀ ?_ h_int_sub
      exact nullMeasurableSet_lt (by fun_prop) (by fun_prop)
    -- If it is smaller, we use the Lipschitz property of `F`
    -- If not, we use the boundedness of `F`.
    _ ≤ ∫ a in {x | ‖Y n x - X n x‖ < ε / 2}, L * (ε / 2) ∂(μ n)
        + ∫ a in {x | ε / 2 ≤ ‖Y n x - X n x‖}, M ∂(μ n) := by
      gcongr ?_ + ?_
      · refine setIntegral_mono_on₀ h_int_sub.integrableOn integrableOn_const ?_ ?_
        · exact nullMeasurableSet_lt (by fun_prop) (by fun_prop)
        · exact fun x hx ↦ hF_lip.norm_sub_le_of_le hx.le
      · refine setIntegral_mono h_int_sub.integrableOn integrableOn_const fun a ↦ ?_
        rw [← dist_eq_norm]
        convert!
          hF_bounded _
            _
              -- The goal is now a simple computation

    -- The goal is now a simple computation
    _ = L * (ε / 2) * (μ n).real {x | ‖Y n x - X n x‖ < ε / 2}
        + M * (μ n).real {ω | ε / 2 ≤ ‖Y n ω - X n ω‖} := by
      simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
        smul_eq_mul]
      ring
    _ ≤ L * (ε / 2) + M * (μ n).real {ω | ε / 2 ≤ ‖Y n ω - X n ω‖} := by
      rw [mul_assoc]
      gcongr
      grw [measureReal_le_one, mul_one]
  -- We finally show that the right-hand side tends to `L * ε / 2`, which is smaller than `L * ε`
  have h_tendsto :
      Tendsto (fun n ↦ L * (ε / 2) + M * (μ n).real {ω | ε / 2 ≤ ‖Y n ω - X n ω‖}
        + |∫ ω, F ω ∂((μ n).map (X n)) - ∫ ω, F ω ∂(μ'.map Z)|) atTop (𝓝 (L * ε / 2)) := by
    suffices Tendsto (fun n ↦ L * (ε / 2) + M * (μ n).real {ω | ε / 2 ≤ ‖Y n ω - X n ω‖}
        + |∫ ω, F ω ∂((μ n).map (X n)) - ∫ ω, F ω ∂(μ'.map Z)|) atTop (𝓝 (L * ε / 2 + M * 0 + 0)) by
      simpa
    refine (Tendsto.add ?_ (Tendsto.const_mul _ ?_)).add ?_
    · rw [mul_div_assoc]
      exact tendsto_const_nhds
    · exact ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp (hXY (ε / 2) (by positivity))
    · replace hXZ := hXZ.tendsto
      simp_rw [tendsto_iff_forall_lipschitz_integral_tendsto] at hXZ
      simpa [tendsto_iff_dist_tendsto_zero] using! hXZ F ⟨M, hF_bounded⟩ ⟨L, hF_lip⟩
  have h_lt : L * ε / 2 < L * ε := half_lt_self (by positivity)
  filter_upwards [h_tendsto.eventually_lt_const h_lt] with n hn using (h_le n).trans_lt hn


private lemma bandwidth_bound (h : ℕ → ℝ) (hp : ∀ n, 0 < h n)
    (hO : h =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / 5))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Real.sqrt ((n:ℝ) * h n) * h n ^ 2 ≤ C := by
  obtain ⟨c,hc,hb⟩ := isBigO_iff'.1 hO
  refine ⟨Real.sqrt (c^5), Real.sqrt_pos.2 (pow_pos hc _), ?_⟩
  filter_upwards [hb, eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
  simp only [Real.norm_eq_abs,abs_of_pos (hp n),abs_of_pos (Real.rpow_pos_of_pos hn' _)] at hn
  have hb5 := pow_le_pow_left₀ (hp n).le hn 5
  rw [mul_pow, ← Real.rpow_mul_natCast hn'.le] at hb5
  norm_num at hb5
  have hb' : (n : ℝ) * h n ^ 5 ≤ c ^ 5 := by
    simp only [Real.rpow_neg_one, zpow_neg_one] at hb5
    rw [← div_eq_mul_inv, le_div_iff₀ hn'] at hb5
    simpa [mul_comm] using hb5
  have hs := Real.sq_sqrt (mul_nonneg hn'.le (hp n).le)
  have hs' := Real.sq_sqrt (pow_nonneg hc.le 5)
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  calc (Real.sqrt ((n:ℝ)*h n)*h n^2)^2 = (Real.sqrt ((n:ℝ)*h n))^2 * h n^4 := by ring
    _ ≤ _ := by rw [hs,hs']; nlinarith only [hb']


open DynThreshRD
theorem solution (M : Model) (T : ℕ∞) (γ c : ℝ)
    (f : (t : ℕ) → PHist t → ℝ → ℝ) (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ)
    (hcond : Thm5Conditions_v2 M T γ c f K h Tn) :
    ConvInDistNormal2 (sampleLaw M c)
      (fun n D => Real.sqrt ((n : ℝ) * h n) * (tauHat γ c K (h n) (Tn n) .Y D -
        tauR M T γ c f .Y - 1 / 2 * h n ^ 2 * xi1 K * dmu2 M T γ c f .Y))
      (fun n D => Real.sqrt ((n : ℝ) * h n) * (tauHat γ c K (h n) (Tn n) .A D -
        tauR M T γ c f .A - 1 / 2 * h n ^ 2 * xi1 K * dmu2 M T γ c f .A))
      !![VGH M T γ c f K .Y .Y, VGH M T γ c f K .Y .A;
         VGH M T γ c f K .Y .A, VGH M T γ c f K .A .A] := by
  let s (n : ℕ) := Real.sqrt ((n:ℝ)*h n)
  let b (R : Resp) (n : ℕ) := h n^2/2 * xi1 K * dmu2 M T γ c f R
  let W (R : Resp) (n : ℕ) (D : Sample n) := 1 / Real.sqrt (n : ℝ) * ∑ i, psiN M γ c K (h n) (Tn n) R (D i)
  let X (R : Resp) (n : ℕ) (D : Sample n) := s n *
    (tauHat γ c K (h n) (Tn n) R D - tauR M T γ c f R - 1/2*h n^2*xi1 K*dmu2 M T γ c f R)
  let P := sampleLaw M c
  have hpop := hcond.1.1
  obtain ⟨hd, _, _, ⟨η, Bf, Bm, he, _⟩, _, hpos, hO, _⟩ := hpop
  obtain ⟨C,hC,hb⟩ := bandwidth_bound h hpos hO
  have hscalar (R : Resp) (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n => P n {ω | ε ≤ |X R n ω-W R n ω|}) atTop (𝓝 0) := by
    have hlin := (asymptotic_linearity M T γ c f K h Tn hcond.1 R).1 (ε/2) (by positivity)
    have hbias := second_order_bias_v2 M T γ c f K h Tn ⟨hcond.1.1,hcond.2.1⟩ R
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlin
      (Eventually.of_forall fun _ => bot_le)
    filter_upwards [hb,hbias.bound (show 0 < ε/(2*C) by positivity)] with n hn hsmall
    apply measure_mono
    intro D hD
    change ε ≤ |X R n D - W R n D| at hD
    simp only [Set.mem_ofPred_eq, sub_zero]
    change ε/2 ≤ |s n * (tauHat γ c K (h n) (Tn n) R D-popTau M γ c K (h n) (Tn n) R) - W R n D|
    let p := popTau M γ c K (h n) (Tn n) R
    let t := tauR M T γ c f R
    let a := tauHat γ c K (h n) (Tn n) R D
    change ‖p - t - b R n‖ ≤ ε / (2*C) * ‖h n ^ 2‖ at hsmall
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (h n))] at hsmall
    have hs : 0 ≤ s n := Real.sqrt_nonneg _
    have hscaled : |s n * (p-t-b R n)| ≤ ε/2 := by
      rw [abs_mul,abs_of_nonneg hs]
      calc s n * |p-t-b R n| ≤ s n * (ε / (2*C) * h n ^ 2) := mul_le_mul_of_nonneg_left hsmall hs
        _ = ε / (2*C) * (s n * h n^2) := by ring
        _ ≤ ε / (2*C) * C := mul_le_mul_of_nonneg_left hn (by positivity)
        _ = ε/2 := by field_simp
    have hde : X R n D-W R n D = (s n*(a-p)-W R n D)+s n*(p-t-b R n) := by
      dsimp [X,b,a,p,t]; ring
    rw [hde] at hD
    linarith only [hD,abs_add_le (s n*(a-p)-W R n D) (s n*(p-t-b R n)),hscaled]
  have hclt := influence_joint_clt M T γ c f K h Tn hcond
  apply transfer (X := fun n D => pair (W .Y n D) (W .A n D))
    (Y := fun n D => pair (X .Y n D) (X .A n D)) hclt
  · intro ε hε
    have hhalf : 0 < ε/2 := by positivity
    have hub := (hscalar .Y _ hhalf).add (hscalar .A _ hhalf)
    rw [add_zero] at hub
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub (fun _ => bot_le)
    intro n
    apply le_trans (measure_mono ?_) (measure_union_le _ _)
    intro D hD
    change ε ≤ ‖pair (X .Y n D) (X .A n D) - pair (W .Y n D) (W .A n D)‖ at hD
    change ε/2 ≤ |X .Y n D-W .Y n D| ∨ ε/2 ≤ |X .A n D-W .A n D|
    by_contra! hn
    have hnrm := EuclideanSpace.real_norm_sq_eq (pair (X .Y n D) (X .A n D) - pair (W .Y n D) (W .A n D))
    simp [pair,Fin.sum_univ_two] at hnrm
    have hsq (a : ℝ) (ha : |a| < ε/2) : a^2 < (ε/2)^2 := by
      nlinarith [sq_lt_sq' (abs_lt.mp ha).1 (abs_lt.mp ha).2]
    change ‖pair (X .Y n D) (X .A n D) - pair (W .Y n D) (W .A n D)‖ ^ 2 = _ at hnrm
    nlinarith [hsq _ hn.1,hsq _ hn.2, mul_self_le_mul_self hε.le hD]
  · intro n
    have hm (R : Resp) : Measurable (X R n) := by
      dsimp [X]
      exact measurable_const.mul (((tauHat_measurable γ c K (h n) (Tn n) n R hd.1.le he.1).sub_const _).sub_const _)
    apply Measurable.aemeasurable
    change Measurable (fun D => WithLp.toLp 2 ![X .Y n D,X .A n D])
    apply (PiLp.continuous_toLp _ _).measurable.comp
    apply measurable_pi_lambda
    intro i
    fin_cases i
    · exact hm .Y
    · exact hm .A
