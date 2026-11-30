-- Prove2me | solution 1 for StochApproxDyn.WeakAPT.Supplement.robbinsMonro_bounded_of_lyapunov
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:13:34.801387+00:00
-- url     : https://prove2.me/submissions/f488dc5f-643f-4ca0-a4bc-244e4a5a915d

import Mathlib
import Definitions.hex_4b.hex_ea.Def_StochApproxDyn_MartingaleNoise_RobbinsMonro

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

open StochApproxDyn

/-- Theorem 7.6 (Benaïm 1999, p. 34; Kushner and Yin 1997, Theorem 4.3). Let
`x_{n+1} − x_n = γ_{n+1}(F(x_n) + U_{n+1})` be a Robbins–Monro algorithm (§4.2) in `ℝ^m`, with
`x_n` adapted to `ℱ_n`. Suppose there are a `C²` function `V : ℝ^m → ℝ₊` with bounded second
derivatives and a nonnegative function `k : ℝ^m → ℝ₊` such that
(i) `⟨∇V(x), F(x)⟩ ≤ −k(x)`;
(ii) `V(x) → +∞` as `‖x‖ → ∞`;
(iii) there are positive constants `K, R` with
`E(‖U_{n+1}‖² + ‖F(x_n)‖² | ℱ_n) ≤ K k(x_n)` on `{‖x_n‖ ≥ R}` and
`E(∑_n γ_{n+1}² (‖U_{n+1}‖² + ‖F(x_n)‖²) 1_{‖x_n‖ ≤ R}) < ∞`;
(iv) `E(k(x_n)) < ∞` for every `n` (`V(x_n) < ∞` always holds, `V` being real valued) and
`E(V(x_0)) < ∞`.
Then `limsup_{n → ∞} ‖x_n‖ < ∞` with probability one.

The nonnegative conditional expectation in (iii) is represented by an `ℱ_n`-measurable
function `q : Ω → ℝ≥0∞`, characterized by equality of its integrals with those of the energy
over every `ℱ_n`-measurable set. Its bound is imposed pointwise almost surely on the printed
outside event. Only the random variables `k(x_n)` must be measurable up to null sets;
no global measurability of `k` or `ℱ_n`-measurability of `k(x_n)` is added. Expectations of
nonnegative quantities are lower Lebesgue integrals in `[0, ∞]`.  -/
theorem solution {m : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (γ : ℕ → ℝ)
    (x U : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hRM : StochApproxDyn.MartingaleNoise.IsRobbinsMonro P ℱ F γ x U)
    (hx0 : StronglyMeasurable[ℱ 0] (x 0))
    (V : EuclideanSpace ℝ (Fin m) → ℝ) (hV0 : ∀ y, 0 ≤ V y) (hVC2 : ContDiff ℝ 2 V)
    (hVhess : ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ 2 V y‖ ≤ B)
    (k : EuclideanSpace ℝ (Fin m) → ℝ) (hk0 : ∀ y, 0 ≤ k y) (hkmeas : ∀ n : ℕ, AEMeasurable (fun ω => k (x n ω)) P)
    (h_i : ∀ y, ⟪gradient V y, F y⟫_ℝ ≤ -k y)
    (h_ii : Tendsto V (cocompact _) atTop)
    (h_iii : ∃ K R : ℝ, 0 < K ∧ 0 < R ∧
      (∀ n : ℕ, ∃ q : Ω → ℝ≥0∞, Measurable[ℱ n] q ∧
        (∀ A : Set Ω, MeasurableSet[ℱ n] A →
          ∫⁻ ω in A, q ω ∂P =
            ∫⁻ ω in A, ENNReal.ofReal (‖U (n + 1) ω‖ ^ 2 + ‖F (x n ω)‖ ^ 2) ∂P) ∧
        ∀ᵐ ω ∂P, R ≤ ‖x n ω‖ → q ω ≤ ENNReal.ofReal K * ENNReal.ofReal (k (x n ω))) ∧
      ∫⁻ ω, ∑' n : ℕ, {ω | ‖x n ω‖ ≤ R}.indicator
        (fun ω => ENNReal.ofReal (γ (n + 1) ^ 2 * (‖U (n + 1) ω‖ ^ 2 + ‖F (x n ω)‖ ^ 2))) ω ∂P
        < ∞)
    (h_iv : (∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal (k (x n ω)) ∂P < ∞) ∧
      ∫⁻ ω, ENNReal.ofReal (V (x 0 ω)) ∂P < ∞) :
    ∀ᵐ ω ∂P, ∃ B : ℝ, ∀ n : ℕ, ‖x n ω‖ ≤ B := by
      obtain ⟨hFc, ⟨hγ0, -, hγlim⟩, hstep, hUm, hUi, hUce⟩ := hRM
      obtain ⟨B0, hB0⟩ := hVhess
      set B : ℝ := max B0 1 with hBdef
      have hB1 : 1 ≤ B := le_max_right _ _
      have hdiffV : Differentiable ℝ V := hVC2.differentiable (by norm_num)
      have hfd : ContDiff ℝ 1 (fderiv ℝ V) := hVC2.fderiv_right (by norm_num)
      have hdiffd : Differentiable ℝ (fderiv ℝ V) := hfd.differentiable (by norm_num)
      have hdd : ∀ z, ‖fderiv ℝ (fderiv ℝ V) z‖ ≤ B := by
        intro z
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact (hB0 z).trans (le_max_left _ _)
      have hgi : ∀ y h, ⟪gradient V y, h⟫_ℝ = fderiv ℝ V y h := fun y h => by
        simp [gradient, InnerProductSpace.toDual_symm_apply]
      have hgn : ∀ y, ‖gradient V y‖ = ‖fderiv ℝ V y‖ := fun y => by
        simp [gradient]
      have hgc : Continuous (gradient V) := by
        have : Continuous (fderiv ℝ V) := hfd.continuous
        exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp this
      -- Taylor
      have hT : ∀ y h, V (y + h) ≤ V y + ⟪gradient V y, h⟫_ℝ + B * ‖h‖ ^ 2 := by
        intro y h
        have hlip : ∀ z, ‖fderiv ℝ V z - fderiv ℝ V y‖ ≤ B * ‖z - y‖ := fun z =>
          (convex_univ).norm_image_sub_le_of_norm_fderiv_le (fun w _ => hdiffd w)
            (fun w _ => hdd w) (Set.mem_univ y) (Set.mem_univ z)
        set φ : EuclideanSpace ℝ (Fin m) → ℝ := fun z => V z - fderiv ℝ V y z with hφ
        have hφd : ∀ z, HasFDerivAt φ (fderiv ℝ V z - fderiv ℝ V y) z := fun z =>
          (hdiffV z).hasFDerivAt.sub (fderiv ℝ V y).hasFDerivAt
        have key := (convex_closedBall y ‖h‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := φ)
          (C := B * ‖h‖) (fun z _ => (hφd z).differentiableAt)
          (fun z hz => by
            rw [(hφd z).fderiv]
            refine (hlip z).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
            simpa [dist_eq_norm] using hz)
          (Metric.mem_closedBall_self (norm_nonneg h))
          (show y + h ∈ Metric.closedBall y ‖h‖ by simp [dist_eq_norm])
        have e : φ (y + h) - φ y = V (y + h) - V y - fderiv ℝ V y h := by
          simp only [hφ, map_add]; ring
        rw [e, show y + h - y = h by abel] at key
        have := (abs_le.mp ((Real.norm_eq_abs _).symm ▸ key)).2
        rw [hgi]; nlinarith
      -- gradient bound
      have hG : ∀ y, ‖gradient V y‖ ^ 2 ≤ 4 * B * V y := by
        intro y
        have h1 := hT y (-(1 / (2 * B)) • gradient V y)
        have h2 := hV0 (y + -(1 / (2 * B)) • gradient V y)
        rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs,
          sq_abs] at h1
        have hBp : 0 < B := by linarith
        have e1 : (-(1 / (2 * B))) ^ 2 = 1 / (4 * B ^ 2) := by field_simp; try ring
        rw [e1] at h1
        have e2 : B * (1 / (4 * B ^ 2) * ‖gradient V y‖ ^ 2) = ‖gradient V y‖ ^ 2 / (4 * B) := by
          field_simp; try ring
        rw [e2] at h1
        have e3 : -(1 / (2 * B)) * ‖gradient V y‖ ^ 2 = - (2 * (‖gradient V y‖ ^ 2 / (4 * B))) := by
          field_simp; try ring
        rw [e3] at h1
        have : ‖gradient V y‖ ^ 2 / (4 * B) ≤ V y := by linarith
        rwa [div_le_iff₀ (by positivity), mul_comm] at this
      obtain ⟨K, R, hK, hR, hq, hsum⟩ := h_iii
      obtain ⟨hkint, hV0int⟩ := h_iv
      have hxm : ∀ n, StronglyMeasurable[ℱ n] (x n) := by
        intro n
        induction n with
        | zero => exact hx0
        | succ n ih =>
          have e : x (n + 1) = fun ω => x n ω + γ (n + 1) • (F (x n ω) + U (n + 1) ω) := by
            funext ω; rw [← hstep n ω]; abel
          rw [e]
          have ih' := ih.mono (ℱ.mono n.le_succ)
          exact ih'.add (((hFc.comp_stronglyMeasurable ih').add (hUm n)).const_smul (γ (n + 1)))
      have hxM : ∀ n, Measurable (x n) := fun n => ((hxm n).mono (ℱ.le n)).measurable
      have hUM : ∀ n, Measurable (U (n + 1)) := fun n => ((hUm n).mono (ℱ.le _)).measurable
      set T : ℕ → Set Ω := fun n => {ω | ‖x n ω‖ ≤ R} with hTdef
      have hTm : ∀ n, MeasurableSet[ℱ n] (T n) := fun n =>
        (continuous_norm.measurable.comp (hxm n).measurable) measurableSet_Iic
      set E : ℕ → Ω → ℝ := fun n ω => ‖U (n + 1) ω‖ ^ 2 + ‖F (x n ω)‖ ^ 2 with hEdef
      set W : ℕ → Ω → ℝ := fun n ω => γ (n + 1) ^ 2 * E n ω with hWdef
      have hE0 : ∀ n ω, 0 ≤ E n ω := fun n ω => by positivity
      have hW0 : ∀ n ω, 0 ≤ W n ω := fun n ω => by positivity
      have hEM : ∀ n, Measurable (E n) := fun n =>
        ((hUM n).norm.pow_const 2).add ((hFc.measurable.comp (hxM n)).norm.pow_const 2)
      have hWM : ∀ n, Measurable (W n) := fun n => measurable_const.mul (hEM n)
      -- pointwise drift inequality
      have hP : ∀ n ω, V (x (n + 1) ω) ≤ V (x n ω) - γ (n + 1) * k (x n ω)
          + γ (n + 1) * ⟪gradient V (x n ω), U (n + 1) ω⟫_ℝ + 2 * B * W n ω := by
        intro n ω
        have e : x (n + 1) ω = x n ω + γ (n + 1) • (F (x n ω) + U (n + 1) ω) := by
          rw [← hstep n ω]; abel
        have h1 := hT (x n ω) (γ (n + 1) • (F (x n ω) + U (n + 1) ω))
        rw [← e, inner_smul_right, inner_add_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (hγ0 n)] at h1
        have h2 := h_i (x n ω)
        have h3 : ‖F (x n ω) + U (n + 1) ω‖ ≤ ‖F (x n ω)‖ + ‖U (n + 1) ω‖ := norm_add_le _ _
        have h4 : ‖F (x n ω) + U (n + 1) ω‖ ^ 2 ≤ 2 * E n ω := by
          simp only [hEdef]
          nlinarith [norm_nonneg (F (x n ω) + U (n + 1) ω), sq_nonneg (‖F (x n ω)‖ - ‖U (n + 1) ω‖)]
        have hg := hγ0 n
        have h5 : B * (γ (n + 1) * ‖F (x n ω) + U (n + 1) ω‖) ^ 2 ≤ 2 * B * W n ω := by
          simp only [hWdef]; rw [mul_pow]
          have := mul_le_mul_of_nonneg_left h4 (sq_nonneg (γ (n + 1)))
          nlinarith
        have h6 : γ (n + 1) * ⟪gradient V (x n ω), F (x n ω)⟫_ℝ ≤ -(γ (n + 1) * k (x n ω)) := by
          rw [← mul_neg]; exact mul_le_mul_of_nonneg_left h2 hg
        rw [mul_add] at h1
        linarith only [h1, h5, h6]
      -- bound on the martingale increment
      have hMb : ∀ n ω, |γ (n + 1) * ⟪gradient V (x n ω), U (n + 1) ω⟫_ℝ| ≤
          4 * B * V (x n ω) + W n ω := by
        intro n ω
        have h1 := abs_real_inner_le_norm (gradient V (x n ω)) (U (n + 1) ω)
        have h2 := hG (x n ω)
        rw [abs_mul, abs_of_nonneg (hγ0 n)]
        have h3 : γ (n + 1) * (‖gradient V (x n ω)‖ * ‖U (n + 1) ω‖) ≤
            ‖gradient V (x n ω)‖ ^ 2 + W n ω := by
          simp only [hWdef, hEdef]
          nlinarith [sq_nonneg (‖gradient V (x n ω)‖ - γ (n + 1) * ‖U (n + 1) ω‖),
            sq_nonneg (γ (n + 1) * ‖F (x n ω)‖), sq_nonneg (γ (n + 1) * ‖U (n + 1) ω‖)]
        nlinarith [mul_le_mul_of_nonneg_left h1 (hγ0 n)]
      -- integrability of k(x n)
      have hkI : ∀ n, Integrable (fun ω => k (x n ω)) P := fun n =>
        (lintegral_ofReal_ne_top_iff_integrable (hkmeas n).aestronglyMeasurable
          (ae_of_all _ fun ω => hk0 _)).1 (hkint n).ne
      -- key lintegral bound outside the ball
      have hL : ∀ n A, MeasurableSet[ℱ n] A →
          ∫⁻ ω in A \ T n, ENNReal.ofReal (E n ω) ∂P ≤
            ENNReal.ofReal K * ∫⁻ ω in A, ENNReal.ofReal (k (x n ω)) ∂P := by
        intro n A hA
        obtain ⟨q, -, hqA, hqb⟩ := hq n
        have hAT : MeasurableSet[ℱ n] (A \ T n) := hA.diff (hTm n)
        rw [← hqA _ hAT, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine le_trans ?_ (lintegral_mono_set (Set.sdiff_subset (t := T n)))
        refine lintegral_mono_ae ((ae_restrict_iff' (ℱ.le n _ hAT)).2 ?_)
        filter_upwards [hqb] with ω hω hωA
        exact hω (le_of_lt (not_le.mp hωA.2))
      have hLr : ∀ n A, MeasurableSet[ℱ n] A →
          ∫ ω in A \ T n, E n ω ∂P ≤ K * ∫ ω in A, k (x n ω) ∂P := by
        intro n A hA
        have hfin : ENNReal.ofReal K * ∫⁻ ω in A, ENNReal.ofReal (k (x n ω)) ∂P ≠ ∞ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ne_top_of_le_ne_top (hkint n).ne (setLIntegral_le_lintegral _ _))
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => hE0 n ω)
            (hEM n).aestronglyMeasurable,
          integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => hk0 _)
            (hkmeas n).aestronglyMeasurable.restrict]
        have := ENNReal.toReal_mono hfin (hL n A hA)
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK.le] at this
      -- integrability of W n
      have hWI : ∀ n, Integrable (W n) P := by
        intro n
        refine (lintegral_ofReal_ne_top_iff_integrable (hWM n).aestronglyMeasurable
          (ae_of_all _ fun ω => hW0 n ω)).1 ?_
        rw [← lintegral_add_compl _ (ℱ.le n _ (hTm n))]
        refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
        · rw [← lintegral_indicator (ℱ.le n _ (hTm n))]
          refine ne_top_of_le_ne_top hsum.ne (lintegral_mono fun ω => ?_)
          exact ENNReal.le_tsum (f := fun j => {ω | ‖x j ω‖ ≤ R}.indicator
            (fun ω => ENNReal.ofReal (γ (j + 1) ^ 2 * (‖U (j + 1) ω‖ ^ 2 + ‖F (x j ω)‖ ^ 2))) ω) n
        · have e : ∀ ω, ENNReal.ofReal (W n ω) = ENNReal.ofReal (γ (n + 1) ^ 2) * ENNReal.ofReal (E n ω) :=
            fun ω => ENNReal.ofReal_mul (sq_nonneg _)
          simp_rw [e]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top
            (b := ENNReal.ofReal K * ∫⁻ ω, ENNReal.ofReal (k (x n ω)) ∂P) ?_ ?_)
          · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hkint n).ne
          · have := hL n Set.univ MeasurableSet.univ
            rw [Measure.restrict_univ] at this
            simpa [Set.compl_eq_univ_sdiff] using this
      -- V(x n) integrable
      have hVxM : ∀ n, Measurable (fun ω => V (x n ω)) := fun n =>
        hVC2.continuous.measurable.comp (hxM n)
      have hMM : ∀ n, Measurable (fun ω => γ (n + 1) * ⟪gradient V (x n ω), U (n + 1) ω⟫_ℝ) :=
        fun n => measurable_const.mul
          (((hgc.measurable.comp (hxM n))).inner (hUM n))
      have hVI : ∀ n, Integrable (fun ω => V (x n ω)) P ∧
          Integrable (fun ω => γ (n + 1) * ⟪gradient V (x n ω), U (n + 1) ω⟫_ℝ) P := by
        intro n
        induction n with
        | zero =>
          have h0 : Integrable (fun ω => V (x 0 ω)) P :=
            (lintegral_ofReal_ne_top_iff_integrable (hVxM 0).aestronglyMeasurable
              (ae_of_all _ fun ω => hV0 _)).1 hV0int.ne
          refine ⟨h0, ?_⟩
          refine Integrable.mono' ((h0.const_mul (4 * B)).add (hWI 0)) (hMM 0).aestronglyMeasurable
            (ae_of_all _ fun ω => ?_)
          rw [Real.norm_eq_abs]; exact hMb 0 ω
        | succ n ih =>
          have h0 : Integrable (fun ω => V (x (n + 1) ω)) P := by
            refine Integrable.mono' (((ih.1.sub ((hkI n).const_mul (γ (n + 1)))).add ih.2).add
              ((hWI n).const_mul (2 * B))) (hVxM (n + 1)).aestronglyMeasurable
              (ae_of_all _ fun ω => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (hV0 _)]; exact hP n ω
          refine ⟨h0, ?_⟩
          refine Integrable.mono' ((h0.const_mul (4 * B)).add (hWI (n + 1)))
            (hMM (n + 1)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
          rw [Real.norm_eq_abs]; exact hMb (n + 1) ω
      -- the martingale term has zero set integrals
      have hMz : ∀ n A, MeasurableSet[ℱ n] A →
          ∫ ω in A, γ (n + 1) * ⟪gradient V (x n ω), U (n + 1) ω⟫_ℝ ∂P = 0 := by
        intro n A hA
        set f : Ω → EuclideanSpace ℝ (Fin m) :=
          A.indicator (fun ω => γ (n + 1) • gradient V (x n ω)) with hf
        have hfm : StronglyMeasurable[ℱ n] f :=
          ((hgc.comp_stronglyMeasurable (hxm n)).const_smul (γ (n + 1))).indicator hA
        have e : (fun ω => (innerSL ℝ (f ω)) (U (n + 1) ω)) =
            A.indicator (fun ω => γ (n + 1) * ⟪gradient V (x n ω), U (n + 1) ω⟫_ℝ) := by
          funext ω
          by_cases hω : ω ∈ A
          · simp [hf, hω, innerSL_apply_apply]
          · simp [hf, hω]
        have hint : Integrable (fun ω => (innerSL ℝ (f ω)) (U (n + 1) ω)) P := by
          rw [e]; exact (hVI n).2.indicator (ℱ.le n _ hA)
        have hc := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hfm hint (hUi n)
        rw [← integral_indicator (ℱ.le n _ hA), ← e, ← integral_condExp (ℱ.le n)]
        rw [integral_congr_ae hc]
        refine (integral_congr_ae ?_).trans (integral_zero Ω ℝ)
        filter_upwards [hUce n] with ω hω
        simp [hω]
      obtain ⟨N, hN⟩ : ∃ N, ∀ n ≥ N, 2 * B * K * γ n ≤ 1 := by
        have hpos : (0 : ℝ) < 1 / (2 * B * K) := by positivity
        obtain ⟨N, hN⟩ := eventually_atTop.1 (hγlim.eventually (gt_mem_nhds hpos))
        refine ⟨N, fun n hn => ?_⟩
        have := hN n hn
        rw [lt_div_iff₀ (by positivity)] at this
        linarith
      set D : ℕ → Ω → ℝ := fun j ω => 2 * B * (T j).indicator (W j) ω with hDdef
      have hS : ∀ n, N ≤ n → ∀ A, MeasurableSet[ℱ n] A →
          ∫ ω in A, V (x (n + 1) ω) ∂P ≤ ∫ ω in A, V (x n ω) ∂P + ∫ ω in A, D n ω ∂P := by
        intro n hn A hA
        have hAm := ℱ.le n _ hA
        have hAI : ∀ {f : Ω → ℝ}, Integrable f P → IntegrableOn f A P := fun h => h.integrableOn
        have hI1 := (((hVI n).1.sub ((hkI n).const_mul (γ (n + 1)))).add (hVI n).2)
        have i1 : ∫ ω in A, V (x (n + 1) ω) ∂P ≤ ∫ ω in A, (V (x n ω) - γ (n + 1) * k (x n ω)
            + γ (n + 1) * ⟪gradient V (x n ω), U (n + 1) ω⟫_ℝ + 2 * B * W n ω) ∂P := setIntegral_mono (hAI (hVI (n + 1)).1)
          (hAI (hI1.add ((hWI n).const_mul (2 * B)))) (hP n)
        rw [integral_add, integral_add, integral_sub, hMz n A hA, integral_const_mul,
          integral_const_mul] at i1
        have hWs := (integral_inter_add_sdiff (ℱ.le n _ (hTm n)) (hAI (hWI n)) (s := A)).symm
        have hWd : ∫ ω in A \ T n, W n ω ∂P = γ (n + 1) ^ 2 * ∫ ω in A \ T n, E n ω ∂P :=
          integral_const_mul _ _
        have hLr' := hLr n A hA
        have hk0' : 0 ≤ ∫ ω in A, k (x n ω) ∂P := setIntegral_nonneg hAm (fun ω _ => hk0 _)
        have hD : ∫ ω in A, D n ω ∂P = 2 * B * ∫ ω in A ∩ T n, W n ω ∂P := by
          rw [integral_const_mul, setIntegral_indicator (ℱ.le n _ (hTm n))]
        have hg := hγ0 n
        have hNn := hN (n + 1) (by omega)
        have key : 2 * B * (γ (n + 1) ^ 2 * ∫ ω in A \ T n, E n ω ∂P) ≤
            γ (n + 1) * ∫ ω in A, k (x n ω) ∂P := by
          calc 2 * B * (γ (n + 1) ^ 2 * ∫ ω in A \ T n, E n ω ∂P)
              ≤ 2 * B * (γ (n + 1) ^ 2 * (K * ∫ ω in A, k (x n ω) ∂P)) := by
                gcongr
            _ = γ (n + 1) * ((2 * B * K * γ (n + 1)) * ∫ ω in A, k (x n ω) ∂P) := by ring
            _ ≤ γ (n + 1) * (1 * ∫ ω in A, k (x n ω) ∂P) := by gcongr
            _ = γ (n + 1) * ∫ ω in A, k (x n ω) ∂P := by ring
        rw [hD]
        have hWs2 : 2 * B * ∫ ω in A, W n ω ∂P = 2 * B * ∫ ω in A ∩ T n, W n ω ∂P
            + 2 * B * (γ (n + 1) ^ 2 * ∫ ω in A \ T n, E n ω ∂P) := by
          rw [hWs, hWd]; ring
        linarith only [i1, hWs2, key]
        all_goals first | exact hAI (hVI n).1 | exact hAI (hVI n).2 | exact hAI ((hkI n).const_mul _) | exact hAI ((hWI n).const_mul _) | exact hAI hI1 | exact hAI ((hVI n).1.sub ((hkI n).const_mul _))
      have gen : ∀ (𝒢 : Filtration ℕ m0) (Y D : ℕ → Ω → ℝ), (∀ n ω, 0 ≤ Y n ω) → (∀ n ω, 0 ≤ D n ω) →
          (∀ n, StronglyMeasurable[𝒢 n] (Y n)) → (∀ n, StronglyMeasurable[𝒢 (n + 1)] (D n)) →
          (∀ n, Integrable (Y n) P) → (∀ n, Integrable (D n) P) →
          (∀ n A, MeasurableSet[𝒢 n] A → ∫ ω in A, Y (n + 1) ω ∂P ≤ ∫ ω in A, Y n ω ∂P + ∫ ω in A, D n ω ∂P) →
          ∫⁻ ω, ∑' j, ENNReal.ofReal (D j ω) ∂P < ∞ →
          ∀ᵐ ω ∂P, ∃ M : ℝ, ∀ n, Y n ω ≤ M := by
        intro 𝒢 Y D hY0 hD0 hYm hDm hYI hDI hS hG
        have hDM : ∀ n, Measurable (D n) := fun n => ((hDm n).mono (𝒢.le _)).measurable
        have hGm : Measurable (fun ω => ∑' j, ENNReal.ofReal (D j ω)) :=
          Measurable.ennreal_tsum fun j => (hDM j).ennreal_ofReal
        have hfin : ∀ᵐ ω ∂P, ∑' j, ENNReal.ofReal (D j ω) < ∞ := ae_lt_top hGm hG.ne
        have hps : ∀ n ω, ENNReal.ofReal (∑ j ∈ Finset.range n, D j ω) ≤ ∑' j, ENNReal.ofReal (D j ω) :=
          fun n ω => by
            rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hD0 j ω)]
            exact ENNReal.sum_le_tsum _
        set Gt : ℝ := (∫⁻ ω, ∑' j, ENNReal.ofReal (D j ω) ∂P).toReal with hGt
        have hsI : ∀ n, Integrable (fun ω => ∑ j ∈ Finset.range n, D j ω) P := fun n =>
          integrable_finset_sum _ fun j _ => hDI j
        have hsb : ∀ n, ∫ ω, ∑ j ∈ Finset.range n, D j ω ∂P ≤ Gt := by
          intro n
          rw [integral_eq_lintegral_of_nonneg_ae
            (ae_of_all _ fun ω => Finset.sum_nonneg fun j _ => hD0 j ω) (hsI n).aestronglyMeasurable]
          exact ENNReal.toReal_mono hG.ne (lintegral_mono fun ω => hps n ω)
        have hEY : ∀ n, ∫ ω, Y n ω ∂P ≤ ∫ ω, Y 0 ω ∂P + ∫ ω, ∑ j ∈ Finset.range n, D j ω ∂P := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            have h1 := hS n Set.univ MeasurableSet.univ
            simp only [Measure.restrict_univ] at h1
            rw [integral_finset_sum _ (fun j _ => hDI j), Finset.sum_range_succ]
            rw [integral_finset_sum _ (fun j _ => hDI j)] at ih
            linarith
        set f : ℕ → Ω → ℝ := fun n ω => ∑ j ∈ Finset.range n, D j ω - Y n ω with hf
        have hfa : StronglyAdapted 𝒢 f := by
          intro n
          refine StronglyMeasurable.sub ?_ (hYm n)
          refine Finset.stronglyMeasurable_fun_sum _ fun j hj => ?_
          exact (hDm j).mono (𝒢.mono (by simp at hj; omega))
        have hfI : ∀ n, Integrable (f n) P := fun n => (hsI n).sub (hYI n)
        have hsub : Submartingale f 𝒢 P := by
          refine submartingale_of_setIntegral_le_succ hfa hfI fun n s hs => ?_
          have e : f (n + 1) = fun ω => f n ω + (D n ω + Y n ω - Y (n + 1) ω) := by
            funext ω; simp only [hf, Finset.sum_range_succ]; ring
          have hI2 : Integrable (fun ω => D n ω + Y n ω - Y (n + 1) ω) P := ((hDI n).add (hYI n)).sub (hYI (n+1))
          have hI3 : Integrable (fun ω => D n ω + Y n ω) P := (hDI n).add (hYI n)
          rw [e]
          show ∫ ω in s, f n ω ∂P ≤ ∫ ω in s, (f n ω + (D n ω + Y n ω - Y (n + 1) ω)) ∂P
          rw [integral_add (hfI n).integrableOn hI2.integrableOn,
            integral_sub hI3.integrableOn (hYI (n+1)).integrableOn,
            integral_add (hDI n).integrableOn (hYI n).integrableOn]
          have := hS n s hs
          linarith
        have hbdd : ∀ n, eLpNorm (f n) 1 P ≤ (∫ ω, Y 0 ω ∂P + 2 * Gt).toNNReal := by
          intro n
          rw [eLpNorm_one_eq_lintegral_enorm]
          have hpt : ∀ ω, ‖f n ω‖ₑ ≤ ENNReal.ofReal (∑ j ∈ Finset.range n, D j ω + Y n ω) := by
            intro ω
            rw [← ofReal_norm_eq_enorm]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 := Finset.sum_nonneg fun j (_ : j ∈ Finset.range n) => hD0 j ω
            have h2 := hY0 n ω
            rw [Real.norm_eq_abs, abs_le]; simp only [hf]; constructor <;> linarith
          refine (lintegral_mono hpt).trans ?_
          have hI4 : Integrable (fun ω => ∑ j ∈ Finset.range n, D j ω + Y n ω) P := (hsI n).add (hYI n)
          rw [← ofReal_integral_eq_lintegral_ofReal hI4
            (ae_of_all _ fun ω => add_nonneg (Finset.sum_nonneg fun j _ => hD0 j ω) (hY0 n ω)),
            integral_add (hsI n) (hYI n)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := hsb n
          have := hEY n
          linarith
        have hconv := hsub.exists_ae_tendsto_of_bdd hbdd
        filter_upwards [hconv, hfin] with ω hc hω
        obtain ⟨c, hc⟩ := hc
        obtain ⟨L, hL⟩ := hc.bddBelow_range
        refine ⟨(∑' j, ENNReal.ofReal (D j ω)).toReal - L, fun n => ?_⟩
        have h1 : f n ω ≥ L := hL ⟨n, rfl⟩
        have h2 : ∑ j ∈ Finset.range n, D j ω ≤ (∑' j, ENNReal.ofReal (D j ω)).toReal :=
          (ENNReal.ofReal_le_iff_le_toReal hω.ne).1 (hps n ω)
        simp only [hf] at h1
        linarith
      have hWsm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (W j) := fun j =>
        (((hUm j).norm.pow 2).add ((hFc.comp_stronglyMeasurable
          ((hxm j).mono (ℱ.mono j.le_succ))).norm.pow 2)).const_mul (γ (j + 1) ^ 2)
      have hDsm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (D j) := fun j =>
        ((hWsm j).indicator (ℱ.mono j.le_succ _ (hTm j))).const_mul (2 * B)
      have hDnn : ∀ j ω, 0 ≤ D j ω := fun j ω =>
        mul_nonneg (by linarith) (Set.indicator_nonneg (fun ω _ => hW0 j ω) ω)
      have hDI : ∀ j, Integrable (D j) P := fun j =>
        ((hWI j).indicator (ℱ.le _ _ (hTm j))).const_mul (2 * B)
      have hterm : ∀ j ω, ENNReal.ofReal (D j ω) = ENNReal.ofReal (2 * B) *
          {ω | ‖x j ω‖ ≤ R}.indicator
            (fun ω => ENNReal.ofReal (γ (j + 1) ^ 2 * (‖U (j + 1) ω‖ ^ 2 + ‖F (x j ω)‖ ^ 2))) ω := by
        intro j ω
        rw [hDdef]; dsimp only
        rw [ENNReal.ofReal_mul (by linarith)]
        by_cases h : ‖x j ω‖ ≤ R
        · simp [Set.indicator, h, hTdef, hWdef, hEdef]
        · simp [Set.indicator, h, hTdef]
      have hGf : ∫⁻ ω, ∑' j, ENNReal.ofReal (D (N + j) ω) ∂P < ∞ := by
        refine lt_of_le_of_lt (lintegral_mono fun ω => ENNReal.tsum_comp_le_tsum_of_injective
          (add_right_injective N) (fun j => ENNReal.ofReal (D j ω))) ?_
        simp_rw [hterm, ENNReal.tsum_mul_left]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsum
      let 𝒢 : Filtration ℕ m0 := ⟨fun n => ℱ (N + n), fun i j h => ℱ.mono (Nat.add_le_add_left h N),
        fun n => ℱ.le _⟩
      have hfinal := gen 𝒢 (fun n ω => V (x (N + n) ω)) (fun n => D (N + n))
        (fun n ω => hV0 _) (fun n ω => hDnn _ ω)
        (fun n => hVC2.continuous.comp_stronglyMeasurable (hxm (N + n)))
        (fun n => hDsm (N + n)) (fun n => (hVI (N + n)).1) (fun n => hDI (N + n))
        (fun n A hA => hS (N + n) (Nat.le_add_right N n) A hA) hGf
      filter_upwards [hfinal] with ω hω
      obtain ⟨M, hM⟩ := hω
      set M' : ℝ := M + ∑ j ∈ Finset.range N, V (x j ω) with hM'
      have hM0 : 0 ≤ M := (hV0 _).trans (hM 0)
      have hbd : ∀ n, V (x n ω) ≤ M' := by
        intro n
        have hs0 : 0 ≤ ∑ j ∈ Finset.range N, V (x j ω) := Finset.sum_nonneg fun j _ => hV0 _
        by_cases hn : N ≤ n
        · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
          have := hM i
          linarith
        · have := Finset.single_le_sum (f := fun j => V (x j ω)) (fun j _ => hV0 _)
            (Finset.mem_range.2 (not_le.1 hn))
          linarith
      have hev := h_ii.eventually (eventually_gt_atTop M')
      obtain ⟨t, ht, hts⟩ := Filter.mem_cocompact.1 hev
      obtain ⟨C, hC⟩ := ht.isBounded.exists_norm_le
      refine ⟨C, fun n => hC _ ?_⟩
      by_contra h
      have := hts h
      simp only [Set.mem_setOf_eq] at this
      linarith [hbd n]
