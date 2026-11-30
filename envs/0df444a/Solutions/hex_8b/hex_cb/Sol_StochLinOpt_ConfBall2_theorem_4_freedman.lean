-- Prove2me | solution 1 for StochLinOpt.ConfBall2.theorem_4_freedman
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:45:35.501077+00:00
-- url     : https://prove2.me/submissions/ad54fc3a-f10e-4152-93c5-47308622a561

import Mathlib
open MeasureTheory
open scoped ENNReal

namespace StochLinOpt.ConfBall2.F4
lemma aux_fr_H (x : ℝ) : 0 ≤ (x - 1) * Real.exp x + 1 := by
  have h := Real.add_one_le_exp (-x)
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos x
  nlinarith

lemma aux_fr_G_deriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => (y - 2) * Real.exp y + y + 2) ((x - 1) * Real.exp x + 1) x := by
  have h1 : HasDerivAt (fun y : ℝ => y - 2) 1 x := (hasDerivAt_id x).sub_const 2
  have h2 := (h1.mul (Real.hasDerivAt_exp x)).add (hasDerivAt_id x)
  have h3 := h2.add_const 2
  exact h3.congr_deriv (by ring)

lemma aux_fr_G_mono : Monotone (fun y : ℝ => (y - 2) * Real.exp y + y + 2) := by
  apply monotone_of_deriv_nonneg
  · intro x; exact (aux_fr_G_deriv x).differentiableAt
  · intro x; rw [(aux_fr_G_deriv x).deriv]; exact aux_fr_H x

lemma aux_fr_F_deriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ 2 / 2 - (1 - y / 3) * (Real.exp y - 1 - y))
      (((x - 2) * Real.exp x + x + 2) / 3) x := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
    simpa using (hasDerivAt_pow 2 x).div_const 2
  have h2 : HasDerivAt (fun y : ℝ => 1 - y / 3) (-(1/3)) x := by
    simpa using ((hasDerivAt_id x).div_const 3).const_sub 1
  have h3 : HasDerivAt (fun y : ℝ => Real.exp y - 1 - y) (Real.exp x - 1) x :=
    ((Real.hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id x)
  have := h1.sub (h2.mul h3)
  exact this.congr_deriv (by ring)

lemma aux_fr_exp_ineq (y : ℝ) : (1 - y / 3) * (Real.exp y - 1 - y) ≤ y ^ 2 / 2 := by
  set F : ℝ → ℝ := fun y => y ^ 2 / 2 - (1 - y / 3) * (Real.exp y - 1 - y) with hF
  have hG0 : ((0:ℝ) - 2) * Real.exp 0 + 0 + 2 = 0 := by simp
  have hcont : Continuous F := by
    rw [hF]; fun_prop
  have hdiff : Differentiable ℝ F := fun x => (aux_fr_F_deriv x).differentiableAt
  have hF0 : F 0 = 0 := by simp [hF]
  suffices 0 ≤ F y by simp only [hF] at this; linarith
  rcases le_total y 0 with hy | hy
  · have hanti : AntitoneOn F (Set.Iic 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic 0) hcont.continuousOn hdiff.differentiableOn
      intro x hx
      rw [interior_Iic] at hx
      rw [(aux_fr_F_deriv x).deriv]
      have := aux_fr_G_mono (le_of_lt (Set.mem_Iio.mp hx))
      simp only at this
      linarith
    have := hanti (Set.mem_Iic.mpr hy) (Set.mem_Iic.mpr le_rfl) hy
    linarith
  · have hmono : MonotoneOn F (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn hdiff.differentiableOn
      intro x hx
      rw [interior_Ici] at hx
      rw [(aux_fr_F_deriv x).deriv]
      have := aux_fr_G_mono (le_of_lt (Set.mem_Ioi.mp hx))
      simp only at this
      linarith
    have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
    linarith

lemma aux_fr_pw (l b x : ℝ) (hl : 0 < l) (hd : 0 < 1 - l * b / 3) (hx : x ≤ b) :
    Real.exp (l * x) ≤ 1 + l * x + l ^ 2 / (2 * (1 - l * b / 3)) * x ^ 2 := by
  have h1 := aux_fr_exp_ineq (l * x)
  have h2 : 0 ≤ Real.exp (l * x) - 1 - l * x := by
    have := Real.add_one_le_exp (l * x); linarith
  have h3 : l * x ≤ l * b := mul_le_mul_of_nonneg_left hx hl.le
  have h4 : (1 - l * b / 3) * (Real.exp (l * x) - 1 - l * x) ≤ (l * x) ^ 2 / 2 := by
    calc (1 - l * b / 3) * (Real.exp (l * x) - 1 - l * x)
        ≤ (1 - l * x / 3) * (Real.exp (l * x) - 1 - l * x) := by
          apply mul_le_mul_of_nonneg_right _ h2; linarith
      _ ≤ _ := h1
  have h5 : Real.exp (l * x) - 1 - l * x ≤ l ^ 2 / (2 * (1 - l * b / 3)) * x ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  linarith

lemma aux_fr_int_condExp {Ω : Type*} {m mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (hm : m ≤ mΩ) (Y Z : Ω → ℝ) (hY : StronglyMeasurable[m] Y)
    (hYZ : Integrable (fun ω => Y ω * Z ω) P) (hZ : Integrable Z P) :
    ∫ ω, Y ω * Z ω ∂P = ∫ ω, Y ω * (P[Z | m]) ω ∂P := by
  calc ∫ ω, Y ω * Z ω ∂P = ∫ ω, (P[Y * Z | m]) ω ∂P := (integral_condExp hm).symm
    _ = ∫ ω, (Y * P[Z | m]) ω ∂P :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hY hYZ hZ)
    _ = _ := rfl


/-- pull-out property for the conditional Lebesgue expectation -/
theorem lintegral_mul_condLExp {Ω : Type*} {m m' : MeasurableSpace Ω} (μ : Measure[m] Ω)
    (hm : m' ≤ m) [SigmaFinite (μ.trim hm)] {g f : Ω → ℝ≥0∞}
    (hg : Measurable[m'] g) (hf : Measurable[m] f) :
    ∫⁻ ω, g ω * f ω ∂μ = ∫⁻ ω, g ω * condLExp m' μ f ω ∂μ := by
  have hc : Measurable[m] (condLExp m' μ f) := measurable_condLExp' _ _ _
  have h1 : ∫⁻ ω, g ω * f ω ∂μ = ∫⁻ ω, g ω ∂((μ.withDensity f).trim hm) := by
    rw [lintegral_trim hm hg, lintegral_withDensity_eq_lintegral_mul μ hf (hg.mono hm le_rfl)]
    simp only [Pi.mul_apply, mul_comm]
  have h2 : ∫⁻ ω, g ω * condLExp m' μ f ω ∂μ =
      ∫⁻ ω, g ω ∂((μ.withDensity (condLExp m' μ f)).trim hm) := by
    rw [lintegral_trim hm hg, lintegral_withDensity_eq_lintegral_mul μ hc (hg.mono hm le_rfl)]
    simp only [Pi.mul_apply, mul_comm]
  have h3 : (μ.withDensity f).trim hm = (μ.withDensity (condLExp m' μ f)).trim hm := by
    ext s hs
    rw [trim_measurableSet_eq hm hs, trim_measurableSet_eq hm hs, withDensity_apply _ (hm s hs),
      withDensity_apply _ (hm s hs), setLIntegral_condLExp hm]
    exact hs
  rw [h1, h2, h3]

lemma key_step {Ω : Type*} {m m' : MeasurableSpace Ω} (P : Measure[m] Ω) [IsProbabilityMeasure P]
    (hm : m' ≤ m) (X : Ω → ℝ) (hX : Measurable[m] X) (hXi : Integrable X P)
    (hmds : P[X | m'] =ᵐ[P] 0) (b l c : ℝ) (hc : 0 ≤ c)
    (hpw : ∀ x ≤ b, Real.exp (l * x) ≤ 1 + l * x + c * x ^ 2) (hl : 0 ≤ l)
    (hb : ∀ᵐ ω ∂P, X ω ≤ b) (H : Ω → ℝ) (hH : Measurable[m'] H) (hH0 : ∀ ω, 0 ≤ H ω) (K : ℝ)
    (hHK : ∀ᵐ ω ∂P, H ω ≤ K) :
    ∫⁻ ω, ENNReal.ofReal (H ω) * ENNReal.ofReal (Real.exp (l * X ω)) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal (H ω) *
        (1 + ENNReal.ofReal c * P⁻[fun ω' => ENNReal.ofReal (X ω' ^ 2) | m'] ω) ∂P := by
  set V := P⁻[fun ω' => ENNReal.ofReal (X ω' ^ 2) | m'] with hVdef
  set A : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (H ω) with hA
  have hAm' : Measurable[m'] A := ENNReal.measurable_ofReal.comp hH
  have hAm : Measurable[m] A := hAm'.mono hm le_rfl
  have hHm : Measurable[m] H := hH.mono hm le_rfl
  have hVm : Measurable[m] V := measurable_condLExp' _ _ _
  set Xp : Ω → ℝ := fun ω => max (X ω) 0
  set Xn : Ω → ℝ := fun ω => max (-X ω) 0
  -- pointwise
  have hpt : ∀ᵐ ω ∂P, A ω * ENNReal.ofReal (Real.exp (l * X ω)) + A ω * ENNReal.ofReal (l * Xn ω)
      ≤ A ω + A ω * ENNReal.ofReal (l * Xp ω) +
        ENNReal.ofReal c * (A ω * ENNReal.ofReal (X ω ^ 2)) := by
    filter_upwards [hb] with ω hω
    have hr := hpw (X ω) hω
    have hsplit : X ω = Xp ω - Xn ω := by
      simp only [Xp, Xn]; rcases le_total (X ω) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    have hXp : 0 ≤ Xp ω := le_max_right _ _
    have hXn : 0 ≤ Xn ω := le_max_right _ _
    have hreal : Real.exp (l * X ω) + l * Xn ω ≤ 1 + l * Xp ω + c * X ω ^ 2 := by
      rw [hsplit] at hr ⊢; nlinarith
    have e1 : ENNReal.ofReal (Real.exp (l * X ω)) + ENNReal.ofReal (l * Xn ω) ≤
        1 + ENNReal.ofReal (l * Xp ω) + ENNReal.ofReal c * ENNReal.ofReal (X ω ^ 2) := by
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity), ← ENNReal.ofReal_mul hc,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal hreal
    calc A ω * ENNReal.ofReal (Real.exp (l * X ω)) + A ω * ENNReal.ofReal (l * Xn ω)
        = A ω * (ENNReal.ofReal (Real.exp (l * X ω)) + ENNReal.ofReal (l * Xn ω)) := by ring
      _ ≤ A ω * (1 + ENNReal.ofReal (l * Xp ω) + ENNReal.ofReal c * ENNReal.ofReal (X ω ^ 2)) :=
          by gcongr
      _ = _ := by ring
  have hXm2 : Measurable[m] (fun ω => ENNReal.ofReal (X ω ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hX.pow_const 2)
  have hXpm : Measurable[m] Xp := hX.max measurable_const
  have hXnm : Measurable[m] Xn := hX.neg.max measurable_const
  -- integrate
  have hint := lintegral_mono_ae hpt
  have m1 : Measurable[m] (fun ω => A ω * ENNReal.ofReal (Real.exp (l * X ω))) :=
    hAm.mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hX.const_mul l)))
  have m2 : Measurable[m] (fun ω => A ω + A ω * ENNReal.ofReal (l * Xp ω)) :=
    hAm.add (hAm.mul (ENNReal.measurable_ofReal.comp (hXpm.const_mul l)))
  have m3 : Measurable[m] (fun ω => A ω * ENNReal.ofReal (X ω ^ 2)) := hAm.mul hXm2
  rw [lintegral_add_left m1, lintegral_add_left m2, lintegral_add_left hAm,
    lintegral_const_mul _ m3, lintegral_mul_condLExp P hm hAm' hXm2] at hint
  -- the drift terms cancel
  have hbdd : ∀ᵐ ω ∂P, ‖H ω‖ ≤ max K 0 := by
    filter_upwards [hHK] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (hH0 ω)]; exact le_max_of_le_left hω
  have hHae : AEStronglyMeasurable[m] H P := hHm.aestronglyMeasurable
  have iP : Integrable (fun ω => H ω * (l * Xp ω)) P :=
    ((hXi.pos_part).const_mul l).bdd_mul hHae hbdd
  have iN : Integrable (fun ω => H ω * (l * Xn ω)) P :=
    ((hXi.neg.pos_part).const_mul l).bdd_mul hHae hbdd
  have iX : Integrable (fun ω => H ω * X ω) P := hXi.bdd_mul hHae hbdd
  have h0 : ∫ ω, H ω * X ω ∂P = 0 := by
    rw [aux_fr_int_condExp P hm H X hH.stronglyMeasurable iX hXi]
    rw [integral_congr_ae (g := fun _ => (0:ℝ)) ?_]
    · simp
    filter_upwards [hmds] with ω hω
    simp [hω]
  have hPN : ∫ ω, H ω * (l * Xp ω) ∂P = ∫ ω, H ω * (l * Xn ω) ∂P := by
    have : (fun ω => H ω * (l * Xp ω)) = fun ω => H ω * (l * Xn ω) + l * (H ω * X ω) := by
      funext ω
      have hsplit : X ω = Xp ω - Xn ω := by
        simp only [Xp, Xn]; rcases le_total (X ω) 0 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      rw [hsplit]; ring
    rw [this, integral_add iN (iX.const_mul l), integral_const_mul, h0]; ring
  have hlP : ∫⁻ ω, A ω * ENNReal.ofReal (l * Xp ω) ∂P =
      ENNReal.ofReal (∫ ω, H ω * (l * Xp ω) ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal iP
      (Filter.Eventually.of_forall fun ω => mul_nonneg (hH0 ω) (by positivity))]
    refine lintegral_congr (fun ω => ?_)
    simp only [A]; rw [ENNReal.ofReal_mul (hH0 ω)]
  have hlN : ∫⁻ ω, A ω * ENNReal.ofReal (l * Xn ω) ∂P =
      ENNReal.ofReal (∫ ω, H ω * (l * Xn ω) ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal iN
      (Filter.Eventually.of_forall fun ω => mul_nonneg (hH0 ω) (by positivity))]
    refine lintegral_congr (fun ω => ?_)
    simp only [A]; rw [ENNReal.ofReal_mul (hH0 ω)]
  rw [hlP, hlN, hPN] at hint
  have hcancel : ∫⁻ ω, A ω * ENNReal.ofReal (Real.exp (l * X ω)) ∂P ≤
      ∫⁻ ω, A ω ∂P + ENNReal.ofReal c * ∫⁻ ω, A ω * V ω ∂P := by
    refine ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (a := ENNReal.ofReal
      (∫ ω, H ω * (l * Xn ω) ∂P)) ?_
    calc _ ≤ _ := hint
      _ = _ := by ring
  refine hcancel.trans (le_of_eq ?_)
  simp only [mul_add, mul_one]
  rw [lintegral_add_left hAm]
  congr 1
  have m4 : Measurable[m] (fun ω => A ω * V ω) := hAm.mul hVm
  rw [← lintegral_const_mul _ m4]
  refine lintegral_congr (fun ω => ?_)
  simp only [A]; ring

end StochLinOpt.ConfBall2.F4

namespace StochLinOpt.ConfBall2.F4

/-- the compensator factor `exp(-c y)` (and `0` at `y = ∞`) -/
noncomputable def gfac (c : ℝ) (y : ℝ≥0∞) : ℝ := if y = ⊤ then 0 else Real.exp (-c * y.toReal)

lemma gfac_meas (c : ℝ) : Measurable (gfac c) := by
  unfold gfac
  exact Measurable.ite (measurableSet_singleton ⊤) measurable_const
    (Real.measurable_exp.comp (measurable_const.mul ENNReal.measurable_toReal))

lemma gfac_nonneg (c : ℝ) (y : ℝ≥0∞) : 0 ≤ gfac c y := by
  unfold gfac; split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

lemma gfac_le_one {c : ℝ} (hc : 0 ≤ c) (y : ℝ≥0∞) : gfac c y ≤ 1 := by
  unfold gfac; split_ifs
  · norm_num
  · apply Real.exp_le_one_iff.mpr
    have := ENNReal.toReal_nonneg (a := y)
    nlinarith

lemma gfac_mul_le {c : ℝ} (hc : 0 ≤ c) (y : ℝ≥0∞) :
    ENNReal.ofReal (gfac c y) * (1 + ENNReal.ofReal c * y) ≤ 1 := by
  unfold gfac
  split_ifs with h
  · simp
  · have hy : y = ENNReal.ofReal y.toReal := (ENNReal.ofReal_toReal h).symm
    have hr := ENNReal.toReal_nonneg (a := y)
    rw [hy, ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num)
      (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.toReal_ofReal hr]
    apply ENNReal.ofReal_le_ofReal
    have h1 := Real.add_one_le_exp (c * y.toReal)
    have h2 : Real.exp (-c * y.toReal) * Real.exp (c * y.toReal) = 1 := by
      rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos (-c * y.toReal)
    nlinarith

theorem core {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℕ m) (X : ℕ → Ω → ℝ) (T : ℕ) (b l c : ℝ)
    (hl : 0 ≤ l) (hc : 0 ≤ c) (hpw : ∀ x ≤ b, Real.exp (l * x) ≤ 1 + l * x + c * x ^ 2)
    (hmeas : ∀ i ∈ Finset.Icc 1 T, StronglyMeasurable[F i] (X i))
    (hint : ∀ i ∈ Finset.Icc 1 T, Integrable (X i) P)
    (hmds : ∀ i ∈ Finset.Icc 1 T, P[X i | F (i - 1)] =ᵐ[P] 0)
    (hstep : ∀ i ∈ Finset.Icc 1 T, ∀ᵐ ω ∂P, X i ω ≤ b)
    (V : ℕ → Ω → ℝ≥0∞) (hV : ∀ i, V i = P⁻[fun ω' => ENNReal.ofReal (X i ω' ^ 2) | F (i - 1)]) :
    ∀ k ≤ T, ∫⁻ ω, ENNReal.ofReal (Real.exp (l * ∑ i ∈ Finset.Icc 1 k, X i ω) *
      ∏ i ∈ Finset.Icc 1 k, gfac c (V i ω)) ∂P ≤ 1 := by
  have hVm : ∀ i, Measurable[F (i - 1)] (V i) := fun i => by
    rw [hV]; exact measurable_condLExp _ _ _
  have hgood : ∀ᵐ ω ∂P, ∀ i ∈ Finset.Icc 1 T, X i ω ≤ b := by
    rw [Filter.eventually_all_finset]; exact hstep
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have ihk := ih (by omega)
    have hk1 : k + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, hk⟩
    set H : Ω → ℝ := fun ω => Real.exp (l * ∑ i ∈ Finset.Icc 1 k, X i ω) *
      (∏ i ∈ Finset.Icc 1 k, gfac c (V i ω)) * gfac c (V (k+1) ω) with hHdef
    have hHm : Measurable[F k] H := by
      have hS : Measurable[F k] (fun ω => ∑ i ∈ Finset.Icc 1 k, X i ω) :=
        Finset.measurable_sum _ (fun i hi =>
          ((hmeas i (by simp at hi ⊢; omega)).measurable).mono (F.mono (by simp at hi; omega))
            le_rfl)
      have hP : Measurable[F k] (fun ω => ∏ i ∈ Finset.Icc 1 k, gfac c (V i ω)) :=
        Finset.measurable_prod _ (fun i hi =>
          (gfac_meas c).comp ((hVm i).mono (F.mono (by simp at hi; omega)) le_rfl))
      have hg : Measurable[F k] (fun ω => gfac c (V (k+1) ω)) := (gfac_meas c).comp (hVm (k+1))
      exact ((Real.measurable_exp.comp (hS.const_mul l)).mul hP).mul hg
    have hH0 : ∀ ω, 0 ≤ H ω := fun ω =>
      mul_nonneg (mul_nonneg (Real.exp_pos _).le
        (Finset.prod_nonneg (fun i _ => gfac_nonneg c _))) (gfac_nonneg c _)
    have hHK : ∀ᵐ ω ∂P, H ω ≤ Real.exp (l * ∑ i ∈ Finset.Icc 1 k, b) := by
      filter_upwards [hgood] with ω hω
      have h1 : ∑ i ∈ Finset.Icc 1 k, X i ω ≤ ∑ i ∈ Finset.Icc 1 k, b :=
        Finset.sum_le_sum (fun i hi => hω i (by simp at hi ⊢; omega))
      have h2 : ∏ i ∈ Finset.Icc 1 k, gfac c (V i ω) ≤ 1 :=
        Finset.prod_le_one (fun i _ => gfac_nonneg c _) (fun i _ => gfac_le_one hc _)
      have h3 := gfac_le_one hc (V (k+1) ω)
      have h4 : Real.exp (l * ∑ i ∈ Finset.Icc 1 k, X i ω) ≤
          Real.exp (l * ∑ i ∈ Finset.Icc 1 k, b) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 hl)
      have h5 := Real.exp_pos (l * ∑ i ∈ Finset.Icc 1 k, X i ω)
      have h6 : 0 ≤ ∏ i ∈ Finset.Icc 1 k, gfac c (V i ω) :=
        Finset.prod_nonneg (fun i _ => gfac_nonneg c _)
      have h7 := gfac_nonneg c (V (k+1) ω)
      calc H ω ≤ Real.exp (l * ∑ i ∈ Finset.Icc 1 k, X i ω) * 1 * 1 := by
            simp only [hHdef]; gcongr
        _ ≤ _ := by simpa using h4
    have hXm : Measurable[m] (X (k+1)) := ((hmeas _ hk1).measurable).mono (F.le _) le_rfl
    have hks := key_step P (F.le k) (X (k+1)) hXm (hint _ hk1) (hmds _ hk1) b l c hc hpw hl
      (hstep _ hk1) H hHm hH0 _ hHK
    have hfun : (fun ω => ENNReal.ofReal (Real.exp (l * ∑ i ∈ Finset.Icc 1 (k+1), X i ω) *
        ∏ i ∈ Finset.Icc 1 (k+1), gfac c (V i ω))) =
        fun ω => ENNReal.ofReal (H ω) * ENNReal.ofReal (Real.exp (l * X (k+1) ω)) := by
      funext ω
      rw [← ENNReal.ofReal_mul (hH0 ω), Finset.sum_Icc_succ_top (by omega),
        Finset.prod_Icc_succ_top (by omega)]
      congr 1
      simp only [hHdef, mul_add, Real.exp_add]
      ring
    rw [hfun]
    refine hks.trans (le_trans (lintegral_mono (fun ω => ?_)) ihk)
    have hV' : V (k+1) ω = P⁻[fun ω' => ENNReal.ofReal (X (k+1) ω' ^ 2) | F k] ω := by
      rw [hV]; rfl
    rw [← hV']
    simp only [hHdef]
    rw [ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le
      (Finset.prod_nonneg (fun i _ => gfac_nonneg c _))), mul_assoc]
    calc _ ≤ ENNReal.ofReal (Real.exp (l * ∑ i ∈ Finset.Icc 1 k, X i ω) *
          ∏ i ∈ Finset.Icc 1 k, gfac c (V i ω)) * 1 := by
          gcongr; exact gfac_mul_le hc _
      _ = _ := mul_one _

end StochLinOpt.ConfBall2.F4

open StochLinOpt.ConfBall2.F4

theorem solution {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℕ m) (X : ℕ → Ω → ℝ) (T : ℕ) {a b v : ℝ}
    (ha : 0 < a) (hv : 0 < v)
    (hmeas : ∀ i ∈ Finset.Icc 1 T, StronglyMeasurable[F i] (X i))
    (hint : ∀ i ∈ Finset.Icc 1 T, Integrable (X i) P)
    (hmds : ∀ i ∈ Finset.Icc 1 T, P[X i | F (i - 1)] =ᵐ[P] 0)
    (hstep : ∀ i ∈ Finset.Icc 1 T, ∀ᵐ ω ∂P, X i ω ≤ b) :
    P {ω | a ≤ ∑ i ∈ Finset.Icc 1 T, X i ω ∧
        ∑ i ∈ Finset.Icc 1 T, P⁻[fun ω' => ENNReal.ofReal (X i ω' ^ 2) | F (i - 1)] ω
          ≤ ENNReal.ofReal v}
      ≤ ENNReal.ofReal (Real.exp (-(a ^ 2) / (2 * v + 2 * a * b / 3))) := by
  by_cases hD : 2 * v + 2 * a * b / 3 ≤ 0
  · have h1 : 1 ≤ Real.exp (-(a ^ 2) / (2 * v + 2 * a * b / 3)) := by
      apply Real.one_le_exp
      exact div_nonneg_of_nonpos (by nlinarith) hD
    calc _ ≤ (1 : ℝ≥0∞) := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal h1
  push Not at hD
  have hD' : 0 < v + a * b / 3 := by linarith
  set l := a / (v + a * b / 3) with hl_def
  have hl : 0 < l := div_pos ha hD'
  have hne' : v * 3 + a * b ≠ 0 := by
    have : 0 < v * 3 + a * b := by linarith
    exact this.ne'
  have hd : 1 - l * b / 3 = v / (v + a * b / 3) := by
    have hne : v + a * b / 3 ≠ 0 := hD'.ne'
    rw [hl_def]
    field_simp
    ring
  have hdpos : 0 < 1 - l * b / 3 := by rw [hd]; exact div_pos hv hD'
  set c := l ^ 2 / (2 * (1 - l * b / 3)) with hc_def
  have hc : 0 ≤ c := by positivity
  have hpw : ∀ x ≤ b, Real.exp (l * x) ≤ 1 + l * x + c * x ^ 2 := fun x hx =>
    aux_fr_pw l b x hl hdpos hx
  set V : ℕ → Ω → ℝ≥0∞ := fun i => P⁻[fun ω' => ENNReal.ofReal (X i ω' ^ 2) | F (i - 1)]
    with hVdef
  have hcore := core P F X T b l c hl.le hc hpw hmeas hint hmds hstep V (fun i => rfl) T le_rfl
  set W : Ω → ℝ := fun ω => Real.exp (l * ∑ i ∈ Finset.Icc 1 T, X i ω) *
      ∏ i ∈ Finset.Icc 1 T, gfac c (V i ω) with hW
  have hWm : Measurable[m] (fun ω => ENNReal.ofReal (W ω)) := by
    have hS : Measurable[m] (fun ω => ∑ i ∈ Finset.Icc 1 T, X i ω) :=
      Finset.measurable_sum _ (fun i hi => ((hmeas i hi).measurable).mono (F.le _) le_rfl)
    have hP : Measurable[m] (fun ω => ∏ i ∈ Finset.Icc 1 T, gfac c (V i ω)) :=
      Finset.measurable_prod _ (fun i _ => (gfac_meas c).comp (measurable_condLExp' _ _ _))
    exact ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp (hS.const_mul l)).mul hP)
  set ε := Real.exp (l * a - c * v) with hε
  have hεpos : 0 < ε := Real.exp_pos _
  have hsub : {ω | a ≤ ∑ i ∈ Finset.Icc 1 T, X i ω ∧
        ∑ i ∈ Finset.Icc 1 T, P⁻[fun ω' => ENNReal.ofReal (X i ω' ^ 2) | F (i - 1)] ω
          ≤ ENNReal.ofReal v} ⊆ {ω | ENNReal.ofReal ε ≤ ENNReal.ofReal (W ω)} := by
    intro ω hω
    obtain ⟨h1, h2⟩ := hω
    change ∑ i ∈ Finset.Icc 1 T, V i ω ≤ ENNReal.ofReal v at h2
    simp only [Set.mem_ofPred_eq]
    apply ENNReal.ofReal_le_ofReal
    have hfin : ∀ i ∈ Finset.Icc 1 T, V i ω ≠ ⊤ := by
      have hne : ∑ i ∈ Finset.Icc 1 T, V i ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2
      exact ENNReal.sum_ne_top.mp hne
    have hprod : ∏ i ∈ Finset.Icc 1 T, gfac c (V i ω) =
        Real.exp (-c * ∑ i ∈ Finset.Icc 1 T, (V i ω).toReal) := by
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl (fun i hi => ?_)
      unfold gfac; rw [if_neg (hfin i hi)]
    have hsumr : ∑ i ∈ Finset.Icc 1 T, (V i ω).toReal ≤ v := by
      rw [← ENNReal.toReal_sum hfin]
      exact ENNReal.toReal_le_of_le_ofReal hv.le h2
    simp only [hW, hprod, ← Real.exp_add, hε]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left h1 hl.le, mul_le_mul_of_nonneg_left hsumr hc]
  have hmk := mul_meas_ge_le_lintegral₀ (hWm.aemeasurable (μ := P)) (ENNReal.ofReal ε)
  have hle : ENNReal.ofReal ε * P {ω | ENNReal.ofReal ε ≤ ENNReal.ofReal (W ω)} ≤ 1 :=
    hmk.trans hcore
  have halg : ε⁻¹ = Real.exp (-(a ^ 2) / (2 * v + 2 * a * b / 3)) := by
    rw [hε, ← Real.exp_neg]
    congr 1
    rw [hc_def, hd, hl_def]
    field_simp
    ring
  refine (measure_mono hsub).trans ?_
  rw [← halg, ENNReal.ofReal_inv_of_pos hεpos, ENNReal.le_inv_iff_mul_le, mul_comm]
  exact hle
