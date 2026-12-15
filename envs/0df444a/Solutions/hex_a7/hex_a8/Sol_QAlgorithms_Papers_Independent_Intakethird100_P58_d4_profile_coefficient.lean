-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P58.d4_profile_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:00:14.609591+00:00
-- url     : https://prove2.me/submissions/f4e83dd7-b170-403d-84e4-99899f095e37

import Definitions.hex_25.hex_fe.Def_QAlgorithms_Papers_Independent_Intakethird100_P58

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
open QAlgorithms.Papers.Independent.Intakethird100.P58

lemma Q_pos (z : ℝ) : 0 < 1 + z + z ^ 2 := by nlinarith [sq_nonneg (z + 1/2)]

lemma hasDerivAt_Q (z : ℝ) : HasDerivAt (fun z : ℝ => 1 + z + z ^ 2) (1 + 2 * z) z := by
  have h := ((hasDerivAt_id' z).const_add 1).add (hasDerivAt_pow 2 z)
  exact h.congr_deriv (by ring)

lemma hasDerivAt_d4G (z : ℝ) : HasDerivAt d4G (d4GPrime z) z := by
  have h3 : (0:ℝ) < Real.sqrt 3 := by positivity
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hQ := Q_pos z
  have h1 : HasDerivAt (fun z : ℝ => (1 + 2 * z) / Real.sqrt 3) (2 / Real.sqrt 3) z := by
    have := (((hasDerivAt_id' z).const_mul 2).const_add 1).div_const (Real.sqrt 3)
    exact this.congr_deriv (by simp)
  have h2 := (h1.arctan).div_const (Real.sqrt 3) |>.neg
  have h5 := ((hasDerivAt_Q z).log hQ.ne').div_const 2 |>.neg
  have h6 := (h2.add h5).add_const (Real.pi / (6 * Real.sqrt 3))
  have hf : d4G = fun x => ((-fun x => Real.arctan ((1 + 2 * x) / Real.sqrt 3) / Real.sqrt 3) +
      -fun x => Real.log (1 + x + x ^ 2) / 2) x + Real.pi / (6 * Real.sqrt 3) := by
    funext x; simp only [d4G, Pi.add_apply, Pi.neg_apply]; ring
  rw [hf]
  refine h6.congr_deriv ?_
  unfold d4GPrime
  rw [div_pow, hs]
  field_simp
  have : Real.sqrt 3 * Real.sqrt 3 = 3 := by nlinarith
  nlinarith [this]

lemma deriv_d4G : deriv d4G = d4GPrime := funext fun z => (hasDerivAt_d4G z).deriv

lemma d4G_zero : d4G 0 = 0 := by
  unfold d4G
  simp only [mul_zero, add_zero, div_eq_mul_inv, one_mul]
  rw [Real.arctan_inv_sqrt_three]
  simp; ring

lemma hasDerivAt_d4GPrime (z : ℝ) :
    HasDerivAt d4GPrime ((2 * z + z ^ 2) / (1 + z + z ^ 2) ^ 2) z := by
  have hQ := Q_pos z
  have h1 : HasDerivAt (fun z : ℝ => -(1 + z)) (-1) z := by
    exact (((hasDerivAt_id' z).const_add 1).neg).congr_deriv (by simp)
  have := h1.div (hasDerivAt_Q z) hQ.ne'
  have hf : d4GPrime = fun z => -(1 + z) / (1 + z + z ^ 2) := rfl
  rw [hf]
  refine this.congr_deriv ?_
  field_simp; ring

lemma vanish (p q A : ℝ → ℝ) (hd : ∀ z ∈ Ioo (0:ℝ) 1, HasDerivAt p (q z) z)
    (hc : ContinuousAt p 1)
    (heq : ∀ z ∈ Ioo (0:ℝ) 1, q z * (2 * z * (1 - z ^ 3)) = p z * A z)
    (hA : ∀ z ∈ Ioo (0:ℝ) 1, 4 + 2 * z ^ 3 ≤ A z) : ∀ z ∈ Ioo (0:ℝ) 1, p z = 0 := by
  set G : ℝ → ℝ := fun z => (p z * (1 - z)) ^ 2 with hG
  have hGd : ∀ z ∈ Ioo (0:ℝ) 1,
      HasDerivAt G (2 * (p z * (1 - z)) * (q z * (1 - z) - p z)) z := by
    intro z hz
    have h1 := ((hd z hz).mul ((hasDerivAt_id' z).const_sub 1)).pow 2
    refine h1.congr_deriv ?_
    simp only [Pi.mul_apply]; push_cast; ring
  have hmono : MonotoneOn G (Ioo 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 1)
      (fun y hy => (hGd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hGd y (interior_subset hy)).hasDerivWithinAt) ?_
    intro z hz
    rw [interior_Ioo] at hz
    obtain ⟨h0, h1⟩ := hz
    have hQ := Q_pos z
    have key : 2 * z * (1 + z + z ^ 2) * (2 * (p z * (1 - z)) * (q z * (1 - z) - p z)) =
        2 * p z ^ 2 * (1 - z) * (A z - 2 * z * (1 + z + z ^ 2)) := by
      linear_combination (2 * p z * (1 - z)) * heq z ⟨h0, h1⟩
    have hA' := hA z ⟨h0, h1⟩
    have hr : 0 ≤ 2 * p z ^ 2 * (1 - z) * (A z - 2 * z * (1 + z + z ^ 2)) := by
      apply mul_nonneg
      · apply mul_nonneg; positivity; linarith
      · nlinarith
    have hpos : 0 < 2 * z * (1 + z + z ^ 2) := by positivity
    rw [← key] at hr
    exact (mul_nonneg_iff_of_pos_left hpos).mp hr
  have hlim : Tendsto G (𝓝[<] 1) (𝓝 0) := by
    have : ContinuousAt G 1 := (hc.mul (continuousAt_const.sub continuousAt_id)).pow 2
    have h2 := this.tendsto
    simp only [hG, sub_self, mul_zero] at h2
    norm_num at h2
    exact h2.mono_left nhdsWithin_le_nhds
  intro z0 hz0
  have hle : G z0 ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hz0.2] with z hz
    exact hmono hz0 ⟨hz0.1.trans hz.1, hz.2⟩ hz.1.le
  have h1 : 1 - z0 ≠ 0 := by linarith [hz0.2]
  have : (p z0 * (1 - z0)) ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  rcases mul_eq_zero.mp this with h | h
  · exact h
  · exact absurd h h1

lemma zero_Icc (p : ℝ → ℝ) (h0 : ContinuousAt p 0) (h1 : ContinuousAt p 1)
    (h : ∀ z ∈ Ioo (0:ℝ) 1, p z = 0) : ∀ z ∈ Icc (0:ℝ) 1, p z = 0 := by
  intro z hz
  rcases eq_or_lt_of_le hz.1 with hz0 | hz0
  · subst hz0
    have t1 : Tendsto p (𝓝[>] 0) (𝓝 (p 0)) := h0.tendsto.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto p (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with x hx
      exact (h x hx).symm
    exact tendsto_nhds_unique t1 t2
  rcases eq_or_lt_of_le hz.2 with hz1 | hz1
  · subst hz1
    have t1 : Tendsto p (𝓝[<] 1) (𝓝 (p 1)) := h1.tendsto.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto p (𝓝[<] 1) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with x hx
      exact (h x hx).symm
    exact tendsto_nhds_unique t1 t2
  exact h z ⟨hz0, hz1⟩

lemma const_Icc (k : ℝ → ℝ) (hk : ∀ z ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ k z)
    (hd : ∀ z ∈ Ioo (0:ℝ) 1, deriv k z = 0) : ∀ z ∈ Icc (0:ℝ) 1, k z = k 0 := by
  intro z hz
  rcases eq_or_lt_of_le hz.1 with hz0 | hz0
  · rw [← hz0]
  obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_slope k hz0
    (fun x hx => (hk x ⟨hx.1, hx.2.trans hz.2⟩).continuousAt.continuousWithinAt)
    (fun x hx => (hk x ⟨hx.1.le, hx.2.le.trans hz.2⟩).differentiableWithinAt)
  rw [hd c ⟨hc.1, hc.2.trans_le hz.2⟩] at hc'
  have : z - 0 ≠ 0 := by linarith
  field_simp at hc'
  linarith

lemma d4GPrime_ode (z : ℝ) :
    4 + 4 * d4GPrime z + 2 * z ^ 3 * d4GPrime z -
      2 * z * ((2 * z + z ^ 2) / (1 + z + z ^ 2) ^ 2) +
      2 * z ^ 4 * ((2 * z + z ^ 2) / (1 + z + z ^ 2) ^ 2) = 0 := by
  have hQ := (Q_pos z).ne'
  unfold d4GPrime
  field_simp
  ring

lemma contDiff_d4GPrime : ContDiff ℝ ⊤ d4GPrime := by
  unfold d4GPrime
  exact ContDiff.div (by fun_prop) (by fun_prop) (fun x => (Q_pos x).ne')

lemma contDiff_d4G : ContDiff ℝ 2 d4G := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hasDerivAt_d4G x).differentiableAt, by simp, ?_⟩
  rw [deriv_d4G]; exact contDiff_d4GPrime.of_le le_top

lemma taylor : Asymptotics.IsBigO (nhds (0 : ℝ))
      (fun z => d4G z - (-z + z ^ 3 / 3 - z ^ 4 / 4 + z ^ 6 / 6 - z ^ 7 / 7 + z ^ 9 / 9))
      (fun z => z ^ 10) := by
  set D : ℝ → ℝ := fun z => d4G z - (-z + z ^ 3 / 3 - z ^ 4 / 4 + z ^ 6 / 6 - z ^ 7 / 7 + z ^ 9 / 9)
    with hD
  have hDd : ∀ w, HasDerivAt D (-(1 + w) * w ^ 9 / (1 + w + w ^ 2)) w := by
    intro w
    have hP : HasDerivAt (fun z : ℝ => -z + z ^ 3 / 3 - z ^ 4 / 4 + z ^ 6 / 6 - z ^ 7 / 7 + z ^ 9 / 9)
        (-1 + w ^ 2 - w ^ 3 + w ^ 5 - w ^ 6 + w ^ 8) w := by
      have := (((((hasDerivAt_id' w).neg.add ((hasDerivAt_pow 3 w).div_const 3)).sub
        ((hasDerivAt_pow 4 w).div_const 4)).add ((hasDerivAt_pow 6 w).div_const 6)).sub
        ((hasDerivAt_pow 7 w).div_const 7)).add ((hasDerivAt_pow 9 w).div_const 9)
      exact this.congr_deriv (by push_cast; ring)
    refine ((hasDerivAt_d4G w).sub hP).congr_deriv ?_
    have hQ := (Q_pos w).ne'
    unfold d4GPrime
    field_simp
    ring
  have hD0 : D 0 = 0 := by simp [hD, d4G_zero]
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 1/2)] with z hz
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hz
  have hb : ∀ w ∈ Icc (-|z|) |z|, ‖-(1 + w) * w ^ 9 / (1 + w + w ^ 2)‖ ≤ 2 * |z| ^ 9 := by
    intro w hw
    have hw' : |w| ≤ |z| := abs_le.mpr hw
    have hw2 : |w| < 1/2 := lt_of_le_of_lt hw' hz
    obtain ⟨hl, hu⟩ := abs_lt.mp hw2
    have hQ := Q_pos w
    have hQ' : 3/4 ≤ 1 + w + w ^ 2 := by nlinarith [sq_nonneg (w + 1/2)]
    rw [Real.norm_eq_abs, neg_mul, neg_div, abs_neg, abs_div, abs_mul, abs_of_pos hQ,
      abs_of_pos (by linarith : (0:ℝ) < 1 + w), abs_pow]
    rw [div_le_iff₀ hQ]
    have h9 : |w| ^ 9 ≤ |z| ^ 9 := pow_le_pow_left₀ (abs_nonneg _) hw' 9
    have hz9 : 0 ≤ |z| ^ 9 := by positivity
    have hw9 : 0 ≤ |w| ^ 9 := by positivity
    nlinarith
  have := (convex_Icc (-|z|) |z|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w _ => (hDd w).hasDerivWithinAt) hb
    (show (0:ℝ) ∈ Icc (-|z|) |z| by constructor <;> simp [abs_nonneg])
    (show z ∈ Icc (-|z|) |z| from ⟨neg_abs_le z, le_abs_self z⟩)
  rw [hD0, sub_zero, sub_zero] at this
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  calc |D z| ≤ 2 * |z| ^ 9 * |z| := this
    _ = 2 * |z| ^ 10 := by ring

lemma cd_facts (f : ℝ → ℝ) (z : ℝ) (h : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ f z ∧ HasDerivAt (deriv f) (deriv (deriv f) z) z ∧
      ContinuousAt (deriv f) z := by
  have h1 : ContDiffAt ℝ 1 (deriv f) z := h.derivWithin (m := 1) (by norm_num)
  exact ⟨h.differentiableAt (by norm_num), (h1.differentiableAt (by norm_num)).hasDerivAt,
    h1.continuousAt⟩

theorem solution :
    (∃ f : ℝ → ℝ, FirstD4Coefficient f) ∧
    (∀ f : ℝ → ℝ, FirstD4Coefficient f → ∀ z ∈ Icc (0 : ℝ) 1, f z = 0) ∧
    (∃ g : ℝ → ℝ, SecondD4Coefficient g ∧
      (∀ z ∈ Icc (0 : ℝ) 1, g z = d4G z ∧ deriv g z = d4GPrime z) ∧
      (∀ c : ℝ, (∀ z ∈ Ioo (0 : ℝ) 1,
        deriv g z = -(1 + c * z ^ 2) / (1 - z ^ 3)) ↔ c = -1)) ∧
    (∀ g : ℝ → ℝ, SecondD4Coefficient g → ∀ z ∈ Icc (0 : ℝ) 1, g z = d4G z) ∧
    Asymptotics.IsBigO (nhds (0 : ℝ))
      (fun z => d4G z - (-z + z ^ 3 / 3 - z ^ 4 / 4 + z ^ 6 / 6 - z ^ 7 / 7 + z ^ 9 / 9))
      (fun z => z ^ 10) := by
  refine ⟨⟨fun _ => 0, rfl, fun z _ => contDiffAt_const, fun z _ => by simp⟩, ?_, ?_, ?_, taylor⟩
  · rintro f ⟨hf0, hfc, hfe⟩
    have hp := vanish (deriv f) (deriv (deriv f))
      (fun z => 4 + 2 * z ^ 3 + z * (1 - z ^ 3) * (5 - 2 * z ^ 3) * deriv f z ^ 2)
      (fun z hz => (cd_facts f z (hfc z (Ioo_subset_Icc_self hz))).2.1)
      (cd_facts f 1 (hfc 1 ⟨by norm_num, le_rfl⟩)).2.2
      (fun z hz => by linear_combination (-1:ℝ) * hfe z hz)
      (fun z hz => by
        obtain ⟨h0, h1⟩ := hz
        have : z ^ 3 < 1 := by nlinarith [pow_lt_one₀ h0.le h1 (by norm_num : 3 ≠ 0)]
        have : 0 ≤ z * (1 - z ^ 3) * (5 - 2 * z ^ 3) * deriv f z ^ 2 := by
          apply mul_nonneg; apply mul_nonneg; apply mul_nonneg <;> linarith
          linarith; positivity
        linarith)
    intro z hz
    rw [const_Icc f (fun z hz => (cd_facts f z (hfc z hz)).1) hp z hz, hf0]
  · refine ⟨d4G, ⟨d4G_zero, fun z _ => contDiff_d4G.contDiffAt, fun z _ => ?_⟩,
      fun z _ => ⟨rfl, by rw [deriv_d4G]⟩, fun c => ?_⟩
    · rw [deriv_d4G, (hasDerivAt_d4GPrime z).deriv]
      linear_combination d4GPrime_ode z
    · rw [deriv_d4G]
      constructor
      · intro h
        have := h (1/2) ⟨by norm_num, by norm_num⟩
        unfold d4GPrime at this
        norm_num at this
        linarith
      · rintro rfl z hz
        have h3 : 1 - z ^ 3 ≠ 0 := by
          have : z ^ 3 < 1 := pow_lt_one₀ hz.1.le hz.2 (by norm_num)
          linarith
        have hQ := (Q_pos z).ne'
        unfold d4GPrime
        rw [div_eq_div_iff hQ h3]
        ring
  · rintro g ⟨hg0, hgc, hge⟩
    have hp := vanish (fun z => deriv g z - d4GPrime z)
      (fun z => deriv (deriv g) z - (2 * z + z ^ 2) / (1 + z + z ^ 2) ^ 2)
      (fun z => 4 + 2 * z ^ 3)
      (fun z hz => (cd_facts g z (hgc z (Ioo_subset_Icc_self hz))).2.1.sub
        (hasDerivAt_d4GPrime z))
      ((cd_facts g 1 (hgc 1 ⟨by norm_num, le_rfl⟩)).2.2.sub
        (contDiff_d4GPrime.continuous.continuousAt))
      (fun z hz => by linear_combination (-1:ℝ) * hge z hz + d4GPrime_ode z)
      (fun z hz => le_rfl)
    have hk := const_Icc (fun z => g z - d4G z)
      (fun z hz => (cd_facts g z (hgc z hz)).1.sub (hasDerivAt_d4G z).differentiableAt)
      (fun z hz => by
        rw [deriv_fun_sub (cd_facts g z (hgc z (Ioo_subset_Icc_self hz))).1
          (hasDerivAt_d4G z).differentiableAt, deriv_d4G]
        exact hp z hz)
    intro z hz
    have := hk z hz
    simp only [hg0, d4G_zero, sub_zero] at this
    linarith
