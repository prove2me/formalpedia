-- Prove2me | solution 1 for UncoupledDyn.Continuum.psi_conditions
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:34:07.808399+00:00
-- url     : https://prove2.me/submissions/baae4c7b-ffb9-4a09-8181-dd0c530b7456

import Mathlib
import Definitions.hex_d6.hex_71.Def_UncoupledDyn_Continuum_Setting

open UncoupledDyn.Continuum

namespace PsiAux

noncomputable def om : ℂ := Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)

lemma om_re : om.re = Real.sqrt 2 / 2 := by
  unfold om; rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_four]
lemma om_im : om.im = Real.sqrt 2 / 2 := by
  unfold om; rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_four]
lemma om_norm : ‖om‖ = 1 := by
  simpa [om] using Complex.norm_exp_ofReal_mul_I (Real.pi / 4)

lemma sqrt2_bounds : 1 / 2 ≤ Real.sqrt 2 / 2 ∧ Real.sqrt 2 / 2 ≤ 1 := by
  have h1 : (1:ℝ) ≤ Real.sqrt 2 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ≤ 2 := by
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2^2 by norm_num]; simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  constructor <;> linarith

noncomputable def cc (s : ℝ) : ℂ :=
  (((1 - max s (1/3)) / max s (1/3) : ℝ) : ℂ) + (((3 * max s (1/3) - 1) / (2 * max s (1/3)) : ℝ) : ℂ) * om

lemma phi_eq (z : ℂ) : phi z = cc ‖z‖ * z := by
  unfold phi cc
  split_ifs with h
  · rw [max_eq_right h]
    have : ((1 - 1 / 3) / (1 / 3) : ℝ) = 2 := by norm_num
    have h2 : ((3 * (1 / 3) - 1) / (2 * (1 / 3)) : ℝ) = 0 := by norm_num
    rw [this, h2]; simp
  · rw [max_eq_left (by linarith [not_le.mp h])]
    simp only [om]; push_cast; ring

lemma cc_props {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    0 ≤ (cc s).im ∧ (cc s).im ≤ (cc s).re ∧ 1 / 2 ≤ (cc s).re ∧ ‖cc s‖ ≤ 2 ∧ s * ‖cc s‖ ≤ 1 := by
  set m := max s (1/3) with hm
  have hm1 : 1/3 ≤ m := le_max_right _ _
  have hm2 : m ≤ 1 := max_le h1 (by norm_num)
  have hsm : s ≤ m := le_max_left _ _
  have hmpos : 0 < m := by linarith
  set α : ℝ := (1 - m) / m with hα
  set β : ℝ := (3 * m - 1) / (2 * m) with hβ
  have hα0 : 0 ≤ α := div_nonneg (by linarith) hmpos.le
  have hβ0 : 0 ≤ β := div_nonneg (by linarith) (by linarith)
  have hαβ : α + β = (1 + m) / (2 * m) := by
    rw [hα, hβ]; field_simp; ring
  have hαβ1 : 1 ≤ α + β := by
    rw [hαβ, le_div_iff₀ (by linarith)]; linarith
  have hαβ2 : α + β ≤ 2 := by
    rw [hαβ, div_le_iff₀ (by linarith)]; linarith
  obtain ⟨hc1, hc2⟩ := sqrt2_bounds
  have hre : (cc s).re = α + β * (Real.sqrt 2 / 2) := by
    simp only [cc, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, om_re, om_im]
    rw [hα, hβ, hm]; ring
  have him : (cc s).im = β * (Real.sqrt 2 / 2) := by
    simp only [cc, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, om_re, om_im]
    rw [hβ, hm]; ring
  have hnorm_le : ‖cc s‖ ≤ α + β := by
    calc ‖cc s‖ ≤ ‖((α:ℝ):ℂ)‖ + ‖((β:ℝ):ℂ) * om‖ := norm_add_le _ _
      _ = α + β := by simp [om_norm, abs_of_nonneg hα0, abs_of_nonneg hβ0]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [him]; positivity
  · rw [him, hre]; nlinarith
  · rw [hre]; nlinarith
  · linarith
  · calc s * ‖cc s‖ ≤ m * (α + β) := by
          apply mul_le_mul hsm hnorm_le (norm_nonneg _) hmpos.le
      _ = (1 + m) / 2 := by rw [hαβ]; field_simp
      _ ≤ 1 := by linarith

lemma rot_norm (θ : ℝ) (w : ℂ) : ‖rot θ w‖ = ‖w‖ := by
  simp [rot, Complex.norm_exp_ofReal_mul_I]

lemma phi_small {w : ℂ} (h : ‖w‖ ≤ 1 / 3) : phi w = 2 * w := by
  unfold phi; rw [if_pos h]

lemma phi_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖phi z‖ ≤ 1 := by
  rw [phi_eq, norm_mul]
  have := (cc_props (norm_nonneg z) hz).2.2.2.2
  linarith

lemma phi_ge {z : ℂ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 24) (h1 : 4 * ε ≤ ‖z‖) (h2 : ‖z‖ ≤ 1) :
    4 * ε ≤ ‖phi z‖ := by
  rw [phi_eq, norm_mul]
  by_cases h : ‖z‖ ≤ 1 / 3
  · have : cc ‖z‖ = 2 := by
      simp only [cc]; rw [max_eq_right h]
      have e1 : ((1 - 1 / 3) / (1 / 3) : ℝ) = 2 := by norm_num
      have e2 : ((3 * (1 / 3) - 1) / (2 * (1 / 3)) : ℝ) = 0 := by norm_num
      rw [e1, e2]; simp
    rw [this]; simp; linarith
  · have h3 := (cc_props (norm_nonneg z) h2).2.2.1
    have h4 : (cc ‖z‖).re ≤ ‖cc ‖z‖‖ := Complex.re_le_norm _
    have : 1 / 3 < ‖z‖ := not_le.mp h
    nlinarith [norm_nonneg (cc ‖z‖)]

lemma key_im {s1 s2 θ : ℝ} (h1 : 0 ≤ s1) (h1' : s1 ≤ 1) (h2 : 0 ≤ s2) (h2' : s2 ≤ 1)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    cc s1 * cc s2 * Complex.exp ((θ : ℂ) * Complex.I) ≠ 1 := by
  intro h
  obtain ⟨a1, a2, -, -, -⟩ := cc_props h1 h1'
  obtain ⟨b1, b2, -, -, -⟩ := cc_props h2 h2'
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.mul_re, Complex.mul_im] at hre him
  set A := cc s1
  set B := cc s2
  have hP1 : 0 ≤ A.re * B.im + A.im * B.re := by
    have := mul_nonneg (by linarith : 0 ≤ A.re) b1
    have := mul_nonneg a1 (by linarith : 0 ≤ B.re)
    linarith
  have hP2 : 0 ≤ A.re * B.re - A.im * B.im := by nlinarith
  have e1 : (A.re * B.im + A.im * B.re) * Real.cos θ = 0 := by nlinarith [mul_nonneg hP1 hc.le, mul_nonneg hP2 hs.le]
  have e2 : (A.re * B.re - A.im * B.im) * Real.sin θ = 0 := by nlinarith [mul_nonneg hP1 hc.le, mul_nonneg hP2 hs.le]
  have e3 : A.re * B.im + A.im * B.re = 0 := by
    rcases mul_eq_zero.mp e1 with h | h
    · exact h
    · exact absurd h hc.ne'
  have e4 : A.re * B.re - A.im * B.im = 0 := by
    rcases mul_eq_zero.mp e2 with h | h
    · exact h
    · exact absurd h hs.ne'
  nlinarith

lemma no_real {l μ θ : ℝ} {z : ℂ} (hl : 0 < l) (hθ : 0 < θ) (hθ' : θ < Real.pi) (hz : z ≠ 0) :
    (l : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * z) ≠ (μ : ℂ) * z := by
  intro h
  have : (l : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = μ := by
    apply mul_right_cancel₀ hz; rw [← h]; ring
  have := congrArg Complex.im this
  simp [Complex.exp_ofReal_mul_I_im] at this
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ hθ'
  rcases this with h | h
  · exact hl.ne' h
  · exact hs.ne' h

section psi
variable {ε : ℝ} {a z : ℂ}

lemma psi_1 (h : ‖z‖ ≤ 2 * ε) : psi ε a z = a := by
  unfold psi; rw [if_pos h]

lemma psi_2 (h1 : 2 * ε < ‖z‖) (h2 : ‖z‖ ≤ 3 * ε) :
    psi ε a z = (((3 * ε - ‖z‖) / ε : ℝ) : ℂ) * a := by
  unfold psi; rw [if_neg (not_le.mpr h1), if_pos h2]

lemma psi_4 (h : 4 * ε ≤ ‖z‖) (hε : 0 < ε) : psi ε a z = rot ε (phi z) := by
  unfold psi
  rw [if_neg (by linarith), if_neg (by linarith), if_neg (not_lt.mpr h)]

lemma psi_3 (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (h1 : 3 * ε < ‖z‖) (h2 : ‖z‖ < 4 * ε) :
    psi ε a z = (((‖z‖ - 3 * ε) / ε * 2 * (4 * ε / ‖z‖) : ℝ) : ℂ) *
      (Complex.exp ((ε : ℂ) * Complex.I) * z) := by
  have hr : 0 < ‖z‖ := by linarith
  unfold psi
  rw [if_neg (by linarith), if_neg (by linarith), if_pos h2]
  have hn : ‖(((4 * ε) / ‖z‖ : ℝ) : ℂ) * z‖ = 4 * ε := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 4 * ε / ‖z‖)]
    field_simp
  rw [phi_small (by rw [hn]; linarith)]
  simp only [rot]
  push_cast; ring

lemma norm_psi_3 (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (h1 : 3 * ε < ‖z‖) (h2 : ‖z‖ < 4 * ε) :
    ‖psi ε a z‖ = 8 * (‖z‖ - 3 * ε) := by
  have hr : 0 < ‖z‖ := by linarith
  rw [psi_3 hε hε1 h1 h2, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_eq_abs]
  have : 0 ≤ (‖z‖ - 3 * ε) / ε * 2 * (4 * ε / ‖z‖) := by
    have : 0 < ‖z‖ - 3 * ε := by linarith
    positivity
  rw [abs_of_nonneg this]
  field_simp
  ring

end psi

lemma cc_cont : Continuous cc := by
  unfold cc
  have hne : ∀ s : ℝ, max s (1 / 3) ≠ 0 := fun s => (lt_max_of_lt_right (by norm_num)).ne'
  have h1 : Continuous fun s : ℝ => (1 - max s (1 / 3)) / max s (1 / 3) :=
    Continuous.div (by fun_prop) (by fun_prop) hne
  have h2 : Continuous fun s : ℝ => (3 * max s (1 / 3) - 1) / (2 * max s (1 / 3)) :=
    Continuous.div (by fun_prop) (by fun_prop) (fun s => mul_ne_zero two_ne_zero (hne s))
  exact (Complex.continuous_ofReal.comp h1).add ((Complex.continuous_ofReal.comp h2).mul continuous_const)

lemma phi_cont : Continuous phi := by
  have : phi = fun z => cc ‖z‖ * z := funext phi_eq
  rw [this]
  exact (cc_cont.comp continuous_norm).mul continuous_id

lemma clamp1 {x : ℝ} (h : 1 ≤ x) : max 0 (min 1 x) = 1 := by
  rw [min_eq_left h]; exact max_eq_right (by norm_num)
lemma clamp0 {x : ℝ} (h : x ≤ 0) : max 0 (min 1 x) = 0 := by
  rw [min_eq_right (by linarith)]; exact max_eq_left h
lemma clampm {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : max 0 (min 1 x) = x := by
  rw [min_eq_right h1]; exact max_eq_right h0

noncomputable def psiAlt (ε : ℝ) (a z : ℂ) : ℂ :=
  ((max 0 (min 1 ((3 * ε - ‖z‖) / ε)) : ℝ) : ℂ) * a +
  ((max 0 (min 1 ((‖z‖ - 3 * ε) / ε)) : ℝ) : ℂ) *
    rot ε (phi (((max 1 (4 * ε / max ‖z‖ ε) : ℝ) : ℂ) * z))

lemma psiAlt_cont {ε : ℝ} (hε : 0 < ε) (a : ℂ) : Continuous (psiAlt ε a) := by
  unfold psiAlt rot
  have hne : ∀ z : ℂ, max ‖z‖ ε ≠ 0 := fun z => (lt_max_of_lt_right hε).ne'
  have h3 : Continuous fun z : ℂ => 4 * ε / max ‖z‖ ε := Continuous.div (by fun_prop) (by fun_prop) hne
  have h4 : Continuous fun z : ℂ => (max 1 (4 * ε / max ‖z‖ ε) : ℝ) := continuous_const.max h3
  have h5 := phi_cont.comp ((Complex.continuous_ofReal.comp h4).mul continuous_id)
  have h6 : Continuous fun z : ℂ => (max 0 (min 1 ((3 * ε - ‖z‖) / ε)) : ℝ) := by fun_prop
  have h7 : Continuous fun z : ℂ => (max 0 (min 1 ((‖z‖ - 3 * ε) / ε)) : ℝ) := by fun_prop
  exact ((Complex.continuous_ofReal.comp h6).mul continuous_const).add
    ((Complex.continuous_ofReal.comp h7).mul (continuous_const.mul h5))

lemma psi_eq_alt {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (a z : ℂ) : psi ε a z = psiAlt ε a z := by
  unfold psiAlt
  by_cases h1 : ‖z‖ ≤ 2 * ε
  · rw [psi_1 h1, clamp1 (x := (3 * ε - ‖z‖) / ε) (by rw [le_div_iff₀ hε]; linarith), clamp0 (x := (‖z‖ - 3 * ε) / ε) (by
      apply div_nonpos_of_nonpos_of_nonneg _ hε.le; linarith)]
    simp
  by_cases h2 : ‖z‖ ≤ 3 * ε
  · rw [psi_2 (not_le.mp h1) h2, clamp0 (x := (‖z‖ - 3 * ε) / ε) (by apply div_nonpos_of_nonpos_of_nonneg _ hε.le; linarith),
      clampm (x := (3 * ε - ‖z‖) / ε) (by apply div_nonneg _ hε.le; linarith) (by rw [div_le_iff₀ hε]; linarith)]
    simp
  by_cases h3 : ‖z‖ < 4 * ε
  · have hr : 0 < ‖z‖ := by linarith [not_le.mp h2]
    rw [psi_3 hε hε1 (not_le.mp h2) h3, clamp0 (x := (3 * ε - ‖z‖) / ε) (by apply div_nonpos_of_nonpos_of_nonneg _ hε.le; linarith),
      clampm (x := (‖z‖ - 3 * ε) / ε) (by apply div_nonneg _ hε.le; linarith) (by rw [div_le_iff₀ hε]; linarith),
      max_eq_left (by linarith [not_le.mp h2] : ε ≤ ‖z‖),
      max_eq_right (by rw [le_div_iff₀ hr]; linarith)]
    simp only [rot]
    have hn : ‖(((4 * ε) / ‖z‖ : ℝ) : ℂ) * z‖ = 4 * ε := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 4 * ε / ‖z‖)]
      field_simp
    rw [phi_small (by rw [hn]; linarith)]
    push_cast; ring
  · have h4 : 4 * ε ≤ ‖z‖ := not_lt.mp h3
    have hr : 0 < ‖z‖ := by linarith
    rw [psi_4 h4 hε, clamp0 (x := (3 * ε - ‖z‖) / ε) (by apply div_nonpos_of_nonpos_of_nonneg _ hε.le; linarith),
      clamp1 (x := (‖z‖ - 3 * ε) / ε) (by rw [le_div_iff₀ hε]; linarith),
      max_eq_left (by linarith : ε ≤ ‖z‖),
      max_eq_left (by rw [div_le_iff₀ hr]; linarith)]
    simp

lemma psi_cont {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (a : ℂ) : Continuous (psi ε a) := by
  have : psi ε a = psiAlt ε a := funext (psi_eq_alt hε hε1 a)
  rw [this]; exact psiAlt_cont hε a

lemma rot_sub (θ : ℝ) (w : ℂ) : ‖rot θ w - w‖ ≤ |θ| * ‖w‖ := by
  have : rot θ w - w = (Complex.exp (Complex.I * θ) - 1) * w := by
    simp only [rot]; ring_nf
  rw [this, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
  simpa using this

section main
variable {ε : ℝ} {a z : ℂ}

lemma psi_mem (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (ha : ‖a‖ < ε) (hz : ‖z‖ ≤ 1) :
    ‖psi ε a z‖ ≤ 1 := by
  by_cases h1 : ‖z‖ ≤ 2 * ε
  · rw [psi_1 h1]; linarith
  by_cases h2 : ‖z‖ ≤ 3 * ε
  · rw [psi_2 (not_le.mp h1) h2, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h3 : |(3 * ε - ‖z‖) / ε| ≤ 1 := by
      rw [abs_le]; constructor
      · have : 0 ≤ (3 * ε - ‖z‖) / ε := div_nonneg (by linarith) hε.le
        linarith
      · rw [div_le_iff₀ hε]; linarith [not_le.mp h1]
    calc _ ≤ 1 * ‖a‖ := mul_le_mul h3 le_rfl (norm_nonneg _) (by norm_num)
      _ ≤ 1 := by linarith
  by_cases h3 : ‖z‖ < 4 * ε
  · rw [norm_psi_3 hε hε1 (not_le.mp h2) h3]; linarith
  · rw [psi_4 (not_lt.mp h3) hε, rot_norm]; exact phi_norm_le hz

lemma psi_2_norm (hε : 0 < ε) (ha : ‖a‖ < ε) (h1 : 2 * ε < ‖z‖) (h2 : ‖z‖ ≤ 3 * ε) :
    ‖psi ε a z‖ ≤ ‖a‖ := by
  rw [psi_2 h1 h2, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h3 : |(3 * ε - ‖z‖) / ε| ≤ 1 := by
    rw [abs_le]; constructor
    · have : 0 ≤ (3 * ε - ‖z‖) / ε := div_nonneg (by linarith) hε.le
      linarith
    · rw [div_le_iff₀ hε]; linarith
  calc _ ≤ 1 * ‖a‖ := mul_le_mul h3 le_rfl (norm_nonneg _) (by norm_num)
    _ = ‖a‖ := one_mul _

lemma psi_bound (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (ha : ‖a‖ < ε) (hz : ‖z‖ ≤ 1) :
    ‖psi ε a z - phi z‖ ≤ 16 * ε := by
  by_cases h1 : ‖z‖ ≤ 2 * ε
  · rw [psi_1 h1, phi_small (by linarith)]
    calc ‖a - 2 * z‖ ≤ ‖a‖ + ‖2 * z‖ := norm_sub_le _ _
      _ ≤ _ := by rw [norm_mul]; simp; linarith
  by_cases h2 : ‖z‖ ≤ 3 * ε
  · rw [phi_small (by linarith)]
    calc ‖psi ε a z - 2 * z‖ ≤ ‖psi ε a z‖ + ‖2 * z‖ := norm_sub_le _ _
      _ ≤ _ := by
        have := psi_2_norm hε ha (not_le.mp h1) h2
        rw [norm_mul]; simp; linarith
  by_cases h3 : ‖z‖ < 4 * ε
  · rw [phi_small (by linarith)]
    calc ‖psi ε a z - 2 * z‖ ≤ ‖psi ε a z‖ + ‖2 * z‖ := norm_sub_le _ _
      _ ≤ _ := by
        have := norm_psi_3 (a := a) hε hε1 (not_le.mp h2) h3
        rw [norm_mul, this]; simp; linarith
  · rw [psi_4 (not_lt.mp h3) hε]
    calc ‖rot ε (phi z) - phi z‖ ≤ |ε| * ‖phi z‖ := rot_sub _ _
      _ ≤ ε * 1 := by
        rw [abs_of_pos hε]
        exact mul_le_mul_of_nonneg_left (phi_norm_le hz) hε.le
      _ ≤ 16 * ε := by linarith

lemma psi_pos (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (h1 : 3 * ε < ‖z‖) (h2 : ‖z‖ ≤ 8 * ε) :
    ∃ l : ℝ, 0 < l ∧ psi ε a z = (l : ℂ) * (Complex.exp ((ε : ℂ) * Complex.I) * z) := by
  by_cases h3 : ‖z‖ < 4 * ε
  · refine ⟨_, ?_, psi_3 hε hε1 h1 h3⟩
    have hr : 0 < ‖z‖ := by linarith
    have : 0 < ‖z‖ - 3 * ε := by linarith
    positivity
  · refine ⟨2, by norm_num, ?_⟩
    rw [psi_4 (not_lt.mp h3) hε, phi_small (by linarith)]
    simp only [rot]; push_cast; ring

lemma psi_small_norm (hε : 0 < ε) (hb : ‖a‖ < ε) (h : ‖z‖ ≤ 3 * ε) : ‖psi ε a z‖ < ε := by
  by_cases h1 : ‖z‖ ≤ 2 * ε
  · rw [psi_1 h1]; exact hb
  · exact lt_of_le_of_lt (psi_2_norm hε hb (not_le.mp h1) h) hb

lemma exp_two (ε : ℝ) : Complex.exp ((ε : ℂ) * Complex.I) * Complex.exp ((ε : ℂ) * Complex.I)
    = Complex.exp (((2 * ε : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma part3 (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (ha : ‖a‖ < ε) (hz : ‖z‖ ≤ 1) :
    phi (psi ε a z) = z ↔ z = 2 * a := by
  have hpi := Real.pi_gt_three
  constructor
  · intro h
    by_cases h1 : ‖z‖ ≤ 2 * ε
    · rw [psi_1 h1, phi_small (by linarith)] at h; exact h.symm
    by_cases h2 : ‖z‖ ≤ 3 * ε
    · exfalso
      have hn := psi_2_norm hε ha (not_le.mp h1) h2
      rw [phi_small (by linarith)] at h
      have : ‖z‖ = 2 * ‖psi ε a z‖ := by
        have h' := congrArg (fun x => ‖x‖) h
        simp only [norm_mul] at h'
        simpa using h'.symm
      linarith [not_le.mp h1]
    by_cases h3 : ‖z‖ < 4 * ε
    · exfalso
      have hz0 : z ≠ 0 := by intro h0; rw [h0] at h2; simp at h2; linarith
      have hn := norm_psi_3 (a := a) hε hε1 (not_le.mp h2) h3
      rw [phi_small (by rw [hn]; linarith), psi_3 hε hε1 (not_le.mp h2) h3] at h
      apply no_real (l := 2 * ((‖z‖ - 3 * ε) / ε * 2 * (4 * ε / ‖z‖))) (μ := 1) (θ := ε) _ hε
        (by linarith) hz0
      · calc ((2 * ((‖z‖ - 3 * ε) / ε * 2 * (4 * ε / ‖z‖)) : ℝ) : ℂ) * (Complex.exp ((ε:ℂ) * Complex.I) * z)
            = 2 * ((((‖z‖ - 3 * ε) / ε * 2 * (4 * ε / ‖z‖) : ℝ) : ℂ) * (Complex.exp ((ε:ℂ) * Complex.I) * z)) := by
              push_cast; ring
          _ = z := h
          _ = ((1:ℝ):ℂ) * z := by simp
      · have hr : 0 < ‖z‖ := by linarith
        have : 0 < ‖z‖ - 3 * ε := by linarith
        positivity
    · exfalso
      have h4 := not_lt.mp h3
      have hz0 : z ≠ 0 := by intro h0; rw [h0] at h4; simp at h4; linarith
      rw [psi_4 h4 hε] at h
      have hρ := rot_norm ε (phi z)
      rw [phi_eq, phi_eq] at h
      have hρ1 : ‖rot ε (cc ‖z‖ * z)‖ ≤ 1 := by
        rw [← phi_eq]; rw [rot_norm]; exact phi_norm_le hz
      generalize hρdef : ‖rot ε (cc ‖z‖ * z)‖ = ρ at h hρ1
      have hρ0 : 0 ≤ ρ := by rw [← hρdef]; exact norm_nonneg _
      have hmul : cc ρ * cc ‖z‖ * Complex.exp ((ε : ℂ) * Complex.I) = 1 := by
        apply mul_right_cancel₀ hz0
        calc _ = cc ρ * rot ε (cc ‖z‖ * z) := by simp only [rot]; ring
          _ = z := h
          _ = 1 * z := (one_mul _).symm
      exact key_im hρ0 hρ1 (norm_nonneg _) hz (θ := ε) hε (by linarith) hmul
  · intro h
    have : ‖z‖ ≤ 2 * ε := by rw [h, norm_mul]; simp; linarith
    rw [psi_1 this, phi_small (by linarith), h]

lemma part4 (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (ha : ‖a‖ < ε) {b : ℂ} (hb : ‖b‖ < ε)
    (hz : ‖z‖ ≤ 1) : psi ε b (psi ε a z) = z ↔ z = b := by
  have hpi := Real.pi_gt_three
  constructor
  · intro h
    by_cases h1 : ‖z‖ ≤ 2 * ε
    · rw [psi_1 h1, psi_1 (by linarith)] at h; exact h.symm
    by_cases h2 : ‖z‖ ≤ 3 * ε
    · exfalso
      have hn := psi_2_norm hε ha (not_le.mp h1) h2
      have := psi_small_norm hε hb (show ‖psi ε a z‖ ≤ 3 * ε by linarith)
      rw [h] at this; linarith [not_le.mp h1]
    by_cases h3 : ‖z‖ < 4 * ε
    · exfalso
      have hz0 : z ≠ 0 := by intro h0; rw [h0] at h2; simp at h2; linarith
      have hn := norm_psi_3 (a := a) hε hε1 (not_le.mp h2) h3
      by_cases h4 : ‖psi ε a z‖ ≤ 3 * ε
      · have := psi_small_norm hε hb h4
        rw [h] at this; linarith [not_le.mp h2]
      · obtain ⟨l1, hl1, e1⟩ := psi_pos (a := a) hε hε1 (not_le.mp h2) (by linarith)
        obtain ⟨l2, hl2, e2⟩ := psi_pos (a := b) hε hε1 (not_le.mp h4) (by rw [hn]; linarith)
        rw [e2, e1] at h
        apply no_real (l := l2 * l1) (μ := 1) (θ := 2 * ε) (z := z) (by positivity) (by linarith)
          (by linarith) hz0
        rw [← exp_two]
        push_cast at h ⊢
        calc _ = ((l2:ℂ) * (Complex.exp (↑ε * Complex.I) * ((l1:ℂ) * (Complex.exp (↑ε * Complex.I) * z)))) := by ring
          _ = _ := by rw [h]; simp
    · exfalso
      have h4 := not_lt.mp h3
      have hz0 : z ≠ 0 := by intro h0; rw [h0] at h4; simp at h4; linarith
      rw [psi_4 h4 hε] at h
      have hρ := rot_norm ε (phi z)
      have hρ1 : 4 * ε ≤ ‖rot ε (phi z)‖ := by rw [rot_norm]; exact phi_ge hε.le (by linarith) h4 hz
      have hρ2 : ‖rot ε (phi z)‖ ≤ 1 := by rw [rot_norm]; exact phi_norm_le hz
      rw [psi_4 hρ1 hε, phi_eq (rot ε (phi z)), phi_eq z] at h
      rw [phi_eq z] at hρ2
      generalize hρdef : ‖rot ε (cc ‖z‖ * z)‖ = ρ at h hρ2
      have hρ0 : 0 ≤ ρ := by rw [← hρdef]; exact norm_nonneg _
      have hmul : cc ρ * cc ‖z‖ * Complex.exp (((2 * ε : ℝ) : ℂ) * Complex.I) = 1 := by
        apply mul_right_cancel₀ hz0
        calc _ = rot ε (cc ρ * rot ε (cc ‖z‖ * z)) := by rw [← exp_two]; simp only [rot]; ring
          _ = z := h
          _ = 1 * z := (one_mul _).symm
      exact key_im hρ0 hρ2 (norm_nonneg _) hz (θ := 2 * ε) (by linarith) (by linarith) hmul
  · intro h
    rw [h, psi_1 (a := a) (z := b) (by linarith), psi_1 (a := b) (z := a) (by linarith)]

end main

lemma memD {z : ℂ} : z ∈ D ↔ ‖z‖ ≤ 1 := by simp [D]

end PsiAux

open PsiAux in
theorem solution :
    ∃ C > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ a b : ℂ, ‖a‖ < ε → ‖b‖ < ε →
      (ContinuousOn (psi ε a) D ∧ Set.MapsTo (psi ε a) D D) ∧
      (∀ z ∈ D, ‖psi ε a z - phi z‖ ≤ C * ε) ∧
      (∀ z : ℂ, ‖z‖ ≤ 2 * ε → psi ε a z = a) ∧
      (∀ z ∈ D, phi (psi ε a z) = z ↔ z = 2 * a) ∧
      (∀ z ∈ D, psi ε b (psi ε a z) = z ↔ z = b) := by
  refine ⟨16, by norm_num, 1 / 100, by norm_num, fun ε hε hε1 a b ha hb => ?_⟩
  have hε1' : ε ≤ 1 / 100 := hε1.le
  refine ⟨⟨(psi_cont hε hε1' a).continuousOn, fun z hz => memD.mpr (psi_mem hε hε1' ha (memD.mp hz))⟩,
    fun z hz => psi_bound hε hε1' ha (memD.mp hz), fun z hz => psi_1 hz,
    fun z hz => part3 hε hε1' ha (memD.mp hz), fun z hz => part4 hε hε1' ha hb (memD.mp hz)⟩
