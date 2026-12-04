-- Prove2me | solution 1 for FairFacilityLoc.lemma_3_21
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:35:08.957019+00:00
-- url     : https://prove2.me/submissions/9327b84b-d004-48d8-ac84-7b9b164bfc1c

import Mathlib
import Definitions.hex_57.hex_71.Def_FairFacilityLoc_hbar

open FairFacilityLoc

/-- The root `h̄` satisfies its quadratic, and `2(1+η)h̄ - η = √D`. -/
lemma ffl321_spec (d b t : ℝ) (hd : 1 ≤ d) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    0 ≤ etaFun b t ∧
    2 * (1 + etaFun b t) * hbar d b t - etaFun b t =
      √(etaFun b t ^ 2 + 4 * (1 + etaFun b t) * d * t ^ 2) ∧
    (1 + etaFun b t) * hbar d b t ^ 2 - etaFun b t * hbar d b t = d * t ^ 2 ∧
    0 ≤ hbar d b t := by
  have he : 0 ≤ etaFun b t := by unfold etaFun; positivity
  set e := etaFun b t
  have hD : 0 ≤ e ^ 2 + 4 * (1 + e) * d * t ^ 2 := by positivity
  set S := √(e ^ 2 + 4 * (1 + e) * d * t ^ 2) with hSdef
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hS2 : S ^ 2 = e ^ 2 + 4 * (1 + e) * d * t ^ 2 := Real.sq_sqrt hD
  have hh : hbar d b t = (e + S) / (2 * (1 + e)) := rfl
  have h1 : 2 * (1 + e) * hbar d b t = e + S := by rw [hh]; field_simp
  refine ⟨he, by linarith, ?_, ?_⟩
  · have h4 : 4 * (1 + e) * ((1 + e) * hbar d b t ^ 2 - e * hbar d b t - d * t ^ 2) = 0 := by
      have : (2 * (1 + e) * hbar d b t) ^ 2 - 2 * e * (2 * (1 + e) * hbar d b t)
          - 4 * (1 + e) * d * t ^ 2 = 0 := by rw [h1]; nlinarith
      linear_combination this
    have : (1 + e) * hbar d b t ^ 2 - e * hbar d b t - d * t ^ 2 = 0 := by
      rcases mul_eq_zero.1 h4 with h | h
      · nlinarith
      · exact h
    linarith
  · rw [hh]; positivity

lemma ffl321_le_of_nonpos {e h x C : ℝ} (he : 0 ≤ e) (hF : 0 ≤ 2 * (1 + e) * h - e)
    (hq : (1 + e) * h ^ 2 - e * h = C) (hx : (1 + e) * x ^ 2 - e * x - C ≤ 0) : x ≤ h := by
  by_contra hlt
  rw [not_le] at hlt
  nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 hlt)]

lemma ffl321_lt_of_neg {e h x C : ℝ} (he : 0 ≤ e) (hF : 0 ≤ 2 * (1 + e) * h - e)
    (hq : (1 + e) * h ^ 2 - e * h = C) (hx : (1 + e) * x ^ 2 - e * x - C < 0) : x < h := by
  by_contra hlt
  rw [not_lt] at hlt
  nlinarith [mul_nonneg (sub_nonneg.2 hlt) (sub_nonneg.2 hlt)]

lemma ffl321_poly (p q c : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) (hc0 : 0 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ 12*c^2*p^4*q^3 - 24*c^2*p^4*q^2 + 15*c^2*p^4*q - 3*c^2*p^4 + 16*c^2*p^3*q^3
      - 31*c^2*p^3*q^2 + 18*c^2*p^3*q - 3*c^2*p^3 + 4*c^2*p^2*q^3 - 7*c^2*p^2*q^2
      + 3*c^2*p^2*q + 32*c*p^3*q^3 - 32*c*p^3*q^2 + 8*c*p^3*q + 56*c*p^2*q^3 - 56*c*p^2*q^2
      + 12*c*p^2*q + 16*c*p*q^3 - 12*c*p*q^2 + 32*p*q^3 - 12*p*q^2 + 12*q^3 := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 ≤ s ∧ q = p + s := ⟨q - p, by linarith, by ring⟩
  have h2c : 0 ≤ 2 - c := by linarith
  have T0 : 0 ≤ p^4 * (8*(c-2)^2 + 12*c*p*(2-c) + 4*c*p^2*(8-2*c) + 12*c^2*p^3) := by
    have : 0 ≤ 8 - 2 * c := by linarith
    positivity
  have T1 : 0 ≤ p^3 * (36*c^2*p^3 + 96*c*p^2 + c*p*(104-35*c) + 4*(2-c)*(12-c)) := by
    have : 0 ≤ 104 - 35 * c := by linarith
    have : 0 ≤ 12 - c := by linarith
    positivity
  have T2 : 0 ≤ p^2 * (36*c^2*p^3 + 24*c^2*p^2 + 96*c*p^2 + c*p*(136-19*c)
      + (7*(2-c)*(2+c) + 4*(17-2*c))) := by
    have : 0 ≤ 136 - 19 * c := by linarith
    have : 0 ≤ 17 - 2 * c := by linarith
    positivity
  have T3 : 0 ≤ 12*c^2*p^4 + 16*c^2*p^3 + 4*c^2*p^2 + 32*c*p^3 + 56*c*p^2 + 16*c*p + 32*p := by
    positivity
  have key : 12*c^2*p^4*(p+s)^3 - 24*c^2*p^4*(p+s)^2 + 15*c^2*p^4*(p+s) - 3*c^2*p^4
      + 16*c^2*p^3*(p+s)^3 - 31*c^2*p^3*(p+s)^2 + 18*c^2*p^3*(p+s) - 3*c^2*p^3
      + 4*c^2*p^2*(p+s)^3 - 7*c^2*p^2*(p+s)^2 + 3*c^2*p^2*(p+s) + 32*c*p^3*(p+s)^3
      - 32*c*p^3*(p+s)^2 + 8*c*p^3*(p+s) + 56*c*p^2*(p+s)^3 - 56*c*p^2*(p+s)^2
      + 12*c*p^2*(p+s) + 16*c*p*(p+s)^3 - 12*c*p*(p+s)^2 + 32*p*(p+s)^3 - 12*p*(p+s)^2
      + 12*(p+s)^3
      = 3 * s * (2*(p+s) - c*p)^2
        + p^4 * (8*(c-2)^2 + 12*c*p*(2-c) + 4*c*p^2*(8-2*c) + 12*c^2*p^3)
        + s * (p^3 * (36*c^2*p^3 + 96*c*p^2 + c*p*(104-35*c) + 4*(2-c)*(12-c)))
        + s^2 * (p^2 * (36*c^2*p^3 + 24*c^2*p^2 + 96*c*p^2 + c*p*(136-19*c)
            + (7*(2-c)*(2+c) + 4*(17-2*c))))
        + s^3 * (12*c^2*p^4 + 16*c^2*p^3 + 4*c^2*p^2 + 32*c*p^3 + 56*c*p^2 + 16*c*p + 32*p) := by
    ring
  rw [key]
  have := sq_nonneg (2*(p+s) - c*p)
  positivity

lemma ffl321_eta_lt (b s t : ℝ) (hb : 0 ≤ b) (hs : 0 ≤ s) (hst : s < t) :
    etaFun b s < etaFun b t := by
  unfold etaFun; nlinarith [mul_pos (by linarith : (0:ℝ) < 1 + b) (sub_pos.2 hst)]

lemma ffl321_hbar_pos (d b t : ℝ) (hd : 1 ≤ d) (hb : 0 ≤ b) (ht : 0 < t) : 0 < hbar d b t := by
  obtain ⟨he, h1, h2, h3⟩ := ffl321_spec d b t hd hb ht.le
  rcases h3.lt_or_eq with h | h
  · exact h
  · rw [← h] at h2; nlinarith [pow_pos ht 2]

lemma ffl321_part1 (d b : ℝ) (hd : 1 ≤ d) (hb : 0 ≤ b) :
    StrictMonoOn (hbar d b) (Set.Ioc 0 1) := by
  intro s hs t ht hst
  obtain ⟨hes, -, hqs, -⟩ := ffl321_spec d b s hd hb hs.1.le
  obtain ⟨het, hFt, hqt, -⟩ := ffl321_spec d b t hd hb ht.1.le
  have hs0 := hs.1
  have hets : etaFun b s < etaFun b t := ffl321_eta_lt b s t hb hs0.le hst
  have hes0 : 0 < etaFun b s := by unfold etaFun; have := hs.1; positivity
  have hratio : etaFun b t * s ^ 2 ≤ etaFun b s * t ^ 2 := by
    unfold etaFun
    have : t * (1 + t) * s ^ 2 ≤ s * (1 + s) * t ^ 2 := by
      nlinarith [mul_pos hs0 (lt_trans hs0 hst), sub_pos.2 hst]
    nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0:ℝ) ≤ 1 + b)]
  set hs' := hbar d b s
  set es := etaFun b s
  set et := etaFun b t
  have hd2 : 0 < d * (t ^ 2 - s ^ 2) := by
    apply mul_pos (by linarith); nlinarith
  have hneg : (1 + et) * hs' ^ 2 - et * hs' - d * t ^ 2 < 0 := by
    have hX : es * (hs' ^ 2 - hs') = d * s ^ 2 - hs' ^ 2 := by linarith
    have : (1 + et) * hs' ^ 2 - et * hs' - d * t ^ 2
        = (et - es) * (hs' ^ 2 - hs') - d * (t ^ 2 - s ^ 2) := by linarith
    rw [this]
    rcases le_or_gt (hs' ^ 2 - hs') 0 with hX0 | hX0
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hets.le) hX0]
    · have hpos : 0 < hs' := ffl321_hbar_pos d b s hd hb hs0
      have h1 : es * ((et - es) * (hs' ^ 2 - hs')) < (et - es) * (d * s ^ 2) := by
        have : es * ((et - es) * (hs' ^ 2 - hs')) = (et - es) * (d * s ^ 2 - hs' ^ 2) := by
          rw [← hX]; ring
        rw [this]
        exact mul_lt_mul_of_pos_left (by nlinarith) (sub_pos.2 hets)
      have h2 : (et - es) * (d * s ^ 2) ≤ es * (d * (t ^ 2 - s ^ 2)) := by
        nlinarith [mul_le_mul_of_nonneg_left hratio (by linarith : (0:ℝ) ≤ d)]
      by_contra hc
      rw [not_lt] at hc
      nlinarith [mul_le_mul_of_nonneg_left hc hes0.le]
  exact ffl321_lt_of_neg het (by rw [hFt]; exact Real.sqrt_nonneg _) hqt hneg

lemma ffl321_part2 (d b : ℝ) (hd : 1 ≤ d) (hb : 0 ≤ b) :
    StrictMonoOn (omegaFun d b) (Set.Ioc 0 1) := by
  intro s hs t ht hst
  have hh := ffl321_part1 d b hd hb hs ht hst
  have hes : 0 < etaFun b s := by unfold etaFun; have := hs.1; positivity
  have hets := ffl321_eta_lt b s t hb hs.1.le hst
  have hqs := ffl321_hbar_pos d b s hd hb hs.1
  unfold omegaFun
  rw [div_lt_div_iff₀ (by positivity) (by nlinarith)]
  have h1 : etaFun b s * hbar d b s < etaFun b t * hbar d b t :=
    mul_lt_mul'' hets hh hes.le hqs.le
  nlinarith [mul_lt_mul_of_pos_right hets (mul_pos hqs (lt_trans hqs hh))]

lemma ffl321_eta_hasDerivAt (b p : ℝ) :
    HasDerivAt (fun t => etaFun b t) ((1 + b) * (1 + 2 * p)) p := by
  unfold etaFun
  have := ((hasDerivAt_id' p).const_mul (1 + b)).mul ((hasDerivAt_id' p).const_add 1)
  exact this.congr_deriv (by ring)

lemma ffl321_hbar_hasDerivAt (d b p : ℝ) (hd : 1 ≤ d) (hb : 0 ≤ b) (hp : 0 < p) :
    HasDerivAt (hbar d b)
      (hbar d b p * (2 * hbar d b p - (1 + b) * p * (1 - hbar d b p)) /
        (p * (2 * (1 + etaFun b p) * hbar d b p - etaFun b p))) p := by
  obtain ⟨he, hF, hq, -⟩ := ffl321_spec d b p hd hb hp.le
  have hqpos := ffl321_hbar_pos d b p hd hb hp
  have hDpos : 0 < etaFun b p ^ 2 + 4 * (1 + etaFun b p) * d * p ^ 2 := by
    have : 0 < 4 * (1 + etaFun b p) * d * p ^ 2 := by
      have : 0 < d := by linarith
      positivity
    nlinarith [sq_nonneg (etaFun b p)]
  have hFpos : 0 < 2 * (1 + etaFun b p) * hbar d b p - etaFun b p := by
    rw [hF]; exact Real.sqrt_pos.2 hDpos
  have hdiff : DifferentiableAt ℝ (hbar d b) p := by
    have hed : ∀ x, DifferentiableAt ℝ (fun t => etaFun b t) x :=
      fun x => (ffl321_eta_hasDerivAt b x).differentiableAt
    unfold hbar
    apply DifferentiableAt.div
    · apply (hed p).add
      apply DifferentiableAt.sqrt
      · exact (((hed p).pow 2).add ((((hed p).const_add 1).const_mul 4).mul_const d |>.mul
          (differentiableAt_id.pow 2)))
      · exact hDpos.ne'
    · exact ((hed p).const_add 1).const_mul 2
    · positivity
  have hD := hdiff.hasDerivAt
  set h' := deriv (hbar d b) p
  have he' := ffl321_eta_hasDerivAt b p
  have hk := (((he'.const_add 1).mul (hD.pow 2)).sub (he'.mul hD)).sub
    ((hasDerivAt_pow 2 p).const_mul d)
  have hk0 : HasDerivAt (fun t => (1 + etaFun b t) * hbar d b t ^ 2 - etaFun b t * hbar d b t
      - d * t ^ 2) 0 p := by
    apply (hasDerivAt_const p (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hp] with t ht
    have := (ffl321_spec d b t hd hb ht.le).2.2.1
    linarith
  have huniq := hk.unique hk0
  simp only [Pi.pow_apply, Nat.cast_ofNat, show (2:ℕ) - 1 = 1 from rfl, pow_one] at huniq
  suffices hval : hbar d b p * (2 * hbar d b p - (1 + b) * p * (1 - hbar d b p)) /
      (p * (2 * (1 + etaFun b p) * hbar d b p - etaFun b p)) = h' by rw [hval]; exact hD
  rw [div_eq_iff (by positivity)]
  set q := hbar d b p
  set e := etaFun b p
  have he_def : e = (1 + b) * p * (1 + p) := rfl
  -- h' * Fq = 2 d p - e' (q^2 - q); multiply by p and eliminate d p^2
  have : h' * (2 * (1 + e) * q - e) = 2 * d * p - (1 + b) * (1 + 2 * p) * (q ^ 2 - q) := by
    linear_combination huniq
  linear_combination (-p) * this + 2 * hq + (2*q - 2*q^2) * he_def

noncomputable def ffl321R (b p q : ℝ) : ℝ :=
  q ^ 2 * (2 * q - (1 + b) * p * (1 - q)) / (p ^ 2 * (2 * (1 + etaFun b p) * q - etaFun b p))

lemma ffl321_Fq_pos (d b p : ℝ) (hd : 1 ≤ d) (hb : 0 ≤ b) (hp : 0 < p) :
    0 < 2 * (1 + etaFun b p) * hbar d b p - etaFun b p := by
  obtain ⟨he, hF, -, -⟩ := ffl321_spec d b p hd hb hp.le
  rw [hF]; apply Real.sqrt_pos.2
  have : 0 < 4 * (1 + etaFun b p) * d * p ^ 2 := by
    have : 0 < d := by linarith
    positivity
  nlinarith [sq_nonneg (etaFun b p)]

lemma ffl321_g_hasDerivAt (d b ξ : ℝ) (hd : 1 ≤ d) (hb : 0 ≤ b) (hξ : 0 < ξ) :
    HasDerivAt (gEnvelope d b) (ffl321R b (√ξ) (hbar d b (√ξ))) ξ := by
  have hs : 0 < √ξ := Real.sqrt_pos.2 hξ
  have h1 := (ffl321_hbar_hasDerivAt d b (√ξ) hd hb hs).comp ξ (Real.hasDerivAt_sqrt hξ.ne')
  have h2 := h1.pow 2
  have hF := ffl321_Fq_pos d b (√ξ) hd hb hs
  unfold gEnvelope
  refine h2.congr_deriv ?_
  unfold ffl321R
  simp only [Function.comp, Nat.cast_ofNat]
  field_simp
  ring

lemma ffl321_G_deriv (d b p : ℝ) (hd : 1 ≤ d) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hp : 0 < p)
    (hp1 : p < 1) :
    ∃ V ≤ 0, HasDerivAt (fun t => ffl321R b t (hbar d b t)) V p := by
  have hq' := ffl321_hbar_hasDerivAt d b p hd hb0 hp
  have he' := ffl321_eta_hasDerivAt b p
  have hN := (hq'.pow 2).mul ((hq'.const_mul 2).sub
    (((hasDerivAt_id' p).const_mul (1 + b)).mul (hq'.const_sub 1)))
  have hM := (hasDerivAt_pow 2 p).mul ((((he'.const_add 1).const_mul 2).mul hq').sub he')
  have hF := ffl321_Fq_pos d b p hd hb0 hp
  have hG := hN.div hM (show p ^ 2 * (2 * (1 + etaFun b p) * hbar d b p - etaFun b p) ≠ 0 by positivity)
  refine ⟨_, ?_, hG⟩
  obtain ⟨he, -, hqe, -⟩ := ffl321_spec d b p hd hb0 hp.le
  have hqp : p ≤ hbar d b p := by
    refine ffl321_le_of_nonpos he (le_of_lt (by linarith)) hqe ?_
    have : 0 ≤ etaFun b p * p * (1 - p) := by
      have := sub_pos.2 hp1; positivity
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ d - 1) (sq_nonneg p)]
  have hq0 := ffl321_hbar_pos d b p hd hb0 hp
  have hPnn := ffl321_poly p (hbar d b p) (1 + b) hp.le hqp (by linarith) (by linarith)
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat, pow_one,
    show (2:ℕ) - 1 = 1 from rfl]
  rw [show etaFun b p = (1 + b) * p * (1 + p) from rfl] at hF ⊢
  generalize hbar d b p = q at hF hPnn hq0 hqp ⊢
  generalize hFdef : 2 * (1 + (1 + b) * p * (1 + p)) * q - (1 + b) * p * (1 + p) = F at hF ⊢
  calc _ = -((1 + b) * q ^ 2 * (12*(1+b)^2*p^4*q^3 - 24*(1+b)^2*p^4*q^2 + 15*(1+b)^2*p^4*q - 3*(1+b)^2*p^4 + 16*(1+b)^2*p^3*q^3 - 31*(1+b)^2*p^3*q^2 + 18*(1+b)^2*p^3*q - 3*(1+b)^2*p^3 + 4*(1+b)^2*p^2*q^3 - 7*(1+b)^2*p^2*q^2 + 3*(1+b)^2*p^2*q + 32*(1+b)*p^3*q^3 - 32*(1+b)*p^3*q^2 + 8*(1+b)*p^3*q + 56*(1+b)*p^2*q^3 - 56*(1+b)*p^2*q^2 + 12*(1+b)*p^2*q + 16*(1+b)*p*q^3 - 12*(1+b)*p*q^2 + 32*p*q^3 - 12*p*q^2 + 12*q^3)) / (p ^ 2 * F ^ 3) := by
        field_simp
        subst hFdef
        ring
    _ ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg
        · have : 0 ≤ (1 + b) * q ^ 2 * (12*(1+b)^2*p^4*q^3 - 24*(1+b)^2*p^4*q^2 + 15*(1+b)^2*p^4*q - 3*(1+b)^2*p^4 + 16*(1+b)^2*p^3*q^3 - 31*(1+b)^2*p^3*q^2 + 18*(1+b)^2*p^3*q - 3*(1+b)^2*p^3 + 4*(1+b)^2*p^2*q^3 - 7*(1+b)^2*p^2*q^2 + 3*(1+b)^2*p^2*q + 32*(1+b)*p^3*q^3 - 32*(1+b)*p^3*q^2 + 8*(1+b)*p^3*q + 56*(1+b)*p^2*q^3 - 56*(1+b)*p^2*q^2 + 12*(1+b)*p^2*q + 16*(1+b)*p*q^3 - 12*(1+b)*p*q^2 + 32*p*q^3 - 12*p*q^2 + 12*q^3) := by positivity
          linarith
        · positivity

lemma ffl321_part3 (d b : ℝ) (hd : 1 ≤ d) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ConcaveOn ℝ (Set.Icc 0 (1 / d)) (gEnvelope d b) := by
  have hd0 : 0 < d := by linarith
  have hinv : 1 / d ≤ 1 := by rw [div_le_one hd0]; exact hd
  have hGanti : AntitoneOn (fun t => ffl321R b t (hbar d b t)) (Set.Ioo 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 1)
    · intro x hx
      obtain ⟨V, -, hV⟩ := ffl321_G_deriv d b x hd hb0 hb1 hx.1 hx.2
      exact hV.continuousAt.continuousWithinAt
    · rw [interior_Ioo]; intro x hx
      obtain ⟨V, -, hV⟩ := ffl321_G_deriv d b x hd hb0 hb1 hx.1 hx.2
      exact hV.differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]; intro x hx
      obtain ⟨V, hV0, hV⟩ := ffl321_G_deriv d b x hd hb0 hb1 hx.1 hx.2
      rw [hV.deriv]; exact hV0
  have hcont_hbar : ∀ t, 0 ≤ t → ContinuousAt (hbar d b) t := by
    intro t ht
    have he : 0 ≤ etaFun b t := (ffl321_spec d b t hd hb0 ht).1
    have hec : Continuous (fun t => etaFun b t) := by unfold etaFun; fun_prop
    unfold hbar
    apply ContinuousAt.div
    · exact (hec.add ((hec.pow 2).add ((((hec.const_add 1).const_mul 4).mul_const d).mul
        (continuous_pow 2))).sqrt).continuousAt
    · exact ((hec.const_add 1).const_mul 2).continuousAt
    · positivity
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc 0 (1 / d))
  · intro x hx
    apply ContinuousAt.continuousWithinAt
    unfold gEnvelope
    exact ((hcont_hbar _ (Real.sqrt_nonneg x)).comp Real.continuous_sqrt.continuousAt).pow 2
  · rw [interior_Icc]; intro x hx
    exact (ffl321_g_hasDerivAt d b x hd hb0 hx.1).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]; intro x hx y hy hxy
    rw [(ffl321_g_hasDerivAt d b x hd hb0 hx.1).deriv,
      (ffl321_g_hasDerivAt d b y hd hb0 hy.1).deriv]
    have hs : ∀ z ∈ Set.Ioo 0 (1 / d), √z ∈ Set.Ioo 0 1 := by
      intro z hz
      refine ⟨Real.sqrt_pos.2 hz.1, ?_⟩
      rw [Real.sqrt_lt' one_pos]; linarith [hz.2]
    exact hGanti (hs x hx) (hs y hy) (Real.sqrt_le_sqrt hxy)

theorem solution (d b : ℝ) (hd : 1 ≤ d) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    StrictMonoOn (FairFacilityLoc.hbar d b) (Set.Ioc 0 1) ∧
      StrictMonoOn (FairFacilityLoc.omegaFun d b) (Set.Ioc 0 1) ∧
      ConcaveOn ℝ (Set.Icc 0 (1 / d)) (FairFacilityLoc.gEnvelope d b) :=
  ⟨ffl321_part1 d b hd hb0, ffl321_part2 d b hd hb0, ffl321_part3 d b hd hb0 hb1⟩
