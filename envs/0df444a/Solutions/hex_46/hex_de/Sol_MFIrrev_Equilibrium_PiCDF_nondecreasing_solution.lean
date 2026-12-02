-- Prove2me | solution 1 for MFIrrev.Equilibrium.PiCDF_nondecreasing_solution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:50:25.812178+00:00
-- url     : https://prove2.me/submissions/d8e3b076-ee98-4435-90d2-a9827808ec39

import Mathlib
import Theorems.hex_51.hex_af.Thm_MFIrrev_Equilibrium_roots_4_29

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrevPiLE

/-- `q(ap) > q(am)` for the cubic `q(α) = α(α-θ₁)(α-θ₂)`, from `ϕ̄(θᵢ) = 0`. -/
lemma q_gt (s b s' b' q1 q2 θ1 θ2 ap am : ℝ) (hs : 0 < s) (hs' : 0 < s') (hq1 : 0 < q1)
    (hq2 : 0 < q2)
    (hap : s*ap^2 + b*ap - q1 = 0) (ham : s*am^2 + b*am - q1 = 0) (hap0 : 0 < ap)
    (hθ1 : θ1 < am) (hθ2 : am < θ2) (hθ20 : θ2 < 0)
    (hr1 : (s*θ1^2 + b*θ1 - q1) * (s'*θ1^2 + b'*θ1 - q2) - q1*q2 = 0)
    (hr2 : (s*θ2^2 + b*θ2 - q1) * (s'*θ2^2 + b'*θ2 - q2) - q1*q2 = 0) :
    am*(am-θ1)*(am-θ2) < ap*(ap-θ1)*(ap-θ2) := by
  set a2 := b*b' + (b*s' + b'*s)*(θ1+θ2) - q1*s' - q2*s + s*s'*(θ1^2 + θ1*θ2 + θ2^2) with ha2
  set a1 := -b*q2 - b'*q1 - (b*s' + b'*s)*θ1*θ2 - s*s'*θ1*θ2*(θ1+θ2) with ha1
  have hid : ∀ θ : ℝ, (s*θ^2 + b*θ - q1) * (s'*θ^2 + b'*θ - q2) - q1*q2
      = θ*(θ-θ1)*(θ-θ2)*(s*s'*θ + (s*b' + s'*b) + s*s'*(θ1+θ2)) + a2*θ^2 + a1*θ := by
    intro θ; rw [ha2, ha1]; ring
  have hθ10 : θ1 < 0 := by linarith
  have e1 : a2*θ1 + a1 = 0 := by
    have := hid θ1; rw [hr1] at this
    have h : θ1 * (a2*θ1 + a1) = 0 := by nlinarith [this]
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · exact h
  have e2 : a2*θ2 + a1 = 0 := by
    have := hid θ2; rw [hr2] at this
    have h : θ2 * (a2*θ2 + a1) = 0 := by nlinarith [this]
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · exact h
  have ha20 : a2 = 0 := by
    have : a2 * (θ1 - θ2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exfalso; linarith
  have ha10 : a1 = 0 := by rw [ha20] at e1; linarith
  set L : ℝ → ℝ := fun θ => s*s'*θ + (s*b' + s'*b) + s*s'*(θ1+θ2) with hL
  have hP : ∀ α, s*α^2 + b*α - q1 = 0 → α*(α-θ1)*(α-θ2) * L α = -(q1*q2) := by
    intro α hα
    have := hid α
    rw [hα, ha20, ha10] at this
    simp only [hL]; linarith
  have hqp : 0 < ap*(ap-θ1)*(ap-θ2) := by
    have : 0 < ap - θ1 := by linarith
    have : 0 < ap - θ2 := by linarith
    positivity
  have hqm : 0 < am*(am-θ1)*(am-θ2) := by
    have h1 : 0 < am - θ1 := by linarith
    have h2 : am - θ2 < 0 := by linarith
    have h3 : am < 0 := by linarith
    have e : am*(am-θ1)*(am-θ2) = (-am)*(am-θ1)*(-(am-θ2)) := by ring
    rw [e]
    exact mul_pos (mul_pos (neg_pos.2 h3) h1) (neg_pos.2 h2)
  have hPp := hP ap hap
  have hPm := hP am ham
  have hLp : L ap < 0 := by
    by_contra h; push Not at h
    have : 0 ≤ ap*(ap-θ1)*(ap-θ2) * L ap := mul_nonneg hqp.le h
    have : 0 < q1*q2 := mul_pos hq1 hq2
    linarith
  have hLm : L am < L ap := by
    simp only [hL]
    have : s*s'*am < s*s'*ap := by
      have : am < ap := by linarith
      exact mul_lt_mul_of_pos_left this (by positivity)
    linarith
  generalize ap*(ap-θ1)*(ap-θ2) = Qp at hqp hPp
  generalize am*(am-θ1)*(am-θ2) = Qm at hqm hPm
  generalize L ap = Lp at hLp hLm hPp
  generalize L am = Lm at hLm hPm
  have h1 : Qm * (-Lp) < Qm * (-Lm) := mul_lt_mul_of_pos_left (by linarith) hqm
  have h2 : Qm * (-Lm) = Qp * (-Lp) := by linarith
  have h3 : 0 < -Lp := by linarith
  by_contra hc; push Not at hc
  have : Qp * (-Lp) ≤ Qm * (-Lp) := mul_le_mul_of_nonneg_right hc h3.le
  linarith


lemma signs (s b q1 q2 θ1 θ2 ap am Ep Em A1 A2 B1 B2 π1 π2 : ℝ)
    (hs : 0 < s) (hq1 : 0 < q1) (hq2 : 0 < q2)
    (hap : s*ap^2 + b*ap - q1 = 0) (ham : s*am^2 + b*am - q1 = 0) (hap0 : 0 < ap)
    (hθ1 : θ1 < am) (hθ2 : am < θ2) (hθ20 : θ2 < 0)
    (hEp : 1 ≤ Ep) (hEm0 : 0 < Em) (hEm1 : Em ≤ 1)
    (hπ1 : (q1+q2)*π1 = q2) (hπ2 : (q1+q2)*π2 = q1)
    (e1 : A1 + A2 = 0) (e2 : Ep*A1 + Em*A2 - B1 - B2 = π1)
    (e3 : ap*Ep*A1 + am*Em*A2 - θ1*B1 - θ2*B2 = 0)
    (e4 : (s*θ1^2+b*θ1-q1)*B1 + (s*θ2^2+b*θ2-q1)*B2 = q2*π2)
    (hq : am*(am-θ1)*(am-θ2) < ap*(ap-θ1)*(ap-θ2)) :
    0 < A1 ∧ B2 < 0 ∧ 0 < θ1*B1 + θ2*B2 ∧
      (s*θ1^2+b*θ1-q1)*θ1*B1 + (s*θ2^2+b*θ2-q1)*θ2*B2 ≤ 0 := by
  have ham0 : am < 0 := by linarith
  have hθ10 : θ1 < 0 := by linarith
  have hb : b = -s*(ap+am) := by
    have : (ap - am)*(s*(ap+am) + b) = 0 := by linear_combination hap - ham
    rcases mul_eq_zero.1 this with h | h
    · exfalso; linarith
    · linarith
  subst hb
  have hq1e : q1 = -s*ap*am := by linear_combination -hap
  subst hq1e
  have hA2 : A2 = -A1 := by linarith
  subst hA2
  have hsum : B1 + B2 = A1*(Ep-Em) - π1 := by linear_combination -e2
  have hZ : θ1*B1 + θ2*B2 = A1*(ap*Ep - am*Em) := by linear_combination -e3
  have hB1 : (θ2-θ1)*B1 = θ2*(A1*(Ep-Em) - π1) - A1*(ap*Ep-am*Em) := by
    linear_combination θ2*hsum - hZ
  have hB2 : (θ2-θ1)*B2 = A1*(ap*Ep-am*Em) - θ1*(A1*(Ep-Em) - π1) := by
    linear_combination hZ - θ1*hsum
  obtain ⟨Kp, hKp⟩ : ∃ Kp : ℝ, Kp = (s*θ1^2 + (-s*(ap+am))*θ1 - (-s*ap*am))*(θ2*(Ep-Em) - (ap*Ep-am*Em))
      + (s*θ2^2 + (-s*(ap+am))*θ2 - (-s*ap*am))*((ap*Ep-am*Em) - θ1*(Ep-Em)) := ⟨_, rfl⟩
  have hA1eq : (-s*ap*am+q2)*A1*Kp = -q2*s*θ1*θ2*(θ2-θ1) := by
    linear_combination (-s*ap*am+q2)*(θ2-θ1)*e4
      - (-s*ap*am+q2)*(s*θ1^2 + (-s*(ap+am))*θ1 - (-s*ap*am))*hB1
      - (-s*ap*am+q2)*(s*θ2^2 + (-s*(ap+am))*θ2 - (-s*ap*am))*hB2
      + ((s*θ1^2 + (-s*(ap+am))*θ1 - (-s*ap*am))*θ2
        - (s*θ2^2 + (-s*(ap+am))*θ2 - (-s*ap*am))*θ1)*hπ1
      + q2*(θ2-θ1)*hπ2 + (-s*ap*am+q2)*A1*hKp
  -- signs of the pieces
  have hF1 : 0 < s*θ1^2 + (-s*(ap+am))*θ1 - (-s*ap*am) := by
    have : s*θ1^2 + (-s*(ap+am))*θ1 - (-s*ap*am) = s*((ap-θ1)*(am-θ1)) := by ring
    rw [this]; exact mul_pos hs (mul_pos (by linarith) (by linarith))
  have hF2 : s*θ2^2 + (-s*(ap+am))*θ2 - (-s*ap*am) < 0 := by
    have : s*θ2^2 + (-s*(ap+am))*θ2 - (-s*ap*am) = -(s*((ap-θ2)*(θ2-am))) := by ring
    rw [this]; exact neg_neg_iff_pos.2 (mul_pos hs (mul_pos (by linarith) (by linarith)))
  have hT1 : θ2*(Ep-Em) - (ap*Ep-am*Em) < 0 := by
    have h1 : 0 < Ep*(ap-θ2) := mul_pos (by linarith) (by linarith)
    have h2 : 0 < Em*(θ2-am) := mul_pos hEm0 (by linarith)
    linarith
  have hT2 : 0 < (ap*Ep-am*Em) - θ1*(Ep-Em) := by
    have h1 : Em*(ap-θ1) ≤ Ep*(ap-θ1) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : Em*(am-θ1) < Em*(ap-θ1) := mul_lt_mul_of_pos_left (by linarith) hEm0
    linarith
  have hKpneg : Kp < 0 := by
    rw [hKp]
    have := mul_neg_of_pos_of_neg hF1 hT1
    have := mul_neg_of_neg_of_pos hF2 hT2
    linarith
  have hQ : 0 < -s*ap*am + q2 := by
    have e : -s*ap*am = s*(ap*(-am)) := by ring
    rw [e]; linarith [mul_pos hs (mul_pos hap0 (neg_pos.2 ham0))]
  have hD : 0 < θ2 - θ1 := by linarith
  have hθθ : 0 < θ1*θ2 := mul_pos_of_neg_of_neg hθ10 hθ20
  have hA1 : 0 < A1 := by
    have hR : -q2*s*θ1*θ2*(θ2-θ1) < 0 := by
      have e : -q2*s*θ1*θ2*(θ2-θ1) = -(q2*s*(θ1*θ2)*(θ2-θ1)) := by ring
      rw [e]; exact neg_neg_iff_pos.2 (mul_pos (mul_pos (mul_pos hq2 hs) hθθ) hD)
    by_contra h; push Not at h
    have : 0 ≤ (-s*ap*am+q2)*A1*Kp :=
      mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hQ.le h) hKpneg.le
    linarith
  refine ⟨hA1, ?_, ?_, ?_⟩
  · -- B2 < 0
    have hid : (-s*ap*am+q2)*(-Kp)*((θ2-θ1)*B2)
        = -q2*θ1*(θ2-θ1)*((ap*Ep-am*Em)*(s*θ1 + (-s*(ap+am))) - (-s*ap*am)*(Ep-Em)) := by
      linear_combination (-s*ap*am+q2)*(-Kp)*hB2 + (-((ap*Ep-am*Em) - θ1*(Ep-Em)))*hA1eq
        + (-θ1*Kp)*hπ1 + (-q2*θ1)*hKp
    have hbr : (ap*Ep-am*Em)*(s*θ1 + (-s*(ap+am))) - (-s*ap*am)*(Ep-Em) < 0 := by
      have e : (ap*Ep-am*Em)*(s*θ1 + (-s*(ap+am))) - (-s*ap*am)*(Ep-Em)
          = s*(Ep*(ap*(θ1-ap)) - Em*(am*(θ1-am))) := by ring
      rw [e]
      have h1 : Ep*(ap*(θ1-ap)) < 0 := mul_neg_of_pos_of_neg (by linarith)
        (mul_neg_of_pos_of_neg hap0 (by linarith))
      have h2 : 0 < Em*(am*(θ1-am)) := mul_pos hEm0 (mul_pos_of_neg_of_neg ham0 (by linarith))
      exact mul_neg_of_pos_of_neg hs (by linarith)
    have hrhs : -q2*θ1*(θ2-θ1)*((ap*Ep-am*Em)*(s*θ1 + (-s*(ap+am))) - (-s*ap*am)*(Ep-Em)) < 0 := by
      have e : -q2*θ1*(θ2-θ1)*((ap*Ep-am*Em)*(s*θ1 + (-s*(ap+am))) - (-s*ap*am)*(Ep-Em))
        = (q2*(-θ1)*(θ2-θ1))*((ap*Ep-am*Em)*(s*θ1 + (-s*(ap+am))) - (-s*ap*am)*(Ep-Em)) := by ring
      rw [e]; exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hq2 (by linarith)) hD) hbr
    have hpos : 0 < (-s*ap*am+q2)*(-Kp)*(θ2-θ1) := mul_pos (mul_pos hQ (by linarith)) hD
    by_contra h; push Not at h
    have : 0 ≤ (-s*ap*am+q2)*(-Kp)*((θ2-θ1)*B2) := by
      have e : (-s*ap*am+q2)*(-Kp)*((θ2-θ1)*B2) = ((-s*ap*am+q2)*(-Kp)*(θ2-θ1))*B2 := by ring
      rw [e]; exact mul_nonneg hpos.le h
    linarith
  · -- θ₁B₁ + θ₂B₂ = A₁ v > 0
    rw [hZ]
    have : 0 < ap*Ep - am*Em := by
      have := mul_pos hap0 (by linarith : (0:ℝ) < Ep)
      have := mul_pos (neg_pos.2 ham0) hEm0
      linarith
    exact mul_pos hA1 this
  · -- the slope of `Π(·,2)` at `b₂`
    set Y := (s*θ1^2 + (-s*(ap+am))*θ1 - (-s*ap*am))*θ1*B1
      + (s*θ2^2 + (-s*(ap+am))*θ2 - (-s*ap*am))*θ2*B2 with hYdef
    have hid : (-s*ap*am+q2)*(-Kp)*((θ2-θ1)*Y)
        = -q2*θ1*θ2*(θ2-θ1)^2*(s^2*(Ep*(ap*(ap-θ1)*(ap-θ2)) - Em*(am*(am-θ1)*(am-θ2)))) := by
      rw [hYdef]
      linear_combination (-s*ap*am+q2)*(-Kp)*(s*θ1^2 + (-s*(ap+am))*θ1 - (-s*ap*am))*θ1*hB1
        + (-s*ap*am+q2)*(-Kp)*(s*θ2^2 + (-s*(ap+am))*θ2 - (-s*ap*am))*θ2*hB2
        + (s*(θ1 - θ2)*(-Em*am^2*ap + Em*am^2*θ1 + Em*am^2*θ2 + Em*am*ap*θ1 + Em*am*ap*θ2 - Em*am*θ1^2 - 2*Em*am*θ1*θ2 - Em*am*θ2^2 - Em*ap*θ1*θ2 + Em*θ1^2*θ2 + Em*θ1*θ2^2 + Ep*am*ap^2 - Ep*am*ap*θ1 - Ep*am*ap*θ2 + Ep*am*θ1*θ2 - Ep*ap^2*θ1 - Ep*ap^2*θ2 + Ep*ap*θ1^2 + 2*Ep*ap*θ1*θ2 + Ep*ap*θ2^2 - Ep*θ1^2*θ2 - Ep*θ1*θ2^2))*hA1eq + (Kp*s*θ1*θ2*(θ1 - θ2)*(-am - ap + θ1 + θ2))*hπ1 + (q2*s*θ1*θ2*(θ1 - θ2)*(-am - ap + θ1 + θ2))*hKp
    have hqm : 0 < am*(am-θ1)*(am-θ2) := by
      have e : am*(am-θ1)*(am-θ2) = (-am)*(am-θ1)*(-(am-θ2)) := by ring
      rw [e]; exact mul_pos (mul_pos (neg_pos.2 ham0) (by linarith)) (neg_pos.2 (by linarith))
    have hbr : 0 < Ep*(ap*(ap-θ1)*(ap-θ2)) - Em*(am*(am-θ1)*(am-θ2)) := by
      have h1 : ap*(ap-θ1)*(ap-θ2) ≤ Ep*(ap*(ap-θ1)*(ap-θ2)) :=
        le_mul_of_one_le_left (lt_trans hqm hq).le hEp
      have h2 : Em*(am*(am-θ1)*(am-θ2)) ≤ am*(am-θ1)*(am-θ2) :=
        mul_le_of_le_one_left hqm.le hEm1
      linarith
    have hrhs : -q2*θ1*θ2*(θ2-θ1)^2*(s^2*(Ep*(ap*(ap-θ1)*(ap-θ2)) - Em*(am*(am-θ1)*(am-θ2)))) < 0 := by
      have e : -q2*θ1*θ2*(θ2-θ1)^2*(s^2*(Ep*(ap*(ap-θ1)*(ap-θ2)) - Em*(am*(am-θ1)*(am-θ2))))
        = -(q2*(θ1*θ2)*(θ2-θ1)^2*(s^2*(Ep*(ap*(ap-θ1)*(ap-θ2)) - Em*(am*(am-θ1)*(am-θ2))))) := by ring
      rw [e]
      exact neg_neg_iff_pos.2 (mul_pos (mul_pos (mul_pos hq2 hθθ) (pow_pos hD 2)) (mul_pos (pow_pos hs 2) hbr))
    have hpos : 0 < (-s*ap*am+q2)*(-Kp)*(θ2-θ1) := mul_pos (mul_pos hQ (by linarith)) hD
    by_contra h; push Not at h
    have : 0 < (-s*ap*am+q2)*(-Kp)*((θ2-θ1)*Y) := by
      have e : (-s*ap*am+q2)*(-Kp)*((θ2-θ1)*Y) = ((-s*ap*am+q2)*(-Kp)*(θ2-θ1))*Y := by ring
      rw [e]; exact mul_pos hpos h
    linarith


open MFIrrev.Equilibrium

/-- A sum of two exponentials `c₁e^{θ₁(z-k)} + c₂e^{θ₂(z-k)}` is nondecreasing on `[k,∞)` when
`θ₁ ≤ θ₂`, `c₂θ₂ ≥ 0` and the slope `c₁θ₁ + c₂θ₂` at `k` is nonnegative. -/
lemma expsum_mono (c1 c2 θ1 θ2 k : ℝ) (h12 : θ1 ≤ θ2) (hc2 : 0 ≤ c2*θ2)
    (hc : 0 ≤ c1*θ1 + c2*θ2) :
    MonotoneOn (fun z => c1*Real.exp (θ1*(z-k)) + c2*Real.exp (θ2*(z-k))) (Ici k) := by
  have hd : ∀ x, HasDerivAt (fun z => c1*Real.exp (θ1*(z-k)) + c2*Real.exp (θ2*(z-k)))
      (c1*(Real.exp (θ1*(x-k))*θ1) + c2*(Real.exp (θ2*(x-k))*θ2)) x := by
    intro x
    have h1 : HasDerivAt (fun z => θ1*(z-k)) θ1 x := by
      simpa using ((hasDerivAt_id x).sub_const k).const_mul θ1
    have h2 : HasDerivAt (fun z => θ2*(z-k)) θ2 x := by
      simpa using ((hasDerivAt_id x).sub_const k).const_mul θ2
    exact ((h1.exp).const_mul c1).add ((h2.exp).const_mul c2)
  apply monotoneOn_of_deriv_nonneg (convex_Ici k)
  · exact fun x _ => (hd x).continuousAt.continuousWithinAt
  · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hd x).deriv]
    have hx' : 0 < x - k := sub_pos.2 hx
    have hE : Real.exp (θ1*(x-k)) ≤ Real.exp (θ2*(x-k)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h12 hx'.le)
    have e : c1*(Real.exp (θ1*(x-k))*θ1) + c2*(Real.exp (θ2*(x-k))*θ2)
        = Real.exp (θ1*(x-k)) * (c1*θ1 + c2*θ2)
          + (Real.exp (θ2*(x-k)) - Real.exp (θ1*(x-k))) * (c2*θ2) := by ring
    rw [e]
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le hc) (mul_nonneg (sub_nonneg.2 hE) hc2)

lemma quad_root (s B R p x : ℝ) (hs : s ≠ 0) (hR2 : R^2 = B^2 + 2*s*p)
    (hx : x * s = -B + R ∨ x * s = -B - R) : s/2*x^2 + B*x - p = 0 := by
  apply mul_left_cancel₀ hs
  rcases hx with hx | hx
  · linear_combination ((x*s + (-B + R))/2 + B) * hx + (1/2 : ℝ) * hR2
  · linear_combination ((x*s + (-B - R))/2 + B) * hx + (1/2 : ℝ) * hR2

/-- Roots of `ϕ₁`: `α₁^±` are roots, `α₁⁺ > 0 > α₁⁻`. -/
lemma alpha_facts (m : Params) (hδ : 0 < m.δ) (hσ0 : 0 < m.σ 0) (hp0 : 0 < m.p 0) :
    phiPoly m 0 (alphaPlus m) = 0 ∧ phiPoly m 0 (alphaMinus m) = 0 ∧
      0 < alphaPlus m ∧ alphaMinus m < 0 := by
  have hs : 0 < m.σ 0 ^ 2 := pow_pos hσ0 2
  have hB0 : 0 < m.δ + m.σ 0 ^ 2 / 2 := by positivity
  have hR2 : Real.sqrt ((m.δ + m.σ 0 ^ 2 / 2) ^ 2 + 2 * m.σ 0 ^ 2 * m.p 0) ^ 2
      = (m.δ + m.σ 0 ^ 2 / 2) ^ 2 + 2 * m.σ 0 ^ 2 * m.p 0 := Real.sq_sqrt (by positivity)
  have hR0 := Real.sqrt_nonneg ((m.δ + m.σ 0 ^ 2 / 2) ^ 2 + 2 * m.σ 0 ^ 2 * m.p 0)
  have hRB : m.δ + m.σ 0 ^ 2 / 2 < Real.sqrt ((m.δ + m.σ 0 ^ 2 / 2) ^ 2 + 2 * m.σ 0 ^ 2 * m.p 0) := by
    have : (m.δ + m.σ 0 ^ 2 / 2) ^ 2
        < Real.sqrt ((m.δ + m.σ 0 ^ 2 / 2) ^ 2 + 2 * m.σ 0 ^ 2 * m.p 0) ^ 2 := by
      rw [hR2]; have := mul_pos (mul_pos two_pos hs) hp0; linarith
    exact lt_of_pow_lt_pow_left₀ 2 hR0 this
  have hne : m.σ 0 ^ 2 ≠ 0 := hs.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold phiPoly alphaPlus
    exact quad_root _ _ _ _ _ hne hR2 (Or.inl (div_mul_cancel₀ _ hne))
  · unfold phiPoly alphaMinus
    exact quad_root _ _ _ _ _ hne hR2 (Or.inr (div_mul_cancel₀ _ hne))
  · unfold alphaPlus; exact div_pos (by linarith) hs
  · unfold alphaMinus; exact div_neg_of_neg_of_pos (by linarith) hs

lemma factor (s b q ap am : ℝ) (hne : ap ≠ am)
    (hap : s*ap^2 + b*ap - q = 0) (ham : s*am^2 + b*am - q = 0) (θ : ℝ) :
    s*θ^2 + b*θ - q = s*(θ-ap)*(θ-am) := by
  have hb : b = -s*(ap+am) := by
    apply mul_left_cancel₀ (sub_ne_zero.2 hne)
    linear_combination hap - ham
  subst hb
  have hq : q = -s*ap*am := by linear_combination -hap
  subst hq
  ring

theorem mono_main (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (b1 b2 θ1 θ2 A1 A2 B1 B2 : ℝ) (hb : b1 ≤ b2) (hθ12 : θ1 < θ2) (hθ2 : θ2 < 0)
    (hroot1 : phiBar m θ1 = 0) (hroot2 : phiBar m θ2 = 0)
    (hsys : Sys431 m b1 b2 θ1 θ2 A1 A2 B1 B2) (j : Fin 2) :
    Monotone (fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z j) ∧
      ∀ z, 0 ≤ PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z j := by
  obtain ⟨t1, t2, t4, h12, h20, h4, hiff, ht1, ht2⟩ := roots_4_29 m hδ hσ hp
  have hc1 : θ1 = t1 ∨ θ1 = t2 := by
    rcases (hiff θ1).1 hroot1 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso; linarith
    · exfalso; linarith
  have hc2 : θ2 = t1 ∨ θ2 = t2 := by
    rcases (hiff θ2).1 hroot2 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso; linarith
    · exfalso; linarith
  have key : θ1 = t1 ∧ θ2 = t2 := by
    rcases hc1 with h | h <;> rcases hc2 with h' | h'
    · exfalso; rw [h, h'] at hθ12; exact lt_irrefl _ hθ12
    · exact ⟨h, h'⟩
    · exfalso; rw [h, h'] at hθ12; linarith
    · exfalso; rw [h, h'] at hθ12; exact lt_irrefl _ hθ12
  have ham1 : θ1 < alphaMinus m := by rw [key.1]; exact ht1
  have ham2 : alphaMinus m < θ2 := by rw [key.2]; exact ht2
  obtain ⟨hapr, hamr, hap0, ham0⟩ := alpha_facts m hδ (hσ 0) (hp 0).1
  obtain ⟨e1, e2, e3, e4⟩ := hsys
  have hq1 := (hp 0).1
  have hq2 := (hp 1).1
  have hs : 0 < m.σ 0 ^ 2 / 2 := by have := hσ 0; positivity
  have hs' : 0 < m.σ 1 ^ 2 / 2 := by have := hσ 1; positivity
  have hπ0 : piStat m 0 = m.p 1 / (m.p 0 + m.p 1) := by simp [piStat, twoStatePi]
  have hπ1 : piStat m 1 = m.p 0 / (m.p 0 + m.p 1) := by simp [piStat, twoStatePi]
  have hsum : m.p 0 + m.p 1 ≠ 0 := by linarith
  have hπ0' : (m.p 0 + m.p 1) * piStat m 0 = m.p 1 := by rw [hπ0]; field_simp
  have hπ1' : (m.p 0 + m.p 1) * piStat m 1 = m.p 0 := by rw [hπ1]; field_simp
  have e4' : phiPoly m 0 θ1 * B1 + phiPoly m 0 θ2 * B2 = m.p 1 * piStat m 1 := by
    rw [← e4]; unfold phi1i; field_simp
  have hq := q_gt (m.σ 0 ^ 2 / 2) (m.δ + m.σ 0 ^ 2 / 2) (m.σ 1 ^ 2 / 2) (m.δ + m.σ 1 ^ 2 / 2)
    (m.p 0) (m.p 1) θ1 θ2 (alphaPlus m) (alphaMinus m) hs hs' hq1 hq2 hapr hamr hap0 ham1 ham2 hθ2
    hroot1 hroot2
  have hEp : 1 ≤ Real.exp (alphaPlus m * (b2 - b1)) :=
    Real.one_le_exp (mul_nonneg hap0.le (sub_nonneg.2 hb))
  have hEm1 : Real.exp (alphaMinus m * (b2 - b1)) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg ham0.le (sub_nonneg.2 hb))
  obtain ⟨hA1, hB2, hZ, hY⟩ := signs (m.σ 0 ^ 2 / 2) (m.δ + m.σ 0 ^ 2 / 2) (m.p 0) (m.p 1) θ1 θ2
    (alphaPlus m) (alphaMinus m) _ _ A1 A2 B1 B2 (piStat m 0) (piStat m 1) hs hq1 hq2 hapr hamr
    hap0 ham1 ham2 hθ2 hEp (Real.exp_pos _) hEm1 hπ0' hπ1' e1 e2 e3 e4' hq
  have hfac := factor (m.σ 0 ^ 2 / 2) (m.δ + m.σ 0 ^ 2 / 2) (m.p 0) (alphaPlus m) (alphaMinus m)
    (by linarith) hapr hamr
  have hF1 : 0 < phiPoly m 0 θ1 := by
    show 0 < m.σ 0 ^ 2 / 2 * θ1 ^ 2 + (m.δ + m.σ 0 ^ 2 / 2) * θ1 - m.p 0
    rw [hfac]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hs (by linarith)) (by linarith)
  have hF2 : phiPoly m 0 θ2 < 0 := by
    show m.σ 0 ^ 2 / 2 * θ2 ^ 2 + (m.δ + m.σ 0 ^ 2 / 2) * θ2 - m.p 0 < 0
    rw [hfac]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hs (by linarith)) (by linarith)
  have hY' : phiPoly m 0 θ1 * θ1 * B1 + phiPoly m 0 θ2 * θ2 * B2 ≤ 0 := hY
  -- regime 1
  have hf0 : ∀ z, PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 0 =
      (if z ≤ b1 then 0
        else if z < b2 then
          A1 * Real.exp (alphaPlus m * (z - b1)) + A2 * Real.exp (alphaMinus m * (z - b1))
        else B1 * Real.exp (θ1 * (z - b2)) + B2 * Real.exp (θ2 * (z - b2)) + piStat m 0) :=
    fun z => rfl
  have hf1 : ∀ z, PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 1 =
      (if z ≤ b2 then 0
        else -B1 * phi1i m θ1 * Real.exp (θ1 * (z - b2)) - B2 * phi1i m θ2 * Real.exp (θ2 * (z - b2))
          + piStat m 1) :=
    fun z => rfl
  have g_mono : Monotone (fun z =>
      A1 * Real.exp (alphaPlus m * (z - b1)) + A2 * Real.exp (alphaMinus m * (z - b1))) := by
    intro x y hxy
    have hA2 : A2 = -A1 := by linarith
    simp only [hA2]
    have h1 : Real.exp (alphaPlus m * (x - b1)) ≤ Real.exp (alphaPlus m * (y - b1)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hap0.le)
    have h2 : Real.exp (alphaMinus m * (y - b1)) ≤ Real.exp (alphaMinus m * (x - b1)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left (by linarith) ham0.le)
    have := mul_le_mul_of_nonneg_left h1 hA1.le
    have := mul_le_mul_of_nonneg_left h2 hA1.le
    linarith
  have m0 : Monotone (fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 0) := by
    have mA : MonotoneOn (fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 0) (Iic b2) := by
      rw [← Iic_union_Icc_eq_Iic hb]
      refine MonotoneOn.union_right ?_ ?_ isGreatest_Iic (isLeast_Icc hb)
      · intro x hx y hy _
        simp only
        rw [hf0, hf0, if_pos (show x ≤ b1 from hx), if_pos (show y ≤ b1 from hy)]
      · have heq : ∀ z ∈ Icc b1 b2, PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 0 =
            A1 * Real.exp (alphaPlus m * (z - b1)) + A2 * Real.exp (alphaMinus m * (z - b1)) := by
          intro z hz
          rcases eq_or_lt_of_le hz.1 with h | h
          · rw [← h, hf0, if_pos le_rfl]
            simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
            linarith
          · rcases eq_or_lt_of_le hz.2 with h' | h'
            · rw [h', hf0, if_neg (not_le.2 (h' ▸ h)), if_neg (lt_irrefl _)]
              simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
              linarith
            · rw [hf0, if_neg (not_le.2 h), if_pos h']
        intro x hx y hy hxy
        simp only
        rw [heq x hx, heq y hy]
        exact g_mono hxy
    have mB : MonotoneOn (fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 0) (Ici b2) := by
      have heq : ∀ z ∈ Ici b2, PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 0 =
          (B1 * Real.exp (θ1 * (z - b2)) + B2 * Real.exp (θ2 * (z - b2))) + piStat m 0 := by
        intro z hz
        have hz' : b2 ≤ z := hz
        rcases le_or_gt z b1 with h | h
        · have hzb : z = b2 := le_antisymm (h.trans hb) hz'
          have hb12 : b1 = b2 := le_antisymm hb (hzb ▸ h)
          rw [hf0, if_pos h, hzb]
          simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
          rw [hb12] at e2
          simp only [sub_self, mul_zero, Real.exp_zero, one_mul] at e2
          linarith
        · rw [hf0, if_neg (not_le.2 h), if_neg (not_lt.2 hz')]
      have hm := expsum_mono B1 B2 θ1 θ2 b2 hθ12.le
        (mul_nonneg_of_nonpos_of_nonpos hB2.le hθ2.le) (by linarith)
      intro x hx y hy hxy
      simp only
      rw [heq x hx, heq y hy]
      have := hm hx hy hxy
      simp only at this
      linarith
    exact mA.Iic_union_Ici mB
  -- regime 2
  have m1 : Monotone (fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 1) := by
    have mA : MonotoneOn (fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 1) (Iic b2) := by
      intro x hx y hy _
      simp only
      rw [hf1, hf1, if_pos (show x ≤ b2 from hx), if_pos (show y ≤ b2 from hy)]
    have mB : MonotoneOn (fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 1) (Ici b2) := by
      have heq : ∀ z ∈ Ici b2, PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 1 =
          ((-B1 * phi1i m θ1) * Real.exp (θ1 * (z - b2))
            + (-B2 * phi1i m θ2) * Real.exp (θ2 * (z - b2))) + piStat m 1 := by
        intro z hz
        have hz' : b2 ≤ z := hz
        rcases eq_or_lt_of_le hz' with h | h
        · rw [← h, hf1, if_pos le_rfl]
          simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
          linarith
        · rw [hf1, if_neg (not_le.2 h)]
          ring
      have hφ2 : phi1i m θ2 < 0 := div_neg_of_neg_of_pos hF2 hq2
      have hcc2 : 0 ≤ (-B2 * phi1i m θ2) * θ2 :=
        mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) hφ2.le) hθ2.le
      have hcc : 0 ≤ (-B1 * phi1i m θ1) * θ1 + (-B2 * phi1i m θ2) * θ2 := by
        have e : (-B1 * phi1i m θ1) * θ1 + (-B2 * phi1i m θ2) * θ2
            = -(phiPoly m 0 θ1 * θ1 * B1 + phiPoly m 0 θ2 * θ2 * B2) / m.p 1 := by
          unfold phi1i; ring
        rw [e]; exact div_nonneg (by linarith) hq2.le
      have hm := expsum_mono (-B1 * phi1i m θ1) (-B2 * phi1i m θ2) θ1 θ2 b2 hθ12.le hcc2 hcc
      intro x hx y hy hxy
      simp only
      rw [heq x hx, heq y hy]
      have := hm hx hy hxy
      simp only at this
      linarith
    exact mA.Iic_union_Ici mB
  fin_cases j
  · refine ⟨m0, fun z => ?_⟩
    have h0 : PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 (min z b1) 0 = 0 := by
      rw [hf0, if_pos (min_le_right _ _)]
    have := m0 (min_le_left z b1)
    simp only at this
    show 0 ≤ PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 0
    linarith
  · refine ⟨m1, fun z => ?_⟩
    have h0 : PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 (min z b2) 1 = 0 := by
      rw [hf1, if_pos (min_le_right _ _)]
    have := m1 (min_le_left z b2)
    simp only at this
    show 0 ≤ PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 1
    linarith


/-- two-exponential sum `c₁e^{k₁(z-s)} + c₂e^{k₂(z-s)} + d` -/
noncomputable def es (c1 k1 c2 k2 d s z : ℝ) : ℝ :=
  c1 * Real.exp (k1 * (z - s)) + c2 * Real.exp (k2 * (z - s)) + d

lemma es_hasDerivAt (c1 k1 c2 k2 d s z : ℝ) :
    HasDerivAt (es c1 k1 c2 k2 d s) (es (c1 * k1) k1 (c2 * k2) k2 0 s z) z := by
  have h1 : HasDerivAt (fun z => k1 * (z - s)) k1 z := by
    have := ((hasDerivAt_id' z).sub_const s).const_mul k1
    rwa [mul_one] at this
  have h2 : HasDerivAt (fun z => k2 * (z - s)) k2 z := by
    have := ((hasDerivAt_id' z).sub_const s).const_mul k2
    rwa [mul_one] at this
  have := (((h1.exp).const_mul c1).add ((h2.exp).const_mul c2)).add_const d
  exact this.congr_deriv (by simp only [es]; ring)

lemma es_deriv (c1 k1 c2 k2 d s : ℝ) :
    deriv (es c1 k1 c2 k2 d s) = es (c1 * k1) k1 (c2 * k2) k2 0 s :=
  funext fun z => (es_hasDerivAt c1 k1 c2 k2 d s z).deriv

lemma es_contDiff (c1 k1 c2 k2 d s : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (es c1 k1 c2 k2 d s) := by
  unfold es; fun_prop

lemma es_tendsto (c1 k1 c2 k2 d s : ℝ) (h1 : k1 < 0) (h2 : k2 < 0) :
    Tendsto (es c1 k1 c2 k2 d s) atTop (𝓝 d) := by
  have hz : Tendsto (fun z : ℝ => z - s) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-s) tendsto_id
  have e1 := Real.tendsto_exp_atBot.comp (hz.const_mul_atTop_of_neg h1)
  have e2 := Real.tendsto_exp_atBot.comp (hz.const_mul_atTop_of_neg h2)
  have := ((e1.const_mul c1).add (e2.const_mul c2)).add_const d
  unfold es
  simpa using this

/-- gluing two `C¹` functions with matching value and slope at `x` -/
lemma glue_C1 (g1 g2 : ℝ → ℝ) (x : ℝ) (h1 : ContDiff ℝ 1 g1) (h2 : ContDiff ℝ 1 g2)
    (hv : g1 x = g2 x) (hd : deriv g1 x = deriv g2 x) :
    ContDiff ℝ 1 (fun z => if z ≤ x then g1 z else g2 z) := by
  have hD : ∀ z, HasDerivAt (fun z => if z ≤ x then g1 z else g2 z)
      (if z ≤ x then deriv g1 z else deriv g2 z) z := by
    intro z
    rcases lt_trichotomy z x with hz | hz | hz
    · rw [if_pos hz.le]
      refine ((h1.differentiable one_ne_zero) z).hasDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hz] with y hy
      rw [if_pos (le_of_lt hy)]
    · rw [hz, if_pos le_rfl]
      have hl : HasDerivWithinAt (fun y => if y ≤ x then g1 y else g2 y) (deriv g1 x) (Iic x) x := by
        refine ((h1.differentiable one_ne_zero) x).hasDerivAt.hasDerivWithinAt.congr (fun y hy => ?_) ?_
        · rw [if_pos (mem_Iic.mp hy)]
        · rw [if_pos le_rfl]
      have hr : HasDerivWithinAt (fun y => if y ≤ x then g1 y else g2 y) (deriv g1 x) (Ici x) x := by
        rw [hd]
        refine ((h2.differentiable one_ne_zero) x).hasDerivAt.hasDerivWithinAt.congr (fun y hy => ?_) ?_
        · by_cases h : y ≤ x
          · rw [if_pos h, le_antisymm h (mem_Ici.mp hy), hv]
          · rw [if_neg h]
        · rw [if_pos le_rfl, hv]
      have := hl.union hr
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
    · rw [if_neg (not_le.mpr hz)]
      refine ((h2.differentiable one_ne_zero) z).hasDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hz] with y hy
      rw [if_neg (not_le.mpr hy)]
  rw [contDiff_one_iff_deriv]
  refine ⟨fun z => (hD z).differentiableAt, ?_⟩
  have : deriv (fun z => if z ≤ x then g1 z else g2 z) =
      fun z => if z ≤ x then deriv g1 z else deriv g2 z := funext fun z => (hD z).deriv
  rw [this]
  exact Continuous.if_le (h1.continuous_deriv le_rfl) (h2.continuous_deriv le_rfl)
    continuous_id continuous_const (fun z hz => by rw [hz, hd])


theorem ode_main (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (b1 b2 θ1 θ2 A1 A2 B1 B2 : ℝ) (hb : b1 ≤ b2) (hθ12 : θ1 < θ2) (hθ2 : θ2 < 0)
    (hroot1 : phiBar m θ1 = 0) (hroot2 : phiBar m θ2 = 0)
    (hsys : Sys431 m b1 b2 θ1 θ2 A1 A2 B1 B2) :
    (∀ z, z < b1 → PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 0 = 0) ∧
    (∀ z, z < b2 → PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 1 = 0) ∧
    (∀ j, Continuous fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z j) ∧
    ContDiffOn ℝ 1 (fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 0) {b1}ᶜ ∧
    ContDiffOn ℝ 2 (fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 0) {b1, b2}ᶜ ∧
    ContDiffOn ℝ 2 (fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 1) {b2}ᶜ ∧
    (∀ j, ∀ z, ![b1, b2] j < z → z ≠ b2 →
      m.σ j ^ 2 / 2 * deriv (deriv fun y => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 y j) z
        + (m.δ + m.σ j ^ 2 / 2) * deriv (fun y => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 y j) z
        + ∑ k, genMat m k j * PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z k = 0) ∧
    (∀ j, Tendsto (fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z j) atTop (𝓝 (piStat m j))) := by
  obtain ⟨r1, r2, r3, r4⟩ := hsys
  have hp0 := (hp 0).1
  have hp1 := (hp 1).1
  have hθ1 : θ1 < 0 := hθ12.trans hθ2
  set ap := alphaPlus m with hap_def
  set am := alphaMinus m with ham_def
  set π0 := piStat m 0 with hπ0
  set π1 := piStat m 1 with hπ1
  set φ1 := phi1i m θ1 with hφ1
  set φ2 := phi1i m θ2 with hφ2
  -- the three smooth pieces
  set e1 := es A1 ap A2 am 0 b1 with he1
  set e2 := es B1 θ1 B2 θ2 π0 b2 with he2
  set e3 := es (-B1 * φ1) θ1 (-B2 * φ2) θ2 π1 b2 with he3
  have hP0 : ∀ z, PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 0 =
      if z ≤ b1 then 0 else if z < b2 then e1 z else e2 z := by
    intro z; simp only [PiCDF, he1, he2, es, Matrix.cons_val_zero]; split_ifs <;> ring
  have hP1 : ∀ z, PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 1 = if z ≤ b2 then 0 else e3 z := by
    intro z; simp only [PiCDF, he3, es, Matrix.cons_val_one, Matrix.cons_val_zero]
    split_ifs <;> ring
  -- matching conditions
  have hv : e1 b2 = e2 b2 := by
    simp only [he1, he2, es, sub_self, mul_zero, Real.exp_zero]; linarith
  have hd : deriv e1 b2 = deriv e2 b2 := by
    rw [he1, he2, es_deriv, es_deriv]
    simp only [es, sub_self, mul_zero, Real.exp_zero]; linarith
  have hv1 : e1 b1 = 0 := by simp only [he1, es, sub_self, mul_zero, Real.exp_zero]; linarith
  have hv3 : e3 b2 = 0 := by simp only [he3, es, sub_self, mul_zero, Real.exp_zero]; linarith
  set G := fun z => if z ≤ b2 then e1 z else e2 z with hG_def
  have hG : ContDiff ℝ 1 G := glue_C1 e1 e2 b2 (es_contDiff _ _ _ _ _ _) (es_contDiff _ _ _ _ _ _) hv hd
  -- local descriptions
  have L0a : ∀ z, z < b1 → (fun y => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 y 0) =ᶠ[𝓝 z] fun _ => 0 := by
    intro z hz
    filter_upwards [Iio_mem_nhds hz] with y hy
    rw [hP0, if_pos (le_of_lt hy)]
  have L0b : ∀ z, b1 < z → z < b2 → (fun y => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 y 0) =ᶠ[𝓝 z] e1 := by
    intro z hz1 hz2
    filter_upwards [Ioo_mem_nhds hz1 hz2] with y hy
    rw [hP0, if_neg (not_le.mpr hy.1), if_pos hy.2]
  have L0c : ∀ z, b2 < z → (fun y => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 y 0) =ᶠ[𝓝 z] e2 := by
    intro z hz
    filter_upwards [Ioi_mem_nhds hz] with y hy
    rw [hP0, if_neg (not_le.mpr (lt_of_le_of_lt hb hy)), if_neg (not_lt.mpr (le_of_lt hy))]
  have L0G : ∀ z, b1 < z → (fun y => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 y 0) =ᶠ[𝓝 z] G := by
    intro z hz
    filter_upwards [Ioi_mem_nhds hz] with y hy
    rw [hP0, if_neg (not_le.mpr hy), hG_def]
    simp only
    rcases lt_trichotomy y b2 with h | h | h
    · rw [if_pos h, if_pos h.le]
    · rw [if_neg (lt_irrefl _ ∘ (h ▸ ·)), if_pos h.le, h, hv]
    · rw [if_neg (not_lt.mpr h.le), if_neg (not_le.mpr h)]
  have L1a : ∀ z, z < b2 → (fun y => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 y 1) =ᶠ[𝓝 z] fun _ => 0 := by
    intro z hz
    filter_upwards [Iio_mem_nhds hz] with y hy
    rw [hP1, if_pos (le_of_lt hy)]
  have L1c : ∀ z, b2 < z → (fun y => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 y 1) =ᶠ[𝓝 z] e3 := by
    intro z hz
    filter_upwards [Ioi_mem_nhds hz] with y hy
    rw [hP1, if_neg (not_le.mpr hy)]
  -- algebraic facts
  obtain ⟨hapr, hamr, -, -⟩ := alpha_facts m hδ (hσ 0) hp0
  unfold phiPoly at hapr hamr
  have hp1ne : m.p 1 ≠ 0 := hp1.ne'
  have f1 : m.p 1 * φ1 = phiPoly m 0 θ1 := by rw [hφ1, phi1i]; field_simp
  have f2 : m.p 1 * φ2 = phiPoly m 0 θ2 := by rw [hφ2, phi1i]; field_simp
  have g1 : φ1 * phiPoly m 1 θ1 = m.p 0 := by
    have := hroot1; unfold phiBar at this
    rw [hφ1, phi1i, div_mul_eq_mul_div, div_eq_iff hp1ne]; linarith
  have g2 : φ2 * phiPoly m 1 θ2 = m.p 0 := by
    have := hroot2; unfold phiBar at this
    rw [hφ2, phi1i, div_mul_eq_mul_div, div_eq_iff hp1ne]; linarith
  unfold phiPoly at f1 f2 g1 g2
  have hπ : m.p 0 * π0 = m.p 1 * π1 := by
    rw [hπ0, hπ1]; simp only [piStat, twoStatePi, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    try ring
  have dd : ∀ (c1 k1 c2 k2 d s : ℝ), deriv (deriv (es c1 k1 c2 k2 d s)) =
      es (c1 * k1 * k1) k1 (c2 * k2 * k2) k2 0 s := by
    intro c1 k1 c2 k2 d s; rw [es_deriv, es_deriv]
  refine ⟨fun z hz => by rw [hP0, if_pos hz.le], fun z hz => by rw [hP1, if_pos hz.le],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · have : (fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 0) = fun z => if z ≤ b1 then 0 else G z := by
        funext z
        by_cases h : z ≤ b1
        · rw [hP0]; simp [h]
        · exact (L0G z (not_le.mp h)).eq_of_nhds.trans (by rw [if_neg h])
      try simp only [Fin.zero_eta]
      rw [this]
      exact Continuous.if_le continuous_const hG.continuous continuous_id continuous_const
        (fun z hz => by (try simp only at hz); rw [hz, hG_def]; simp only [if_pos hb, hv1])
    · have : (fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z 1) = fun z => if z ≤ b2 then 0 else e3 z :=
        funext hP1
      try simp only [Fin.mk_one]
      rw [this]
      exact Continuous.if_le continuous_const (es_contDiff _ _ _ _ _ _ (n := 0)).continuous
        continuous_id continuous_const (fun z hz => by (try simp only at hz); rw [hz, hv3])
  · intro z hz
    rcases lt_or_gt_of_ne (show z ≠ b1 from hz) with h | h
    · exact (contDiffAt_const.congr_of_eventuallyEq (L0a z h)).contDiffWithinAt
    · exact (hG.contDiffAt.congr_of_eventuallyEq (L0G z h)).contDiffWithinAt
  · intro z hz
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
    rcases lt_or_gt_of_ne hz.1 with h | h
    · exact (contDiffAt_const.congr_of_eventuallyEq (L0a z h)).contDiffWithinAt
    rcases lt_or_gt_of_ne hz.2 with h' | h'
    · exact ((es_contDiff _ _ _ _ _ _).contDiffAt.congr_of_eventuallyEq (L0b z h h')).contDiffWithinAt
    · exact ((es_contDiff _ _ _ _ _ _).contDiffAt.congr_of_eventuallyEq (L0c z h')).contDiffWithinAt
  · intro z hz
    rcases lt_or_gt_of_ne (show z ≠ b2 from hz) with h | h
    · exact (contDiffAt_const.congr_of_eventuallyEq (L1a z h)).contDiffWithinAt
    · exact ((es_contDiff _ _ _ _ _ _).contDiffAt.congr_of_eventuallyEq (L1c z h)).contDiffWithinAt
  · intro j z hz hz2
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero] at hz ⊢
      rw [Fin.sum_univ_two]
      simp only [genMat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rcases lt_or_gt_of_ne hz2 with h | h
      · have E := L0b z hz h
        rw [E.deriv.deriv_eq, E.deriv_eq, E.eq_of_nhds, (L1a z h).eq_of_nhds, dd, he1, es_deriv]
        simp only [es]
        linear_combination (A1 * Real.exp (ap * (z - b1))) * hapr
          + (A2 * Real.exp (am * (z - b1))) * hamr
      · have E := L0c z h
        rw [E.deriv.deriv_eq, E.deriv_eq, E.eq_of_nhds, (L1c z h).eq_of_nhds, dd, he2, he3, es_deriv]
        simp only [es]
        linear_combination (-B1 * Real.exp (θ1 * (z - b2))) * f1
          + (-B2 * Real.exp (θ2 * (z - b2))) * f2 - hπ
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hz ⊢
      rw [Fin.sum_univ_two]
      simp only [genMat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have E := L1c z hz
      rw [E.deriv.deriv_eq, E.deriv_eq, E.eq_of_nhds, (L0c z hz).eq_of_nhds, dd, he2, he3, es_deriv]
      simp only [es]
      linear_combination (-B1 * Real.exp (θ1 * (z - b2))) * g1
        + (-B2 * Real.exp (θ2 * (z - b2))) * g2 + hπ
  · intro j
    fin_cases j
    · refine (es_tendsto B1 θ1 B2 θ2 π0 b2 hθ1 hθ2).congr' ?_
      filter_upwards [eventually_gt_atTop b2] with z hz
      exact ((L0c z hz).eq_of_nhds).symm
    · refine (es_tendsto (-B1 * φ1) θ1 (-B2 * φ2) θ2 π1 b2 hθ1 hθ2).congr' ?_
      filter_upwards [eventually_gt_atTop b2] with z hz
      exact ((L1c z hz).eq_of_nhds).symm


end MFIrrevPiLE

open MFIrrev.Equilibrium in
theorem solution (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (b1 b2 θ1 θ2 A1 A2 B1 B2 : ℝ) (hb : b1 ≤ b2) (hθ12 : θ1 < θ2) (hθ2 : θ2 < 0)
    (hroot1 : phiBar m θ1 = 0) (hroot2 : phiBar m θ2 = 0)
    (hsys : Sys431 m b1 b2 θ1 θ2 A1 A2 B1 B2) :
    (∀ j, Monotone fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z j) ∧
    (∀ j, ∀ z, z < ![b1, b2] j → PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z j = 0) ∧
    (∀ j, Continuous fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z j) ∧
    (∀ j, ContDiffOn ℝ 1 (fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z j) {![b1, b2] j}ᶜ) ∧
    (∀ j, ContDiffOn ℝ 2 (fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z j) {b1, b2}ᶜ) ∧
    (∀ j, ∀ z, ![b1, b2] j < z → z ≠ b1 → z ≠ b2 →
      m.σ j ^ 2 / 2 * deriv (deriv fun y => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 y j) z
        + (m.δ + m.σ j ^ 2 / 2) * deriv (fun y => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 y j) z
        + ∑ k, genMat m k j * PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z k = 0) ∧
    (∀ j, Tendsto (fun z => PiCDF m b1 b2 θ1 θ2 A1 A2 B1 B2 z j) atTop (𝓝 (piStat m j))) := by
  obtain ⟨z0, z1, hcont, hc1, hc2a, hc2b, hode, hlim⟩ :=
    MFIrrevPiLE.ode_main m hδ hσ hp b1 b2 θ1 θ2 A1 A2 B1 B2 hb hθ12 hθ2 hroot1 hroot2 hsys
  refine ⟨fun j => (MFIrrevPiLE.mono_main m hδ hσ hp b1 b2 θ1 θ2 A1 A2 B1 B2 hb hθ12 hθ2
    hroot1 hroot2 hsys j).1, ?_, hcont, ?_, ?_, ?_, hlim⟩
  · intro j z hz
    fin_cases j
    · exact z0 z hz
    · exact z1 z hz
  · intro j
    fin_cases j
    · exact hc1
    · exact hc2b.of_le (by norm_num)
  · intro j
    fin_cases j
    · exact hc2a
    · exact hc2b.mono (fun z hz => by
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
        exact hz.2)
  · intro j z hz _ hz2
    exact hode j z hz hz2
