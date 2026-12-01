-- Prove2me | solution 1 for MFIrrev.Equilibrium.Sys431_exists_unique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:14:05.812304+00:00
-- url     : https://prove2.me/submissions/5efa5579-f8d4-457b-bcf8-b19f2ce4ac38

import Mathlib
import Theorems.hex_51.hex_af.Thm_MFIrrev_Equilibrium_roots_4_29

open Set

namespace MFIrrevSys

open MFIrrev.Equilibrium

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

lemma alg (Ep Em ap am θ1 θ2 F1 F2 q2 π1 π2 : ℝ)
    (hKne : F1 * (θ2 * (Ep - Em) - (ap * Ep - am * Em)) + F2 * ((ap * Ep - am * Em) - θ1 * (Ep - Em)) ≠ 0)
    (hD : θ2 - θ1 ≠ 0) (hq2 : q2 ≠ 0) :
    ∃ A1 A2 B1 B2 : ℝ, (A1 + A2 = 0 ∧ Ep * A1 + Em * A2 - B1 - B2 = π1 ∧
        ap * Ep * A1 + am * Em * A2 - θ1 * B1 - θ2 * B2 = 0 ∧ F1 / q2 * B1 + F2 / q2 * B2 = π2) ∧
      ∀ A1' A2' B1' B2' : ℝ, (A1' + A2' = 0 ∧ Ep * A1' + Em * A2' - B1' - B2' = π1 ∧
        ap * Ep * A1' + am * Em * A2' - θ1 * B1' - θ2 * B2' = 0 ∧
          F1 / q2 * B1' + F2 / q2 * B2' = π2) →
        A1' = A1 ∧ A2' = A2 ∧ B1' = B1 ∧ B2' = B2 := by
  set K := F1 * (θ2 * (Ep - Em) - (ap * Ep - am * Em)) + F2 * ((ap * Ep - am * Em) - θ1 * (Ep - Em))
    with hK
  set N := (θ2 - θ1) * q2 * π2 + π1 * (F1 * θ2 - F2 * θ1) with hN
  have key : ∀ A1 A2 B1 B2 : ℝ, (A1 + A2 = 0 ∧ Ep * A1 + Em * A2 - B1 - B2 = π1 ∧
        ap * Ep * A1 + am * Em * A2 - θ1 * B1 - θ2 * B2 = 0 ∧ F1 / q2 * B1 + F2 / q2 * B2 = π2) →
      A1 * K = N ∧ A2 = -A1 ∧ (θ2 - θ1) * B1 = θ2 * ((Ep - Em) * A1 - π1) - (ap * Ep - am * Em) * A1 ∧
        (θ2 - θ1) * B2 = (ap * Ep - am * Em) * A1 - θ1 * ((Ep - Em) * A1 - π1) := by
    rintro A1 A2 B1 B2 ⟨e1, e2, e3, e4⟩
    have hA2 : A2 = -A1 := by linarith
    subst hA2
    have e4' : F1 * B1 + F2 * B2 = q2 * π2 := by
      rw [← e4]; field_simp
    have hB1 : (θ2 - θ1) * B1 = θ2 * ((Ep - Em) * A1 - π1) - (ap * Ep - am * Em) * A1 := by
      linear_combination -θ2 * e2 + e3
    have hB2 : (θ2 - θ1) * B2 = (ap * Ep - am * Em) * A1 - θ1 * ((Ep - Em) * A1 - π1) := by
      linear_combination θ1 * e2 - e3
    refine ⟨?_, rfl, hB1, hB2⟩
    rw [hK, hN]
    linear_combination (θ2 - θ1) * e4' - F1 * hB1 - F2 * hB2
  set A := N / K with hA
  have hAK : A * K = N := by rw [hA]; field_simp
  refine ⟨A, -A, (θ2 * ((Ep - Em) * A - π1) - (ap * Ep - am * Em) * A) / (θ2 - θ1),
    ((ap * Ep - am * Em) * A - θ1 * ((Ep - Em) * A - π1)) / (θ2 - θ1), ⟨by ring, ?_, ?_, ?_⟩, ?_⟩
  · field_simp; ring
  · field_simp; ring
  · have h : F1 * (θ2 * ((Ep - Em) * A - π1) - (ap * Ep - am * Em) * A)
        + F2 * ((ap * Ep - am * Em) * A - θ1 * ((Ep - Em) * A - π1)) = (θ2 - θ1) * q2 * π2 := by
      rw [hK, hN] at hAK; linear_combination hAK
    field_simp
    linear_combination h
  · intro A1' A2' B1' B2' hs
    obtain ⟨h1, h2, h3, h4⟩ := key A1' A2' B1' B2' hs
    have hA1eq : A1' = A := by rw [hA, eq_div_iff hKne]; exact h1
    refine ⟨hA1eq, by rw [h2, hA1eq], ?_, ?_⟩
    · rw [eq_div_iff hD, mul_comm, h3, hA1eq]
    · rw [eq_div_iff hD, mul_comm, h4, hA1eq]

theorem main (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (b1 b2 θ1 θ2 : ℝ) (hb : b1 < b2) (hθ12 : θ1 < θ2) (hθ2 : θ2 < 0)
    (hroot1 : phiBar m θ1 = 0) (hroot2 : phiBar m θ2 = 0) :
    ∃ A1 A2 B1 B2 : ℝ, Sys431 m b1 b2 θ1 θ2 A1 A2 B1 B2 ∧
      ∀ A1' A2' B1' B2' : ℝ, Sys431 m b1 b2 θ1 θ2 A1' A2' B1' B2' →
        A1' = A1 ∧ A2' = A2 ∧ B1' = B1 ∧ B2' = B2 := by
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
  have hs : 0 < m.σ 0 ^ 2 / 2 := by have := hσ 0; positivity
  have hq2 := (hp 1).1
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
  have hEp1 : 1 < Real.exp (alphaPlus m * (b2 - b1)) :=
    Real.one_lt_exp_iff.2 (mul_pos hap0 (sub_pos.2 hb))
  have hEm1 : Real.exp (alphaMinus m * (b2 - b1)) < 1 :=
    Real.exp_lt_one_iff.2 (mul_neg_of_neg_of_pos ham0 (sub_pos.2 hb))
  have hEm0 : 0 < Real.exp (alphaMinus m * (b2 - b1)) := Real.exp_pos _
  set Ep := Real.exp (alphaPlus m * (b2 - b1))
  set Em := Real.exp (alphaMinus m * (b2 - b1))
  set ap := alphaPlus m
  set am := alphaMinus m
  have hT1 : θ2 * (Ep - Em) - (ap * Ep - am * Em) < 0 := by
    have h1 : 0 < Ep * (ap - θ2) := mul_pos (by linarith) (by linarith)
    have h2 : 0 < Em * (θ2 - am) := mul_pos hEm0 (by linarith)
    linarith
  have hT2 : 0 < (ap * Ep - am * Em) - θ1 * (Ep - Em) := by
    have h1 : Em * (ap - θ1) < Ep * (ap - θ1) := mul_lt_mul_of_pos_right (by linarith) (by linarith)
    have h2 : Em * (am - θ1) < Em * (ap - θ1) := mul_lt_mul_of_pos_left (by linarith) hEm0
    linarith
  have hK0 : phiPoly m 0 θ1 * (θ2 * (Ep - Em) - (ap * Ep - am * Em))
      + phiPoly m 0 θ2 * ((ap * Ep - am * Em) - θ1 * (Ep - Em)) < 0 := by
    have := mul_neg_of_pos_of_neg hF1 hT1
    have := mul_neg_of_neg_of_pos hF2 hT2
    linarith
  exact alg Ep Em ap am θ1 θ2 (phiPoly m 0 θ1) (phiPoly m 0 θ2) (m.p 1) (piStat m 0) (piStat m 1)
    hK0.ne (by linarith) hq2.ne'

end MFIrrevSys

open MFIrrev.Equilibrium in
theorem solution (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (b1 b2 θ1 θ2 : ℝ) (hb : b1 < b2) (hθ12 : θ1 < θ2) (hθ2 : θ2 < 0)
    (hroot1 : phiBar m θ1 = 0) (hroot2 : phiBar m θ2 = 0) :
    ∃ A1 A2 B1 B2 : ℝ, Sys431 m b1 b2 θ1 θ2 A1 A2 B1 B2 ∧
      ∀ A1' A2' B1' B2' : ℝ, Sys431 m b1 b2 θ1 θ2 A1' A2' B1' B2' →
        A1' = A1 ∧ A2' = A2 ∧ B1' = B1 ∧ B2' = B2 :=
  MFIrrevSys.main m hδ hσ hp b1 b2 θ1 θ2 hb hθ12 hθ2 hroot1 hroot2
