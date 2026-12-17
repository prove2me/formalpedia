-- Prove2me | solution 1 for RightEntanglement.lemma_13
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:06:59.686432+00:00
-- url     : https://prove2.me/submissions/d5cdcfdf-4b75-4eca-9faa-ff2530af41e6

import Definitions.hex_8c.hex_a3.Def_RightEntanglement_HilbertOps

open RightEntanglement

/-- An operator commuting with `D * D` commutes with `D` when `D ≥ 0`: `D = √(D²)` is a
continuous function of `D²`. -/
private lemma commute_of_commute_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (D P : H →L[ℂ] H) (hD : D.IsPositive) (h : Commute (D * D) P) :
    Commute D P := by
  have h0 : (0 : H →L[ℂ] H) ≤ D := (ContinuousLinearMap.nonneg_iff_isPositive D).mpr hD
  have h00 : (0 : H →L[ℂ] H) ≤ D * D := by
    have h := star_mul_self_nonneg D
    rwa [hD.isSelfAdjoint.star_eq] at h
  have hsq : cfc Real.sqrt (D * D) = D := by
    rw [← cfcₙ_eq_cfc (hf0 := Real.sqrt_zero), ← CFC.sqrt_eq_real_sqrt _ h00, CFC.sqrt_mul_self D h0]
  rw [← hsq]
  exact h.cfc_real Real.sqrt

/-- Lemma 13 (weighted binary matching), arXiv:2610.06512v1, p. 19. Let `D > 0` (a positive
operator with trivial kernel) on a complex Hilbert space, and let `E^+, E^-, F^+, F^- ⪰ 0` satisfy
`E^+ + E^- = F^+ + F^- = I`. Fix `s ∈ {+1, −1}`. If `E^a D F^b = 0` whenever `ab = −s`, then all four
effects are projections commuting with `D`, and `E^a = F^{sa}`. -/
theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : H →L[ℂ] H) (hD : D.IsPositive) (hDinj : Function.Injective D)
    (E F : ℤˣ → H →L[ℂ] H) (hEpos : ∀ a, (E a).IsPositive) (hFpos : ∀ b, (F b).IsPositive)
    (hE : E 1 + E (-1) = 1) (hF : F 1 + F (-1) = 1) (s : ℤˣ)
    (h : ∀ a b : ℤˣ, a * b = -s → E a * D * F b = 0) :
    (∀ a, IsStarProjection (E a) ∧ Commute (E a) D) ∧
      (∀ b, IsStarProjection (F b) ∧ Commute (F b) D) ∧ ∀ a, E a = F (s * a) := by
  set P := E 1 with hP
  set Q := F s with hQ
  have hE' : E (-1) = 1 - P := by rw [hP, ← hE]; abel
  have hFs : F 1 + F (-1) = F s + F (-s) := by
    rcases Int.units_eq_one_or s with hs | hs <;> subst hs
    · rfl
    · simp only [neg_neg]; abel
  have hF' : F (-s) = 1 - Q := by rw [hQ, ← hF, hFs]; abel
  -- the two cross-zero relations
  have h1 : P * D * (1 - Q) = 0 := by
    rw [← hF']; exact h 1 (-s) (by simp)
  have h2 : (1 - P) * D * Q = 0 := by
    rw [← hE']; exact h (-1) s (by simp)
  have hPD : P * D = D * Q := by
    have e1 : P * D = P * D * Q := by
      rw [mul_sub, mul_one] at h1; exact sub_eq_zero.mp h1
    have e2 : D * Q = P * D * Q := by
      rw [sub_mul, sub_mul, one_mul] at h2; exact sub_eq_zero.mp h2
    rw [e1, e2]
  have hPsa : IsSelfAdjoint P := (hEpos 1).isSelfAdjoint
  have hQsa : IsSelfAdjoint Q := (hFpos s).isSelfAdjoint
  have hDsa : IsSelfAdjoint D := hD.isSelfAdjoint
  have hDP : D * P = Q * D := by
    have := congrArg star hPD
    rw [star_mul, star_mul, hPsa.star_eq, hQsa.star_eq, hDsa.star_eq] at this
    exact this
  have hPD2 : Commute (D * D) P := by
    show (D * D) * P = P * (D * D)
    calc (D * D) * P = D * (D * P) := by rw [mul_assoc]
      _ = D * (Q * D) := by rw [hDP]
      _ = (D * Q) * D := by rw [mul_assoc]
      _ = (P * D) * D := by rw [hPD]
      _ = P * (D * D) := by rw [mul_assoc]
  have hcomm : Commute D P := commute_of_commute_sq D P hD hPD2
  -- left cancellation by the injective `D`
  have hcancel : ∀ X Y : H →L[ℂ] H, D * X = D * Y → X = Y := by
    intro X Y hXY
    ext v
    apply hDinj
    have := congrArg (fun T : H →L[ℂ] H => T v) hXY
    simpa using this
  have hPQ : P = Q := by
    apply hcancel
    rw [← hPD, hcomm.eq]
  have hidem : P * P = P := by
    have h1'' : P * D * (1 - P) = 0 := by
      have := h1
      rwa [← hPQ] at this
    have h1' : D * (P * (1 - P)) = D * 0 := by
      rw [mul_zero, ← mul_assoc, hcomm.eq]
      exact h1''
    have h3 := hcancel _ _ h1'
    rw [mul_sub, mul_one] at h3
    exact (sub_eq_zero.mp h3).symm
  have hproj : IsStarProjection P := ⟨hidem, hPsa⟩
  have hprojc : IsStarProjection (1 - P) := hproj.one_sub
  have hcommc : Commute (1 - P) D := ((Commute.one_left D).sub_left hcomm.symm)
  have hEall : ∀ a, IsStarProjection (E a) ∧ Commute (E a) D := by
    intro a
    rcases Int.units_eq_one_or a with ha | ha <;> subst ha
    · exact ⟨hproj, hcomm.symm⟩
    · rw [hE']; exact ⟨hprojc, hcommc⟩
  have hFall : ∀ b, IsStarProjection (F b) ∧ Commute (F b) D := by
    intro b
    have hb : b = s ∨ b = -s := by
      rcases Int.units_eq_one_or b with hb | hb <;> rcases Int.units_eq_one_or s with hs | hs <;>
        subst hb <;> subst hs <;> simp
    rcases hb with hb | hb <;> subst hb
    · rw [← hQ, ← hPQ]; exact ⟨hproj, hcomm.symm⟩
    · rw [hF', ← hPQ]; exact ⟨hprojc, hcommc⟩
  refine ⟨hEall, hFall, ?_⟩
  intro a
  rcases Int.units_eq_one_or a with ha | ha <;> subst ha
  · rw [mul_one, ← hQ, ← hPQ]
  · rw [hE', mul_neg, mul_one, hF', hPQ]
