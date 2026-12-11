-- Prove2me | solution 1 for Romaniv2026ClearRings.peirce_schur
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-11T08:55:47.985366+00:00
-- url     : https://prove2.me/submissions/4d9735aa-cd0a-4bf9-aee5-dd0ddf363e8e

import Mathlib
import Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs

namespace Romaniv2026ClearRings

open Matrix


section Ring

variable {R : Type*} [Ring R]

/-- Proposition 1.1, classical step: `r` is unit-regular iff `r = e v` with `e` idempotent and
`v` a unit. -/
theorem isUnitRegular_iff_idem_mul_unit (r : R) :
    IsUnitRegular r ↔ ∃ e v : R, IsIdempotentElem e ∧ IsUnit v ∧ r = e * v := by
  constructor
  · rintro ⟨x, hx, hr⟩
    obtain ⟨u, rfl⟩ := hx
    refine ⟨r * u, ↑u⁻¹, ?_, Units.isUnit _, ?_⟩
    · show r * u * (r * u) = r * u
      rw [← mul_assoc, hr]
    · rw [mul_assoc, Units.mul_inv, mul_one]
  · rintro ⟨e, v, he, hv, rfl⟩
    obtain ⟨u, rfl⟩ := hv
    refine ⟨↑u⁻¹, Units.isUnit _, ?_⟩
    calc e * ↑u * ↑u⁻¹ * (e * ↑u) = e * e * ↑u := by
          rw [mul_assoc e, Units.mul_inv, mul_one, mul_assoc]
      _ = e * ↑u := by rw [he.eq]

/-- Proposition 1.1, right-handed step: `r` is unit-regular iff `r = w f` with `f` idempotent and
`w` a unit. -/
theorem isUnitRegular_iff_unit_mul_idem (r : R) :
    IsUnitRegular r ↔ ∃ f w : R, IsIdempotentElem f ∧ IsUnit w ∧ r = w * f := by
  constructor
  · rintro ⟨x, hx, hr⟩
    obtain ⟨u, rfl⟩ := hx
    refine ⟨u * r, ↑u⁻¹, ?_, Units.isUnit _, ?_⟩
    · show u * r * (u * r) = u * r
      simp only [mul_assoc] at hr ⊢
      rw [hr]
    · rw [← mul_assoc, Units.inv_mul, one_mul]
  · rintro ⟨f, w, hf, hw, rfl⟩
    obtain ⟨u, rfl⟩ := hw
    refine ⟨↑u⁻¹, Units.isUnit _, ?_⟩
    calc ↑u * f * ↑u⁻¹ * (↑u * f) = ↑u * (f * f) := by
          rw [mul_assoc (↑u * f), ← mul_assoc (↑u⁻¹ : R), Units.inv_mul, one_mul, mul_assoc]
      _ = ↑u * f := by rw [hf.eq]

/-- Proposition 1.1: clear is equivalent to left unit-clean. -/
theorem isClear_iff_isLeftUnitClean (a : R) : IsClear a ↔ IsLeftUnitClean a := by
  constructor
  · rintro ⟨r, u, hr, hu, rfl⟩
    obtain ⟨e, v, he, hv, rfl⟩ := (isUnitRegular_iff_idem_mul_unit r).1 hr
    exact ⟨e, u, v, he, hu, hv, rfl⟩
  · rintro ⟨e, u, v, he, hu, hv, rfl⟩
    exact ⟨e * v, u, (isUnitRegular_iff_idem_mul_unit _).2 ⟨e, v, he, hv, rfl⟩, hu, rfl⟩

/-- Proposition 1.1: clear is equivalent to right unit-clean. -/
theorem isClear_iff_isRightUnitClean (a : R) : IsClear a ↔ IsRightUnitClean a := by
  constructor
  · rintro ⟨r, u, hr, hu, rfl⟩
    obtain ⟨f, w, hf, hw, rfl⟩ := (isUnitRegular_iff_unit_mul_idem r).1 hr
    exact ⟨f, u, w, hf, hu, hw, rfl⟩
  · rintro ⟨f, u, w, hf, hu, hw, rfl⟩
    exact ⟨w * f, u, (isUnitRegular_iff_unit_mul_idem _).2 ⟨f, w, hf, hw, rfl⟩, hu, rfl⟩

theorem isUnitRegular_of_isUnit {u : R} (hu : IsUnit u) : IsUnitRegular u := by
  obtain ⟨v, rfl⟩ := hu
  exact ⟨↑v⁻¹, Units.isUnit _, by rw [Units.mul_inv, one_mul]⟩

theorem isUnitRegular_of_idem {e : R} (he : IsIdempotentElem e) : IsUnitRegular e :=
  ⟨1, isUnit_one, by rw [mul_one, he.eq]⟩

theorem isUnitRegular_zero : IsUnitRegular (0 : R) := ⟨1, isUnit_one, by simp⟩

/-- Section 2 (from Zabavsky, Domsha and Romaniv, Lemma 2): right unit-regular stable range one
implies that the ring is clear. -/
theorem isClearRing_of_rightURSROne (h : RightURSROne R) : IsClearRing R := by
  intro a
  obtain ⟨r, hr, hu⟩ := h a (-1) 0 (-1) (by simp)
  exact ⟨r, a + -1 * r, hr, hu, by noncomm_ring⟩

/-- Remark 2.4: idempotent stable range one implies unit-regular stable range one. -/
theorem rightURSROne_of_rightISROne (h : RightISROne R) : RightURSROne R := by
  intro a b x y hxy
  obtain ⟨e, he, hu⟩ := h a b x y hxy
  exact ⟨e, isUnitRegular_of_idem he, hu⟩

/-- Remark 2.4: unit stable range one implies unit-regular stable range one. -/
theorem rightURSROne_of_rightUSROne (h : RightUSROne R) : RightURSROne R := by
  intro a b x y hxy
  obtain ⟨u, hu, hu'⟩ := h a b x y hxy
  exact ⟨u, isUnitRegular_of_isUnit hu, hu'⟩

/-- Jacobson's lemma: `1 + a b` is a unit iff `1 + b a` is. -/
theorem isUnit_one_add_mul_swap {a b : R} (h : IsUnit (1 + a * b)) : IsUnit (1 + b * a) := by
  obtain ⟨c, hc⟩ := h.exists_right_inv
  obtain ⟨c', hc'⟩ := h.exists_left_inv
  have hcc : c' = c := by
    calc c' = c' * ((1 + a * b) * c) := by rw [hc, mul_one]
      _ = c := by rw [← mul_assoc, hc', one_mul]
  subst hcc
  refine ⟨⟨1 + b * a, 1 - b * c' * a, ?_, ?_⟩, rfl⟩
  · have : b * ((1 + a * b) * c') * a = b * a := by rw [hc, mul_one]
    calc (1 + b * a) * (1 - b * c' * a) = 1 + b * a - b * ((1 + a * b) * c') * a := by noncomm_ring
      _ = 1 := by rw [this]; abel
  · have : b * (c' * (1 + a * b)) * a = b * a := by rw [hc', mul_one]
    calc (1 - b * c' * a) * (1 + b * a) = 1 + b * a - b * (c' * (1 + a * b)) * a := by noncomm_ring
      _ = 1 := by rw [this]; abel

/-- Theorem 2.5, (ii) ⇔ (iii) via Jacobson's lemma. -/
theorem isUnit_one_add_mul_comm (a b : R) : IsUnit (1 + a * b) ↔ IsUnit (1 + b * a) :=
  ⟨isUnit_one_add_mul_swap, isUnit_one_add_mul_swap⟩

/-- Theorem 2.5, (i) ⇒ (ii), unit part: right unit-regular stable range one gives, for all
`p, q`, a unit-regular `r` with `1 + p (q - r)` a unit. -/
theorem oq2_i_to_ii (h : RightURSROne R) (p q : R) :
    ∃ r : R, IsUnitRegular r ∧ IsUnit (1 + p * (q - r)) := by
  obtain ⟨r, hr, hu⟩ := h (1 + p * q) (-p) 1 q (by noncomm_ring)
  exact ⟨r, hr, by convert hu using 1; noncomm_ring⟩

/-- Theorem 2.5, (iii) ⇒ (iv), given left stable range one (which the paper takes from
Vaserstein's symmetry theorem). -/
theorem oq2_iii_to_iv (hsr : LeftStableRangeOne R)
    (h : ∀ p q : R, ∃ r : R, IsUnitRegular r ∧ IsUnit (1 + (q - r) * p)) : LeftURSROne R := by
  intro a b x y hxy
  obtain ⟨z, hz⟩ := hsr a b x y hxy
  obtain ⟨w, hw⟩ := hz
  obtain ⟨r', hr', hu⟩ := h (-b) (↑w⁻¹ * z)
  obtain ⟨v, hv, hrv⟩ := hr'
  obtain ⟨v', rfl⟩ := hv
  refine ⟨↑w * r', ⟨↑v' * ↑w⁻¹, (v' * w⁻¹).isUnit, ?_⟩, ?_⟩
  · calc ↑w * r' * (↑v' * ↑w⁻¹) * (↑w * r') = ↑w * (r' * ↑v' * r') := by
          simp only [mul_assoc, Units.inv_mul_cancel_left]
      _ = ↑w * r' := by rw [hrv]
  · have key : a + ↑w * r' * b = ↑w * (1 + (↑w⁻¹ * z - r') * -b) := by
      have hwa : (↑w : R) * (↑w⁻¹ * a) = a := Units.mul_inv_cancel_left w a
      have ha : ↑w⁻¹ * a = 1 - ↑w⁻¹ * z * b := by
        have : (↑w⁻¹ : R) * (a + z * b) = 1 := by rw [← hw, Units.inv_mul]
        rw [mul_add, ← mul_assoc] at this
        rw [← this]; abel
      calc a + ↑w * r' * b = ↑w * (↑w⁻¹ * a) + ↑w * r' * b := by rw [hwa]
        _ = ↑w * (1 + (↑w⁻¹ * z - r') * -b) := by rw [ha]; noncomm_ring
    rw [key]
    exact w.isUnit.mul hu

/-- In any ring, if `x` lies in the Jacobson radical then `1 + y x` is a unit for every `y`. -/
theorem isUnit_one_add_mul_of_mem_jacobson {x : R} (hx : x ∈ Ideal.jacobson (⊥ : Ideal R))
    (y : R) : IsUnit (1 + y * x) := by
  have left : ∀ y : R, ∃ z : R, z * (1 + y * x) = 1 := by
    intro y
    obtain ⟨z, hz⟩ := Ideal.mem_jacobson_iff.1 hx y
    rw [Ideal.mem_bot] at hz
    exact ⟨z, calc z * (1 + y * x) = z * y * x + z := by noncomm_ring
      _ = 1 := sub_eq_zero.1 hz⟩
  obtain ⟨z, hz⟩ := left y
  have hz' : z = 1 + (-(z * y)) * x := by
    have : z + z * y * x = 1 := by rw [← hz]; noncomm_ring
    rw [← this]; noncomm_ring
  obtain ⟨z', hz''⟩ := left (-(z * y))
  rw [← hz'] at hz''
  have hzz : z' = 1 + y * x := by
    calc z' = z' * (z * (1 + y * x)) := by rw [hz, mul_one]
      _ = 1 + y * x := by rw [← mul_assoc, hz'', one_mul]
  exact ⟨⟨1 + y * x, z, by rw [← hzz]; exact hz'', hz⟩, rfl⟩

/-- Proposition 4.6 (first part): adding an element of the Jacobson radical to a clear element
gives a clear element. -/
theorem isClear_add_jacobson {p j : R} (hp : IsClear p) (hj : j ∈ Ideal.jacobson (⊥ : Ideal R)) :
    IsClear (p + j) := by
  obtain ⟨r, u, hr, hu, rfl⟩ := hp
  obtain ⟨w, rfl⟩ := hu
  refine ⟨r, ↑w + j, hr, ?_, by abel⟩
  have h1 := isUnit_one_add_mul_of_mem_jacobson hj ↑w⁻¹
  have : (↑w : R) + j = ↑w * (1 + ↑w⁻¹ * j) := by
    rw [mul_add, mul_one, Units.mul_inv_cancel_left]
  rw [this]
  exact w.isUnit.mul h1

/-- The idempotent of the proof of Theorem 3.1 (⇐): for an idempotent `E` and any `w`,
`G = (1 + E w)(1 - E)` is idempotent; it is nonzero when `E ≠ 1` and differs from `1` when
`E ≠ 0`. -/
theorem schur_idempotent {E : R} (hE : IsIdempotentElem E) (w : R) :
    IsIdempotentElem ((1 + E * w) * (1 - E)) ∧
      (E ≠ 1 → (1 + E * w) * (1 - E) ≠ 0) ∧ (E ≠ 0 → (1 + E * w) * (1 - E) ≠ 1) := by
  have h1 : (1 - E) * (1 + E * w) = 1 - E := by
    have : E * E = E := hE.eq
    calc (1 - E) * (1 + E * w) = 1 - E + (E - E * E) * w := by noncomm_ring
      _ = 1 - E := by rw [this, sub_self, zero_mul, add_zero]
  have h2 : (1 - E) * (1 - E) = 1 - E := hE.one_sub.eq
  refine ⟨?_, ?_, ?_⟩
  · show (1 + E * w) * (1 - E) * ((1 + E * w) * (1 - E)) = (1 + E * w) * (1 - E)
    rw [mul_assoc, ← mul_assoc (1 - E), h1, h2]
  · intro hne h0
    apply hne
    have : (1 - E) * ((1 + E * w) * (1 - E)) = 1 - E := by rw [← mul_assoc, h1, h2]
    rw [h0, mul_zero] at this
    exact (sub_eq_zero.1 this.symm).symm
  · intro hne h0
    apply hne
    have : (1 + E * w) * (1 - E) * E = 0 := by
      rw [mul_assoc, sub_mul, one_mul, hE.eq, sub_self, mul_zero]
    rw [h0, one_mul] at this
    exact this

end Ring




/-- Proposition 4.5, the integers: an integer is clear iff it lies in `{-2, -1, 0, 1, 2}`. -/
theorem int_isClear_iff (a : ℤ) : IsClear a ↔ -2 ≤ a ∧ a ≤ 2 := by
  constructor
  · rintro ⟨r, u, ⟨v, hv, hr⟩, hu, rfl⟩
    have hr' : r = 0 ∨ r = 1 ∨ r = -1 := by
      rcases Int.isUnit_iff.1 hv with rfl | rfl
      · have : r * (r - 1) = 0 := by linear_combination hr
        rcases mul_eq_zero.1 this with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (by linarith))
      · have : r * (r + 1) = 0 := by linear_combination -hr
        rcases mul_eq_zero.1 this with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (by linarith))
    rcases Int.isUnit_iff.1 hu with rfl | rfl <;> rcases hr' with rfl | rfl | rfl <;> norm_num
  · rintro ⟨h1, h2⟩
    have hU : IsUnitRegular (1 : ℤ) := ⟨1, isUnit_one, by norm_num⟩
    have hU' : IsUnitRegular (-1 : ℤ) := ⟨-1, isUnit_one.neg, by norm_num⟩
    have hZ : IsUnitRegular (0 : ℤ) := ⟨1, isUnit_one, by norm_num⟩
    interval_cases a
    · exact ⟨-1, -1, hU', isUnit_one.neg, by norm_num⟩
    · exact ⟨0, -1, hZ, isUnit_one.neg, by norm_num⟩
    · exact ⟨1, -1, hU, isUnit_one.neg, by norm_num⟩
    · exact ⟨0, 1, hZ, isUnit_one, by norm_num⟩
    · exact ⟨1, 1, hU, isUnit_one, by norm_num⟩

/-- Proposition 4.5: the corner `ℤ` of `M₂(ℤ)` is not a clear ring. -/
theorem int_not_isClearRing : ¬ IsClearRing ℤ := fun h => by
  have := (int_isClear_iff 3).1 (h 3)
  omega

/-- Remark 2.4: `𝔽₂` has idempotent stable range one. -/
theorem zmod2_rightISROne : RightISROne (ZMod 2) := by
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  intro a b x y h
  rcases h01 a with rfl | rfl
  · rcases h01 b with rfl | rfl
    · exfalso; simp at h
    · exact ⟨1, IsIdempotentElem.one, by norm_num⟩
  · exact ⟨0, IsIdempotentElem.zero, by norm_num⟩

/-- Remark 2.4: `𝔽₂` does not have unit stable range one. -/
theorem zmod2_not_rightUSROne : ¬ RightUSROne (ZMod 2) := by
  intro h
  obtain ⟨u, hu, hu'⟩ := h 1 1 1 0 (by decide)
  have hu1 : u = 1 := by
    fin_cases u
    · exact absurd hu not_isUnit_zero
    · rfl
  subst hu1
  have h0 : (1 + 1 * 1 : ZMod 2) = 0 := by decide
  rw [h0] at hu'
  exact not_isUnit_zero hu'

/-- Theorem 2.2: `C([0,1], ℝ)` is a 2-good (hence clear) ring, but it does not have right
unit-regular stable range one. -/
theorem continuous_interval_counterexample :
    IsTwoGoodRing C(unitInterval, ℝ) ∧ IsClearRing C(unitInterval, ℝ) ∧
      ¬ RightURSROne C(unitInterval, ℝ) := by
  have h2 : IsTwoGoodRing C(unitInterval, ℝ) := by
    intro f
    let g : C(unitInterval, ℝ) := ⟨fun t => (f t + |f t| + 1) / 2, by fun_prop⟩
    refine ⟨g, f - g, ?_, ?_, by abel⟩
    · rw [ContinuousMap.isUnit_iff_forall_ne_zero]
      intro t
      show (f t + |f t| + 1) / 2 ≠ 0
      have := neg_abs_le (f t)
      intro h; linarith
    · rw [ContinuousMap.isUnit_iff_forall_ne_zero]
      intro t
      show f t - (f t + |f t| + 1) / 2 ≠ 0
      have := le_abs_self (f t)
      intro h; linarith
  refine ⟨h2, fun f => ?_, ?_⟩
  · obtain ⟨u, v, hu, hv, rfl⟩ := h2 f
    obtain ⟨w, rfl⟩ := hu
    exact ⟨w, v, ⟨↑w⁻¹, Units.isUnit _, by rw [Units.mul_inv, one_mul]⟩, hv, rfl⟩
  · intro h
    let a : C(unitInterval, ℝ) := ⟨fun t => 2 * (t : ℝ) - 1, by fun_prop⟩
    let b : C(unitInterval, ℝ) := ⟨fun t => 4 * (t : ℝ) * (1 - t), by fun_prop⟩
    obtain ⟨r, -, hu⟩ := h a b a 1 (by ext t; simp [a, b]; ring)
    rw [ContinuousMap.isUnit_iff_forall_ne_zero] at hu
    have hcont : Continuous (fun t : unitInterval => (a + b * r) t) := (a + b * r).continuous
    have h0 : (a + b * r) 0 = -1 := by simp [a, b]
    have h1 : (a + b * r) 1 = 1 := by simp [a, b]; norm_num
    obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hcont (show (0 : ℝ) ∈ Set.Icc _ _ by
      rw [h0, h1]; constructor <;> norm_num)
    exact hu t ht

section Matrices

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- Theorem 3.1 (⇒), the explicit decomposition: `diag(1, d)` is non-trivially clear in
`M₂(R)` over any nonzero commutative ring. -/
theorem diag_one_isNontriviallyClear (d : R) :
    IsNontriviallyClear (!![1, 0; 0, d] : Matrix (Fin 2) (Fin 2) R) := by
  refine ⟨!![1, 1; -1, -1], !![0, -1; 1, d + 1], ⟨!![-1, -1; 0, -1], ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]; simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have := congrFun (congrFun h 0) 0
    simp at this
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]; simp
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]; simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Theorem 3.4 (⇐), the leading `3 × 3` block: `diag(1, d₂, d₃)` is non-trivially clear in
`M₃(R)` over any nonzero commutative ring. -/
theorem diag_three_isNontriviallyClear (d₂ d₃ : R) :
    IsNontriviallyClear (!![1, 0, 0; 0, d₂, 0; 0, 0, d₃] : Matrix (Fin 3) (Fin 3) R) := by
  refine ⟨!![0, 0, 0; 0, d₂, 1; 0, -1, 0], !![1, 0, 0; 0, 0, -1; 0, 1, d₃],
    ⟨!![1, 0, 0; 0, 0, -1; 0, 1, d₂], ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_three]; simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · intro h
    have := congrFun (congrFun h 1) 2
    simp at this
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_three]; simp
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_three]; simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp

end Matrices




section TwoGood

variable {S : Type*} [Ring S]

theorem isTwoGood_mul_unit {a w : S} (ha : IsTwoGood a) (hw : IsUnit w) : IsTwoGood (a * w) := by
  obtain ⟨u, v, hu, hv, rfl⟩ := ha
  exact ⟨u * w, v * w, hu.mul hw, hv.mul hw, add_mul u v w⟩

theorem isTwoGood_unit_mul {a w : S} (ha : IsTwoGood a) (hw : IsUnit w) : IsTwoGood (w * a) := by
  obtain ⟨u, v, hu, hv, rfl⟩ := ha
  exact ⟨w * u, w * v, hw.mul hu, hw.mul hv, mul_add w u v⟩

end TwoGood

variable {R : Type*} [Ring R]

/-- Theorem 3.2, the key block: every `2 × 2` matrix `[[c, y], [0, 1]]` is 2-good, over any ring. -/
theorem upper_isTwoGood (c y : R) : IsTwoGood (!![c, y; 0, 1] : Matrix (Fin 2) (Fin 2) R) := by
  refine ⟨!![c - y, 1; -1, 0], !![y, y - 1; 1, 1], ?_, ?_, ?_⟩
  · refine ⟨⟨_, !![0, -1; 1, c - y], ?_, ?_⟩, rfl⟩ <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨⟨_, !![1, 1 - y; -1, y], ?_, ?_⟩, rfl⟩ <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_sub, sub_mul]
  · ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Theorem 3.2, the case `R₀ = 0`: the identity matrix is 2-good in `M₂(R)`, hence so is every
invertible matrix. -/
theorem one_isTwoGood : IsTwoGood (1 : Matrix (Fin 2) (Fin 2) R) := by
  have := upper_isTwoGood (1 : R) 0
  convert this using 1
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Theorem 3.2: if every non-trivial idempotent of `M₂(R)` is similar to `diag(1, 0)`, then a
matrix in `M₂(R)` is clear iff it is 2-good. -/
theorem isClear_iff_isTwoGood_M2
    (hR : ∀ E : Matrix (Fin 2) (Fin 2) R, IsIdempotentElem E → E ≠ 0 → E ≠ 1 →
      ∃ P Q : Matrix (Fin 2) (Fin 2) R, P * Q = 1 ∧ Q * P = 1 ∧ P * E * Q = !![1, 0; 0, 0])
    (A : Matrix (Fin 2) (Fin 2) R) : IsClear A ↔ IsTwoGood A := by
  constructor
  swap
  · rintro ⟨u, v, hu, hv, rfl⟩
    obtain ⟨w, rfl⟩ := hu
    exact ⟨w, v, ⟨↑w⁻¹, Units.isUnit _, by rw [Units.mul_inv, one_mul]⟩, hv, rfl⟩
  rintro ⟨R₀, V, hR₀, hV, rfl⟩
  by_cases hu : IsUnit R₀
  · exact ⟨R₀, V, hu, hV, rfl⟩
  by_cases h0 : R₀ = 0
  · subst h0
    rw [zero_add, ← one_mul V]
    exact isTwoGood_mul_unit one_isTwoGood hV
  obtain ⟨E, U, hE, hU, rfl⟩ := (isUnitRegular_iff_idem_mul_unit _).1 hR₀
  have hE0 : E ≠ 0 := by rintro rfl; exact h0 (zero_mul _)
  have hE1 : E ≠ 1 := by rintro rfl; exact hu (by rw [one_mul]; exact hU)
  obtain ⟨P, Q, hPQ, hQP, hP⟩ := hR E hE hE0 hE1
  obtain ⟨U', hU'⟩ := hU.exists_right_inv
  obtain ⟨V', hV'⟩ := hV.exists_right_inv
  have hU'' : U' * U = 1 := by
    obtain ⟨u, rfl⟩ := hU
    have : U' = ↑u⁻¹ := by
      calc U' = ↑u⁻¹ * (↑u * U') := by rw [Units.inv_mul_cancel_left]
        _ = ↑u⁻¹ := by rw [hU', mul_one]
    rw [this, Units.inv_mul]
  set D : Matrix (Fin 2) (Fin 2) R := !![1, 0; 0, 0] with hD
  set W : Matrix (Fin 2) (Fin 2) R := P * V * U' * Q with hWdef
  have hWu : IsUnit W := by
    have hPu : IsUnit P := ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩
    have hQu : IsUnit Q := ⟨⟨Q, P, hQP, hPQ⟩, rfl⟩
    have hU'u : IsUnit U' := ⟨⟨U', U, hU'', hU'⟩, rfl⟩
    exact ((hPu.mul hV).mul hU'u).mul hQu
  obtain ⟨Wi, hWi⟩ := hWu.exists_left_inv
  have hEP : E = Q * D * P := by
    rw [← hP]
    calc E = (Q * P) * E * (Q * P) := by rw [hQP, one_mul, mul_one]
      _ = Q * (P * E * Q) * P := by simp only [mul_assoc]
  have key : E * U + V = Q * ((D * Wi + 1) * W) * (P * U) := by
    have hW : (D * Wi + 1) * W = D + W := by
      rw [add_mul, mul_assoc, hWi, mul_one, one_mul]
    rw [hW, hEP, hWdef]
    calc Q * D * P * U + V = Q * D * P * U + Q * P * V * U' * (Q * P) * U := by
          rw [hQP, one_mul, mul_one, mul_assoc V U' U, hU'', mul_one]
      _ = Q * (D + P * V * U' * Q) * (P * U) := by
          simp only [mul_add, add_mul, mul_assoc]
  have hM : D * Wi + 1 = !![Wi 0 0 + 1, Wi 0 1; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hD, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  rw [key, hM]
  have hQu : IsUnit Q := ⟨⟨Q, P, hQP, hPQ⟩, rfl⟩
  have hPu : IsUnit P := ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩
  exact isTwoGood_mul_unit (isTwoGood_unit_mul (isTwoGood_mul_unit (upper_isTwoGood _ _)
    hWu) hQu) (hPu.mul hU)



section Peirce

variable {R : Type*} [Ring R]

/-- R-level data of a clear element of the corner `eRe`. -/
theorem corner_clear_data {e : R} (he : IsIdempotentElem e) (z : he.Corner) (h : IsClear z) :
    ∃ r u u' v v' : R, (e * r = r ∧ r * e = r) ∧ (e * u = u ∧ u * e = u) ∧
      (e * u' = u' ∧ u' * e = u') ∧ (e * v = v ∧ v * e = v) ∧ (e * v' = v' ∧ v' * e = v') ∧
      z.1 = r + u ∧ u * u' = e ∧ u' * u = e ∧ v * v' = e ∧ v' * v = e ∧ r * v * r = r := by
  obtain ⟨r, u, ⟨v, hv, hrv⟩, hu, hz⟩ := h
  obtain ⟨U, rfl⟩ := hu
  obtain ⟨V, rfl⟩ := hv
  have mem : ∀ w : he.Corner, e * w.1 = w.1 ∧ w.1 * e = w.1 :=
    fun w => (Subsemigroup.mem_corner_iff he).1 w.2
  refine ⟨r.1, (U : he.Corner).1, (↑U⁻¹ : he.Corner).1, (V : he.Corner).1, (↑V⁻¹ : he.Corner).1,
    mem _, mem _, mem _, mem _, mem _, congrArg Subtype.val hz, ?_, ?_, ?_, ?_, ?_⟩
  · exact congrArg Subtype.val U.mul_inv
  · exact congrArg Subtype.val U.inv_mul
  · exact congrArg Subtype.val V.mul_inv
  · exact congrArg Subtype.val V.inv_mul
  · exact congrArg Subtype.val hrv

/-- Theorem 4.1 (Peirce-Schur criterion): if `eIe` is a clear ideal of `eRe` and `fIf` is a clear
ideal of `fRf`, `f = 1 - e`, then `I` is a clear ideal of `R`. -/
theorem peirce_schur_arch {e : R} (he : IsIdempotentElem e) (I : TwoSidedIdeal R)
    (h1 : ∀ x ∈ I, IsClear (R := he.Corner) ⟨e * x * e, x, rfl⟩)
    (h2 : ∀ x ∈ I, IsClear (R := he.one_sub.Corner) ⟨(1 - e) * x * (1 - e), x, rfl⟩) :
    IsClearIdeal I := by
  intro x hx
  set f := 1 - e with hfdef
  have hf : IsIdempotentElem f := he.one_sub
  have hef : e * f = 0 := by rw [hfdef, mul_sub, mul_one, he.eq, sub_self]
  have hfe : f * e = 0 := by rw [hfdef, sub_mul, one_mul, he.eq, sub_self]
  have hsum : e + f = 1 := by rw [hfdef]; abel
  obtain ⟨r₁, u₁, u₁', v₁, v₁', ⟨hr₁l, hr₁r⟩, ⟨hu₁l, hu₁r⟩, ⟨hu₁'l, hu₁'r⟩, ⟨hv₁l, hv₁r⟩,
    ⟨hv₁'l, hv₁'r⟩, ha, hu₁u, hu₁u', hv₁v, hv₁v', hr₁v⟩ := corner_clear_data he _ (h1 x hx)
  -- the Schur complement lives in `fIf`
  set y := x - x * e * u₁' * e * x with hy
  have hyI : y ∈ I := by
    exact I.sub_mem hx (I.mul_mem_left _ _ hx)
  obtain ⟨r₂, u₂, u₂', v₂, v₂', ⟨hr₂l, hr₂r⟩, ⟨hu₂l, hu₂r⟩, ⟨hu₂'l, hu₂'r⟩, ⟨hv₂l, hv₂r⟩,
    ⟨hv₂'l, hv₂'r⟩, hd, hu₂u, hu₂u', hv₂v, hv₂v', hr₂v⟩ := corner_clear_data hf _ (h2 y hyI)
  simp only at ha hd
  -- orthogonality of the two corners
  have hz : ∀ p q : R, p * e = p → f * q = q → p * q = 0 := by
    intro p q hp hq
    calc p * q = p * e * (f * q) := by rw [hp, hq]
      _ = p * (e * f) * q := by noncomm_ring
      _ = 0 := by rw [hef, mul_zero, zero_mul]
  have hz' : ∀ p q : R, p * f = p → e * q = q → p * q = 0 := by
    intro p q hp hq
    calc p * q = p * f * (e * q) := by rw [hp, hq]
      _ = p * (f * e) * q := by noncomm_ring
      _ = 0 := by rw [hfe, mul_zero, zero_mul]
  have unit_of_sq : ∀ n : R, n * n = 0 → IsUnit (1 + n) := by
    intro n hn
    refine ⟨⟨1 + n, 1 - n, ?_, ?_⟩, rfl⟩
    · calc (1 + n) * (1 - n) = 1 - n * n := by noncomm_ring
        _ = 1 := by rw [hn, sub_zero]
    · calc (1 - n) * (1 + n) = 1 - n * n := by noncomm_ring
        _ = 1 := by rw [hn, sub_zero]
  set b := e * x * f with hb
  set c := f * x * e with hc
  have hbe : e * b = b := by rw [hb, ← mul_assoc, ← mul_assoc, he.eq]
  have hbf : b * f = b := by rw [hb, mul_assoc, hf.eq]
  have hce : c * e = c := by rw [hc, mul_assoc, he.eq]
  have hcf : f * c = c := by rw [hc, ← mul_assoc, ← mul_assoc, hf.eq]
  -- unit-regular part
  have hreg : IsUnitRegular (r₁ + r₂) := by
    refine ⟨v₁ + v₂, ⟨⟨v₁ + v₂, v₁' + v₂', ?_, ?_⟩, rfl⟩, ?_⟩
    · have h12 : v₁ * v₂' = 0 := hz _ _ hv₁r hv₂'l
      have h21 : v₂ * v₁' = 0 := hz' _ _ hv₂r hv₁'l
      calc (v₁ + v₂) * (v₁' + v₂') = v₁ * v₁' + v₁ * v₂' + v₂ * v₁' + v₂ * v₂' := by noncomm_ring
        _ = 1 := by rw [hv₁v, hv₂v, h12, h21, add_zero, add_zero, hsum]
    · have h12 : v₁' * v₂ = 0 := hz _ _ hv₁'r hv₂l
      have h21 : v₂' * v₁ = 0 := hz' _ _ hv₂'r hv₁l
      calc (v₁' + v₂') * (v₁ + v₂) = v₁' * v₁ + v₁' * v₂ + v₂' * v₁ + v₂' * v₂ := by noncomm_ring
        _ = 1 := by rw [hv₁v', hv₂v', h12, h21, add_zero, add_zero, hsum]
    · have a1 : v₁ * r₂ = 0 := hz _ _ hv₁r hr₂l
      have a2 : v₂ * r₁ = 0 := hz' _ _ hv₂r hr₁l
      have a3 : r₁ * v₂ = 0 := hz _ _ hr₁r hv₂l
      have a4 : r₂ * v₁ = 0 := hz' _ _ hr₂r hv₁l
      calc (r₁ + r₂) * (v₁ + v₂) * (r₁ + r₂)
          = r₁ * v₁ * r₁ + r₁ * (v₁ * r₂) + (r₁ * v₂) * r₁ + (r₁ * v₂) * r₂
            + (r₂ * v₁) * r₁ + (r₂ * v₁) * r₂ + r₂ * (v₂ * r₁) + r₂ * v₂ * r₂ := by noncomm_ring
        _ = r₁ + r₂ := by
          rw [a1, a2, a3, a4, hr₁v, hr₂v]; simp
  -- unit part, factored as in the paper
  have hfac : (1 + c * u₁') * (u₁ + u₂) * (1 + u₁' * b) = u₁ + u₂ + b + c + c * u₁' * b := by
    have k1 : u₂ * u₁' = 0 := hz' _ _ hu₂r hu₁'l
    have k2 : u₁' * u₂ = 0 := hz _ _ hu₁'r hu₂l
    calc (1 + c * u₁') * (u₁ + u₂) * (1 + u₁' * b)
        = u₁ + u₂ + (u₁ * u₁') * b + (u₂ * u₁') * b + c * (u₁' * u₁) + c * (u₁' * u₂)
          + c * (u₁' * u₁) * (u₁' * b) + c * (u₁' * u₂) * (u₁' * b) := by noncomm_ring
      _ = u₁ + u₂ + e * b + c * e + c * e * (u₁' * b) := by rw [hu₁u, hu₁u', k1, k2]; simp
      _ = u₁ + u₂ + b + c + c * u₁' * b := by
          rw [hbe, hce, mul_assoc c u₁' b]
  have hU : IsUnit ((1 + c * u₁') * (u₁ + u₂) * (1 + u₁' * b)) := by
    refine ((unit_of_sq _ ?_).mul ?_).mul (unit_of_sq _ ?_)
    · have : u₁' * c = 0 := hz _ _ hu₁'r hcf
      calc c * u₁' * (c * u₁') = c * (u₁' * c) * u₁' := by noncomm_ring
        _ = 0 := by rw [this, mul_zero, zero_mul]
    · have h12 : u₁ * u₂' = 0 := hz _ _ hu₁r hu₂'l
      have h21 : u₂ * u₁' = 0 := hz' _ _ hu₂r hu₁'l
      have h12' : u₁' * u₂ = 0 := hz _ _ hu₁'r hu₂l
      have h21' : u₂' * u₁ = 0 := hz' _ _ hu₂'r hu₁l
      refine ⟨⟨u₁ + u₂, u₁' + u₂', ?_, ?_⟩, rfl⟩
      · calc (u₁ + u₂) * (u₁' + u₂') = u₁ * u₁' + u₁ * u₂' + u₂ * u₁' + u₂ * u₂' := by
              noncomm_ring
          _ = 1 := by rw [hu₁u, hu₂u, h12, h21, add_zero, add_zero, hsum]
      · calc (u₁' + u₂') * (u₁ + u₂) = u₁' * u₁ + u₁' * u₂ + u₂' * u₁ + u₂' * u₂ := by
              noncomm_ring
          _ = 1 := by rw [hu₁u', hu₂u', h12', h21', add_zero, add_zero, hsum]
    · have : b * u₁' = 0 := hz' _ _ hbf hu₁'l
      calc u₁' * b * (u₁' * b) = u₁' * (b * u₁') * b := by noncomm_ring
        _ = 0 := by rw [this, mul_zero, zero_mul]
  -- assemble
  have hx4 : x = e * x * e + b + c + f * x * f := by
    calc x = (e + f) * x * (e + f) := by rw [hsum, one_mul, mul_one]
      _ = e * x * e + b + c + f * x * f := by rw [hb, hc]; noncomm_ring
  have hfyf : f * y * f = f * x * f - c * u₁' * b := by
    rw [hy, hb, hc]; noncomm_ring
  refine ⟨r₁ + r₂, x - (r₁ + r₂), hreg, ?_, by abel⟩
  have : x - (r₁ + r₂) = (1 + c * u₁') * (u₁ + u₂) * (1 + u₁' * b) := by
    rw [hfac]
    have hd' : f * x * f = r₂ + u₂ + c * u₁' * b := by rw [← hd, hfyf]; abel
    rw [hx4, ha, hd']
    abel
  rw [this]
  exact hU

end Peirce

end Romaniv2026ClearRings



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Romaniv2026ClearRings in
theorem solution {R : Type} [Ring R] {e : R} (he : IsIdempotentElem e) (I : TwoSidedIdeal R)
    (h1 : ∀ x ∈ I, IsClear (R := he.Corner) ⟨e * x * e, x, rfl⟩)
    (h2 : ∀ x ∈ I, IsClear (R := he.one_sub.Corner) ⟨(1 - e) * x * (1 - e), x, rfl⟩) :
    IsClearIdeal I := by
  exact Romaniv2026ClearRings.peirce_schur_arch he I h1 h2
