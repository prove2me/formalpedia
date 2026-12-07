-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P39.selfInverse_oneQubit
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T14:18:16.884563+00:00
-- url     : https://prove2.me/submissions/5ab2d36c-78ff-4975-be54-11420da0e2a4

import Definitions.hex_2f.hex_f8.Def_QAlgorithms_Papers_Independent_Intakethird100_P39

open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P39

lemma p39_det_bool (U : Matrix Bool Bool ℂ) :
    U.det = U false false * U true true - U false true * U true false := by
  rw [← Matrix.det_reindex_self finTwoEquiv.symm U, Matrix.det_fin_two]
  simp [finTwoEquiv]

lemma p39_entries (U : Matrix Bool Bool ℂ) (h : U ^ 2 = 1) :
    U false false * U false false + U false true * U true false = 1 ∧
    U false false * U false true + U false true * U true true = 0 ∧
    U true false * U false false + U true true * U true false = 0 ∧
    U true false * U false true + U true true * U true true = 1 := by
  have e := fun i j => congrFun (congrFun h i) j
  simp [sq, Matrix.mul_apply] at e
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := e
  exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3,
    by linear_combination h4⟩

lemma p39_conj (U : Matrix Bool Bool ℂ) (r x y : ℝ) (h : r ^ 2 + x ^ 2 + y ^ 2 = 1)
    (hff : U false false = r) (hft : U false true = ⟨x, y⟩)
    (htf : U true false = ⟨x, -y⟩) (htt : U true true = -r) :
    ∃ V : Matrix Bool Bool ℂ,
      V ∈ Matrix.specialUnitaryGroup Bool ℂ ∧ U = V * pauliX * star V := by
  by_cases hx : x = -1
  · have hr : r = 0 := by nlinarith
    have hy : y = 0 := by nlinarith
    refine ⟨Matrix.diagonal fun i => bif i then -Complex.I else Complex.I, ?_, ?_⟩
    · rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, p39_det_bool]
      refine ⟨?_, ?_⟩
      · ext i j; cases i <;> cases j <;> simp [Matrix.mul_apply]
      · simp
    · ext i j; cases i <;> cases j <;>
        simp [Matrix.mul_apply, pauliX, hff, hft, htf, htt, hr, hx, hy] <;>
        apply Complex.ext <;> simp
  · have hpos : 0 < 2 + 2 * x := by
      have : x ≠ -1 := hx
      have : -1 ≤ x := by nlinarith
      rcases this.lt_or_eq with h' | h'
      · linarith
      · exact absurd h'.symm hx
    set k : ℝ := (Real.sqrt (2 + 2 * x))⁻¹ with hkdef
    have hk : k ^ 2 * (2 + 2 * x) = 1 := by
      rw [hkdef, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    have hk1 : k ^ 2 * (r ^ 2 + x ^ 2 + y ^ 2) = k ^ 2 := by rw [h]; ring
    have hk2 : x * (k ^ 2 * (2 + 2 * x)) = x := by rw [hk]; ring
    have hk3 : y * (k ^ 2 * (2 + 2 * x)) = y := by rw [hk]; ring
    have hk4 : r * (k ^ 2 * (2 + 2 * x)) = r := by rw [hk]; ring
    have hk5 := hk
    refine ⟨Matrix.of fun i j => bif i then (bif j then ⟨k * (1 + x), -(k * y)⟩ else ⟨-(k * r), 0⟩)
      else (bif j then ⟨k * r, 0⟩ else ⟨k * (1 + x), k * y⟩), ?_, ?_⟩
    · rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, p39_det_bool]
      refine ⟨?_, ?_⟩
      · ext i j; cases i <;> cases j <;> simp [Matrix.mul_apply] <;> apply Complex.ext <;>
          simp <;> first | ring1 | linarith [hk1, hk2, hk3, hk4, hk5]
      · apply Complex.ext <;> simp <;> first | ring1 | linarith [hk1, hk2, hk3, hk4, hk5]
    · ext i j; cases i <;> cases j <;>
        simp [Matrix.mul_apply, pauliX, hff, hft, htf, htt] <;>
        apply Complex.ext <;> simp <;> first | ring1 | linarith [hk1, hk2, hk3, hk4, hk5]

theorem solution :
    (∀ U : Matrix Bool Bool ℂ, U ∈ Matrix.specialUnitaryGroup Bool ℂ →
      U ^ 2 = 1 → U = 1 ∨ U = -1) ∧
    (∀ U : Matrix Bool Bool ℂ, U ∈ Matrix.unitaryGroup Bool ℂ →
      U ∉ Matrix.specialUnitaryGroup Bool ℂ → U ^ 2 = 1 →
      Matrix.det U = -1 ∧ ∃ V : Matrix Bool Bool ℂ,
        V ∈ Matrix.specialUnitaryGroup Bool ℂ ∧ U = V * pauliX * star V) := by
  refine ⟨fun U hU h2 => ?_, fun U hU hS h2 => ?_⟩
  · obtain ⟨e1, e2, e3, e4⟩ := p39_entries U h2
    have hd := (Matrix.mem_specialUnitaryGroup_iff.mp hU).2
    rw [p39_det_bool] at hd
    set a := U false false; set b := U false true; set c := U true false; set d := U true true
    have ht : a * (a + d) = 2 := by linear_combination e1 + hd
    have ht0 : a + d ≠ 0 := by intro h0; rw [h0] at ht; norm_num at ht
    have hb : b = 0 := by
      have : b * (a + d) = 0 := by linear_combination e2
      simpa [ht0] using this
    have hc : c = 0 := by
      have : c * (a + d) = 0 := by linear_combination e3
      simpa [ht0] using this
    have ha2 : a ^ 2 = 1 := by rw [hc] at e1; linear_combination e1
    have hda : d = a := by
      rw [hb, hc] at hd
      linear_combination (-d) * ha2 + a * hd
    have : (a - 1) * (a + 1) = 0 := by linear_combination ha2
    rcases mul_eq_zero.mp this with h | h
    · have ha : U false false = 1 := by linear_combination h
      have hd' : U true true = 1 := by rw [show U true true = d from rfl, hda]; exact ha
      have hb' : U false true = 0 := hb
      have hc' : U true false = 0 := hc
      left; ext i j; cases i <;> cases j <;> simp [ha, hd', hb', hc']
    · have ha : U false false = -1 := by linear_combination h
      have hd' : U true true = -1 := by rw [show U true true = d from rfl, hda]; exact ha
      have hb' : U false true = 0 := hb
      have hc' : U true false = 0 := hc
      right; ext i j; cases i <;> cases j <;> simp [ha, hd', hb', hc']
  · have hsq : U.det ^ 2 = 1 := by rw [← Matrix.det_pow, h2, Matrix.det_one]
    have hne : U.det ≠ 1 := fun h => hS (Matrix.mem_specialUnitaryGroup_iff.mpr ⟨hU, h⟩)
    have hdet : U.det = -1 := by
      have : (U.det - 1) * (U.det + 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (by linear_combination h) hne
      · linear_combination h
    refine ⟨hdet, ?_⟩
    have hstar : star U = U := by
      have h1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
      calc star U = star U * (U * U) := by rw [← sq, h2, mul_one]
        _ = U := by rw [← mul_assoc, h1, one_mul]
    have s := fun i j => congrFun (congrFun hstar i) j
    simp only [Matrix.star_apply] at s
    obtain ⟨e1, e2, e3, e4⟩ := p39_entries U h2
    have hd := hdet
    rw [p39_det_bool] at hd
    have hda : U true true = -U false false := by
      by_contra hne'
      have ht0 : U false false + U true true ≠ 0 := fun h0 => hne' (by linear_combination h0)
      have ha : U false false = 0 := by
        have : U false false * (U false false + U true true) = 0 := by linear_combination e1 + hd
        simpa [ht0] using this
      have hb : U false true = 0 := by
        have : U false true * (U false false + U true true) = 0 := by linear_combination e2
        simpa [ht0] using this
      have hdd : U true true = 0 := by
        have : U true true * (U false false + U true true) = 0 := by linear_combination e4 + hd
        simpa [ht0] using this
      rw [ha, hb, hdd] at hd; norm_num at hd
    have hra : U false false = ((U false false).re : ℂ) := by
      have := s false false
      apply Complex.ext <;> simp
      have := congrArg Complex.im this; simp at this; linarith
    have hc : U true false = ⟨(U false true).re, -(U false true).im⟩ := by
      rw [← s true false]; apply Complex.ext <;> simp
    have hb : U false true = ⟨(U false true).re, (U false true).im⟩ := rfl
    apply p39_conj U (U false false).re (U false true).re (U false true).im _ hra hb hc
      (by rw [hda, ← hra])
    have e1' := e1
    rw [hra, hc] at e1'
    have := congrArg Complex.re e1'
    simp at this
    nlinarith [this]
