-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P82.syllable_identities_and_basis
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T14:34:24.800402+00:00
-- url     : https://prove2.me/submissions/44ab6c52-01bc-46b0-81c8-eba17b34a93b

import Definitions.hex_26.hex_8e.Def_QAlgorithms_Papers_Independent_Intakenext100_P82

noncomputable section

open QAlgorithms.Papers.Independent.Intakenext100.P82

namespace BsSyl

lemma sameGate_refl (U : Matrix Bool Bool ℂ) : SameGate U U := ⟨1, by simp, by simp⟩

lemma sameGate_symm {U V : Matrix Bool Bool ℂ} (h : SameGate U V) : SameGate V U := by
  obtain ⟨z, hz, rfl⟩ := h
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  exact ⟨z⁻¹, by simp [hz], by rw [smul_smul, inv_mul_cancel₀ hz0, one_smul]⟩

lemma sameGate_trans {U V W : Matrix Bool Bool ℂ} (h1 : SameGate U V) (h2 : SameGate V W) :
    SameGate U W := by
  obtain ⟨z, hz, rfl⟩ := h1
  obtain ⟨z', hz', rfl⟩ := h2
  exact ⟨z * z', by simp [hz, hz'], by rw [smul_smul]⟩

lemma sameGate_mul {U V U' V' : Matrix Bool Bool ℂ} (h1 : SameGate U V) (h2 : SameGate U' V') :
    SameGate (U * U') (V * V') := by
  obtain ⟨z, hz, rfl⟩ := h1
  obtain ⟨z', hz', rfl⟩ := h2
  exact ⟨z * z', by simp [hz, hz'], by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]⟩

lemma omega_eq : Complex.exp (Complex.I * Real.pi / 4) =
    (1 + Complex.I) * ((Real.sqrt 2)⁻¹ : ℂ) := by
  have h : Complex.I * Real.pi / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num)).ne'
  have h3 : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)
  push_cast
  field_simp
  linear_combination (1 + Complex.I) * h3

lemma s_sq : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
  have h3 : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [← mul_inv, h3]; norm_num

local notation "ss" => ((Real.sqrt 2)⁻¹ : ℂ)

lemma TH_eq : syllableMatrix .th = Matrix.of fun a b =>
    if a then (if b then -(1 + Complex.I) * ss * ss else (1 + Complex.I) * ss * ss)
    else ss := by
  ext a b; cases a <;> cases b <;>
    simp [syllableMatrix, QAlgorithms.gateT, QAlgorithms.hadamard, omega_eq] <;> ring

lemma SH_eq : syllableMatrix .sh = Matrix.of fun a b =>
    if a then (if b then -Complex.I * ss else Complex.I * ss) else ss := by
  ext a b; cases a <;> cases b <;>
    simp [syllableMatrix, QAlgorithms.phaseS, QAlgorithms.hadamard]


lemma omega_norm : ‖Complex.exp (Complex.I * Real.pi / 4)‖ = 1 := by
  have h : Complex.I * Real.pi / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma omega_bar_norm : ‖(1 - Complex.I) * ss‖ = 1 := by
  have : (1 - Complex.I) * ss = star (Complex.exp (Complex.I * Real.pi / 4)) := by
    rw [omega_eq]; simp [Complex.conj_ofReal]; ring
  rw [this, norm_star, omega_norm]

lemma omega_norm' : ‖(1 + Complex.I) * ss‖ = 1 := by
  rw [← omega_eq, omega_norm]

lemma s_pow (n : ℕ) : ss ^ (n + 2) = ss ^ n / 2 := by
  rw [pow_add, sq, s_sq]; ring

lemma I_pow (n : ℕ) : Complex.I ^ (n + 2) = - Complex.I ^ n := by
  rw [pow_add, Complex.I_sq]; ring

lemma s2 : ss ^ 2 = 1 / 2 := by rw [sq, s_sq]
lemma s3 : ss ^ 3 = ss / 2 := by rw [show ss ^ 3 = ss * ss ^ 2 by ring, s2]; ring
lemma s4 : ss ^ 4 = 1 / 4 := by rw [show ss ^ 4 = ss ^ 2 * ss ^ 2 by ring, s2]; ring
lemma s5 : ss ^ 5 = ss / 4 := by rw [show ss ^ 5 = ss ^ 3 * ss ^ 2 by ring, s3, s2]; ring
lemma s6 : ss ^ 6 = 1 / 8 := by rw [show ss ^ 6 = ss ^ 4 * ss ^ 2 by ring, s4, s2]; ring
lemma s7 : ss ^ 7 = ss / 8 := by rw [show ss ^ 7 = ss ^ 5 * ss ^ 2 by ring, s5, s2]; ring
lemma s8 : ss ^ 8 = 1 / 16 := by rw [show ss ^ 8 = ss ^ 6 * ss ^ 2 by ring, s6, s2]; ring
lemma s9 : ss ^ 9 = ss / 16 := by rw [show ss ^ 9 = ss ^ 7 * ss ^ 2 by ring, s7, s2]; ring
lemma s10 : ss ^ 10 = 1 / 32 := by rw [show ss ^ 10 = ss ^ 8 * ss ^ 2 by ring, s8, s2]; ring
lemma s11 : ss ^ 11 = ss / 32 := by rw [show ss ^ 11 = ss ^ 9 * ss ^ 2 by ring, s9, s2]; ring
lemma s12 : ss ^ 12 = 1 / 64 := by rw [show ss ^ 12 = ss ^ 10 * ss ^ 2 by ring, s10, s2]; ring
lemma s13 : ss ^ 13 = ss / 64 := by rw [show ss ^ 13 = ss ^ 11 * ss ^ 2 by ring, s11, s2]; ring
lemma s14 : ss ^ 14 = 1 / 128 := by rw [show ss ^ 14 = ss ^ 12 * ss ^ 2 by ring, s12, s2]; ring
lemma s15 : ss ^ 15 = ss / 128 := by rw [show ss ^ 15 = ss ^ 13 * ss ^ 2 by ring, s13, s2]; ring
lemma i2 : Complex.I ^ 2 = -1 := Complex.I_sq
lemma i3 : Complex.I ^ 3 = -Complex.I := by rw [show Complex.I ^ 3 = Complex.I * Complex.I ^ 2 by ring, i2]; ring
lemma i4 : Complex.I ^ 4 = 1 := by rw [show Complex.I ^ 4 = Complex.I ^ 2 * Complex.I ^ 2 by ring, i2]; ring
lemma i5 : Complex.I ^ 5 = Complex.I := by rw [show Complex.I ^ 5 = Complex.I ^ 3 * Complex.I ^ 2 by ring, i3, i2]; ring
lemma i6 : Complex.I ^ 6 = -1 := by rw [show Complex.I ^ 6 = Complex.I ^ 4 * Complex.I ^ 2 by ring, i4, i2]; ring
lemma i7 : Complex.I ^ 7 = -Complex.I := by rw [show Complex.I ^ 7 = Complex.I ^ 5 * Complex.I ^ 2 by ring, i5, i2]; ring
lemma i8 : Complex.I ^ 8 = 1 := by rw [show Complex.I ^ 8 = Complex.I ^ 6 * Complex.I ^ 2 by ring, i6, i2]; ring


lemma id_H : SameGate QAlgorithms.hadamard
    (syllableMatrix .th * syllableMatrix .sh ^ 2 * syllableMatrix .th) := by
  refine ⟨(1 - Complex.I) * ss, omega_bar_norm, ?_⟩
  rw [TH_eq, SH_eq]
  ext a b; cases a <;> cases b <;>
    simp [QAlgorithms.hadamard, Matrix.mul_apply, pow_succ]
  all_goals (ring_nf; simp only [s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, i2, i3, i4, i5, i6, i7, i8]; ring_nf; try simp)


lemma id_T : SameGate QAlgorithms.gateT
    (syllableMatrix .th ^ 2 * syllableMatrix .sh ^ 2 * syllableMatrix .th) := by
  refine ⟨(1 - Complex.I) * ss, omega_bar_norm, ?_⟩
  rw [TH_eq, SH_eq]
  ext a b; cases a <;> cases b <;>
    simp [QAlgorithms.gateT, omega_eq, Matrix.mul_apply, pow_succ]
  all_goals first | (simp; done) | (ring_nf; simp only [s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, i2, i3, i4, i5, i6, i7, i8]; ring_nf; try simp)

lemma id_S3 : SameGate (syllableMatrix .sh ^ 3) 1 := by
  refine ⟨(1 + Complex.I) * ss, omega_norm', ?_⟩
  rw [SH_eq]
  ext a b; cases a <;> cases b <;>
    simp [Matrix.mul_apply, pow_succ]
  all_goals (ring_nf; simp only [s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, i2, i3, i4, i5, i6, i7, i8]; ring_nf; try simp)

lemma not_id (k : ℕ) (hk : 0 < k) (hk3 : k < 3) : ¬ SameGate (syllableMatrix .sh ^ k) 1 := by
  rintro ⟨z, -, h⟩
  have h01 := congrFun (congrFun h false) true
  have hs : ss ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    exact inv_ne_zero (by exact_mod_cast this.ne')
  rw [SH_eq] at h01
  interval_cases k
  · simp at h01
  · simp [Matrix.mul_apply, pow_succ] at h01
    have : ss * ss * (1 - Complex.I) = 0 := by linear_combination h01
    rcases mul_eq_zero.1 this with h | h
    · exact hs (by simp at h)
    · have := congrArg Complex.re h; simp at this


def toSyl : BsHTLetter → List Syllable
  | .h => [.th, .sh, .sh, .th]
  | .t => [.th, .th, .sh, .sh, .th]

def toHT : Syllable → List BsHTLetter
  | .th => [.t, .h]
  | .sh => [.t, .t, .h]

lemma syllableValue_append (u v : List Syllable) :
    syllableValue (u ++ v) = syllableValue u * syllableValue v := by
  simp [syllableValue]

lemma htValue_append (u v : List BsHTLetter) :
    htValue (u ++ v) = htValue u * htValue v := by
  simp [htValue]

lemma letter_toSyl (a : BsHTLetter) :
    SameGate (htValue [a]) (syllableValue (toSyl a)) := by
  cases a
  · have := id_H
    simpa [htValue, syllableValue, toSyl, pow_succ, mul_assoc] using this
  · have := id_T
    simpa [htValue, syllableValue, toSyl, pow_succ, mul_assoc] using this

lemma T_sq : QAlgorithms.gateT * QAlgorithms.gateT = QAlgorithms.phaseS := by
  have h : Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4) =
      Complex.I := by
    rw [← Complex.exp_add, show Complex.I * Real.pi / 4 + Complex.I * Real.pi / 4 =
      (Real.pi / 2 : ℝ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ext a b; cases a <;> cases b <;>
    simp [QAlgorithms.gateT, QAlgorithms.phaseS, h]

lemma syl_toHT (a : Syllable) : htValue (toHT a) = syllableValue [a] := by
  cases a
  · simp [htValue, syllableValue, toHT, syllableMatrix]
  · simp [htValue, syllableValue, toHT, syllableMatrix, ← mul_assoc, T_sq]

lemma ht_to_syl (w : List BsHTLetter) :
    SameGate (htValue w) (syllableValue (w.flatMap toSyl)) := by
  induction w with
  | nil => exact sameGate_refl _
  | cons a w ih =>
    rw [List.flatMap_cons, syllableValue_append, show a :: w = [a] ++ w from rfl, htValue_append]
    exact sameGate_mul (letter_toSyl a) ih

lemma syl_to_ht (w : List Syllable) : htValue (w.flatMap toHT) = syllableValue w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.flatMap_cons, htValue_append, ih, syl_toHT, ← syllableValue_append]
    rfl

end BsSyl

theorem solution :
    SameGate QAlgorithms.hadamard
      (syllableMatrix .th * syllableMatrix .sh ^ 2 * syllableMatrix .th) ∧
    SameGate QAlgorithms.gateT
      (syllableMatrix .th ^ 2 * syllableMatrix .sh ^ 2 * syllableMatrix .th) ∧
    SameGate (syllableMatrix .sh ^ 3) 1 ∧
    (∀ k : ℕ, 0 < k → k < 3 → ¬ SameGate (syllableMatrix .sh ^ k) 1) ∧
    (∀ U : Matrix Bool Bool ℂ,
      (∃ w : List BsHTLetter, SameGate U (htValue w)) ↔
      (∃ w : List Syllable, SameGate U (syllableValue w))) := by
  refine ⟨BsSyl.id_H, BsSyl.id_T, BsSyl.id_S3, BsSyl.not_id, fun U => ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw⟩
    exact ⟨w.flatMap BsSyl.toSyl, BsSyl.sameGate_trans hw (BsSyl.ht_to_syl w)⟩
  · rintro ⟨w, hw⟩
    exact ⟨w.flatMap BsSyl.toHT, by rw [BsSyl.syl_to_ht]; exact hw⟩
