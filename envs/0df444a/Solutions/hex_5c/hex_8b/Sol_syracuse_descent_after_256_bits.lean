-- Prove2me | solution 1 for syracuse_descent_after_256_bits
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T18:47:05.135279+00:00
-- url     : https://prove2.me/submissions/5944a59f-2af4-48c6-bffe-5afe415cb9e2

import Definitions.hex_b6.hex_ea.Def_syracuseAffineCertificate
import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

open Nat

/-- Check a sequence of powers of two that divide the affine Syracuse numerators.
The intermediate quotients must be odd for every parameter. The last quotient only
needs to be below the starting value, since removing more factors of two helps. -/
private def checkDescent (startSlope startOffset : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => false
  | exponent :: rest, slope, offset =>
    let power := 2 ^ exponent
    let nextSlope := 3 * slope / power
    let nextOffset := (3 * offset + 1) / power
    decide (power * nextSlope = 3 * slope ∧ power * nextOffset = 3 * offset + 1) &&
      match rest with
      | [] => decide (nextSlope ≤ startSlope ∧ nextOffset < startOffset)
      | _ :: _ =>
        decide (nextSlope % 2 = 0 ∧ nextOffset % 2 = 1) &&
          checkDescent startSlope startOffset rest nextSlope nextOffset

private theorem checkDescent_sound (startSlope startOffset q : ℕ) (exponents : List ℕ)
    (slope offset : ℕ) (checked : checkDescent startSlope startOffset exponents slope offset = true) :
    syracuseStep^[exponents.length] (slope * q + offset) < startSlope * q + startOffset := by
  induction exponents generalizing slope offset with
  | nil => simp [checkDescent] at checked
  | cons exponent rest ih =>
    let nextSlope := 3 * slope / 2 ^ exponent
    let nextOffset := (3 * offset + 1) / 2 ^ exponent
    simp only [checkDescent, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨hs, ho⟩, checked⟩ := checked
    have numerator : 3 * (slope * q + offset) + 1 = 2 ^ exponent * (nextSlope * q + nextOffset) := by
      calc
        _ = (3 * slope) * q + (3 * offset + 1) := by ring
        _ = _ := by rw [← hs, ← ho]; ring
    have step : syracuseStep (slope * q + offset) = ordCompl[2] (nextSlope * q + nextOffset) := by
      rw [syracuseStep, numerator, Nat.ordCompl_self_pow_mul _ _ Nat.prime_two]
    cases rest with
    | nil =>
      change decide (nextSlope ≤ startSlope ∧ nextOffset < startOffset) = true at checked
      rw [decide_eq_true_eq] at checked
      rw [List.length_cons, List.length_nil, Function.iterate_one, step]
      exact (Nat.ordCompl_le _ _).trans_lt
        (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ checked.1) checked.2)
    | cons next tail =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
      have notEven : ¬ 2 ∣ nextSlope * q + nextOffset := by
        rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, checked.1.1, checked.1.2]
        simp
      rw [List.length_cons, Function.iterate_succ_apply, step,
        (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).2 (.inr notEven)]
      exact ih nextSlope nextOffset checked.2

/-- Propose exponents using the representative and the number of available bits.
`checkDescent` checks the resulting exponents against the entire progression. -/
private def exponentCandidates : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | steps + 1, remainingBits, offset =>
    let numerator := 3 * offset + 1
    let exponent := (numerator.gcd (2 ^ remainingBits)).log2
    exponent :: exponentCandidates steps (remainingBits - exponent) (numerator / 2 ^ exponent)


/-- Each row records the exponent of the modulus, the residue, and the number of
Syracuse steps that give strict descent for every member of that progression. -/
private def syracuseDescentAfter256Classes : List (ℕ × ℕ × ℕ) := [
  (257, 191648795, 162), (257, 198785275, 162), (257, 234276859, 162),
  (257, 915057051, 162), (257, 953132827, 162), (257, 1262837275, 162),
  (257, 1825729787, 162), (257, 1842460443, 162), (257, 2081097499, 162),
  (259, 838316283, 163), (259, 1342883611, 163), (259, 1863221851, 163),
  (260, 246666523, 164), (260, 527881499, 164), (260, 805914395, 164),
  (260, 847229179, 164), (260, 901618971, 164), (260, 1074864155, 164),
  (260, 1849864443, 164), (262, 573489307, 165), (262, 573518619, 165),
  (262, 913720347, 165), (262, 1081913947, 165), (262, 1890844443, 165),
  (264, 251159387, 166), (264, 520002331, 166), (264, 753092603, 166),
  (265, 140394587, 167), (265, 219259131, 167), (265, 479876379, 167),
  (265, 490362651, 167), (265, 1627612955, 167), (265, 1925157115, 167),
  (267, 881327899, 168), (268, 412110619, 169), (268, 636771867, 169),
  (268, 1028372571, 169), (268, 1065929883, 169), (268, 1311435803, 169),
  (268, 1438845723, 169), (268, 1806501147, 169), (270, 391579419, 170),
  (270, 1225293083, 170), (272, 241415963, 171), (272, 261678363, 171),
  (272, 1324815003, 171), (272, 1437996827, 171), (272, 1481369691, 171),
  (273, 193618011, 172), (273, 2011267355, 172), (275, 287206651, 173),
  (276, 670837851, 174), (276, 852146267, 174), (276, 1816609371, 174),
  (276, 1858574427, 174), (278, 1088854811, 175), (278, 1649395483, 175),
  (279, 550208667, 176), (279, 1637817115, 176), (279, 1638570779, 176),
  (279, 1773083419, 176), (279, 1795760155, 176), (281, 183238907, 177),
  (281, 551313435, 177), (281, 581934107, 177), (281, 1009951131, 177),
  (281, 1534127387, 177), (281, 1657929499, 177), (283, 1455837435, 178),
  (286, 20132507, 180), (286, 1080727643, 180), (286, 1818225051, 180),
  (287, 647336603, 181), (289, 401306907, 182), (289, 1799475035, 182),
  (291, 1809368347, 183), (291, 1996118811, 183), (292, 640431195, 184),
  (292, 1136874779, 184), (294, 272473947, 185), (294, 1218245915, 185),
  (294, 1608327419, 185), (295, 1009639195, 186), (297, 841058075, 187),
  (297, 1012039419, 187), (297, 1707352859, 187), (300, 1734541595, 189),
  (303, 1657249627, 191), (306, 1473110779, 193), (308, 56924955, 194),
  (314, 383606875, 198), (319, 1809212059, 201), (324, 293824283, 204),
  (325, 1309431803, 205), (329, 348236187, 207), (333, 367853339, 210),
  (335, 1467707995, 211), (338, 217987163, 213), (346, 1802411547, 218),
  (348, 661398811, 219), (356, 1232261787, 224), (360, 2115185915, 227)
]

private def checkRow (row : ℕ × ℕ × ℕ) : Bool :=
  let (bits, residue, steps) := row
  decide (256 ≤ bits ∧ residue < 2 ^ 256 ∧ residue % 32 = 27) &&
    (!syracuseAffineCertificate 256 residue &&
      checkDescent (2 ^ bits) residue (exponentCandidates steps bits residue) (2 ^ bits) residue)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 512 in
private theorem allRowsChecked : syracuseDescentAfter256Classes.all checkRow = true := by
  decide

private theorem exponentCandidates_length (steps bits residue : ℕ) :
    (exponentCandidates steps bits residue).length = steps := by
  induction steps generalizing bits residue with
  | zero => rfl
  | succ steps ih => simp [exponentCandidates, ih]

/-- All certified progressions are in the 27 mod 32 branch. Each member is
rejected by the existing 256-bit certificate and still has strict descent. -/
private theorem descentForCheckedClass (n bits residue steps : ℕ)
    (row : (bits, residue, steps) ∈ syracuseDescentAfter256Classes)
    (hmod : n % 2 ^ bits = residue) :
    n % 32 = 27 ∧ syracuseAffineCertificate 256 (n % 2 ^ 256) = false ∧
      syracuseStep^[steps] n < n := by
  have checked := List.all_eq_true.mp allRowsChecked _ row
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at checked
  obtain ⟨⟨hbits, hsmall, hclass⟩, hrejected, hdescent⟩ := checked
  have h256 : n % 2 ^ 256 = residue := by
    calc
      _ = (n % 2 ^ bits) % 2 ^ 256 :=
        (Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow 2 hbits)).symm
      _ = residue := by rw [hmod, Nat.mod_eq_of_lt hsmall]
  have h32dvd : 32 ∣ 2 ^ bits := by
    change 2 ^ 5 ∣ 2 ^ bits
    exact Nat.pow_dvd_pow 2 (by omega)
  have h32 : n % 32 = 27 := by
    rw [← Nat.mod_mod_of_dvd n h32dvd, hmod, hclass]
  have hvalue : 2 ^ bits * (n / 2 ^ bits) + residue = n := by
    rw [← hmod, Nat.add_comm, Nat.mod_add_div]
  have descent := checkDescent_sound (2 ^ bits) residue (n / 2 ^ bits)
    (exponentCandidates steps bits residue) (2 ^ bits) residue hdescent
  rw [exponentCandidates_length, hvalue] at descent
  exact ⟨h32, h256 ▸ hrejected, descent⟩

set_option maxRecDepth 16384 in
theorem solution (n bits residue steps : ℕ)
    (row : (bits, residue, steps) ∈ ([
  (257, 191648795, 162), (257, 198785275, 162), (257, 234276859, 162),
  (257, 915057051, 162), (257, 953132827, 162), (257, 1262837275, 162),
  (257, 1825729787, 162), (257, 1842460443, 162), (257, 2081097499, 162),
  (259, 838316283, 163), (259, 1342883611, 163), (259, 1863221851, 163),
  (260, 246666523, 164), (260, 527881499, 164), (260, 805914395, 164),
  (260, 847229179, 164), (260, 901618971, 164), (260, 1074864155, 164),
  (260, 1849864443, 164), (262, 573489307, 165), (262, 573518619, 165),
  (262, 913720347, 165), (262, 1081913947, 165), (262, 1890844443, 165),
  (264, 251159387, 166), (264, 520002331, 166), (264, 753092603, 166),
  (265, 140394587, 167), (265, 219259131, 167), (265, 479876379, 167),
  (265, 490362651, 167), (265, 1627612955, 167), (265, 1925157115, 167),
  (267, 881327899, 168), (268, 412110619, 169), (268, 636771867, 169),
  (268, 1028372571, 169), (268, 1065929883, 169), (268, 1311435803, 169),
  (268, 1438845723, 169), (268, 1806501147, 169), (270, 391579419, 170),
  (270, 1225293083, 170), (272, 241415963, 171), (272, 261678363, 171),
  (272, 1324815003, 171), (272, 1437996827, 171), (272, 1481369691, 171),
  (273, 193618011, 172), (273, 2011267355, 172), (275, 287206651, 173),
  (276, 670837851, 174), (276, 852146267, 174), (276, 1816609371, 174),
  (276, 1858574427, 174), (278, 1088854811, 175), (278, 1649395483, 175),
  (279, 550208667, 176), (279, 1637817115, 176), (279, 1638570779, 176),
  (279, 1773083419, 176), (279, 1795760155, 176), (281, 183238907, 177),
  (281, 551313435, 177), (281, 581934107, 177), (281, 1009951131, 177),
  (281, 1534127387, 177), (281, 1657929499, 177), (283, 1455837435, 178),
  (286, 20132507, 180), (286, 1080727643, 180), (286, 1818225051, 180),
  (287, 647336603, 181), (289, 401306907, 182), (289, 1799475035, 182),
  (291, 1809368347, 183), (291, 1996118811, 183), (292, 640431195, 184),
  (292, 1136874779, 184), (294, 272473947, 185), (294, 1218245915, 185),
  (294, 1608327419, 185), (295, 1009639195, 186), (297, 841058075, 187),
  (297, 1012039419, 187), (297, 1707352859, 187), (300, 1734541595, 189),
  (303, 1657249627, 191), (306, 1473110779, 193), (308, 56924955, 194),
  (314, 383606875, 198), (319, 1809212059, 201), (324, 293824283, 204),
  (325, 1309431803, 205), (329, 348236187, 207), (333, 367853339, 210),
  (335, 1467707995, 211), (338, 217987163, 213), (346, 1802411547, 218),
  (348, 661398811, 219), (356, 1232261787, 224), (360, 2115185915, 227)
] : List (ℕ × ℕ × ℕ)))
    (hmod : n % 2 ^ bits = residue) :
    n % 32 = 27 ∧ syracuseAffineCertificate 256 (n % 2 ^ 256) = false ∧
      syracuseStep^[steps] n < n := by
  exact descentForCheckedClass n bits residue steps row hmod
