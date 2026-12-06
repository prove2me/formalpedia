-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P85.conjugation_norm_formulas
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:03:12.47434+00:00
-- url     : https://prove2.me/submissions/b330308f-632e-4dee-b857-1b869081874b

import Definitions.hex_d2.hex_ff.Def_QAlgorithms_Papers_Independent_Intakethird100_P85
noncomputable section

namespace OmegaCoordinates

def g73p_w : ℂ := QAlgorithms.gateT true true

theorem g73p_w_eq : g73p_w =
    ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
  have : g73p_w = Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    simp [g73p_w, QAlgorithms.gateT]; ring_nf
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]

theorem g73p_s2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; simp

theorem g73p_w2 : g73p_w ^ 2 = Complex.I := by
  rw [g73p_w_eq]; push_cast
  linear_combination ((1 + 2 * Complex.I + Complex.I ^ 2) / 4) * g73p_s2 + (1/2) * Complex.I_sq

end OmegaCoordinates

end

open OmegaCoordinates
noncomputable section

namespace QAlgorithms.Papers.Independent.Intakethird100.P85

open scoped Classical BigOperators

open QAlgorithms

open QAlgorithms.Papers.Independent.Gap48.P10
  (InZomega InDomega Residue bits residue residueMultiply Reducible)

open QAlgorithms.Papers.Independent.Support21.P13
  (synthesisRing integralRing coordinateValue HTLetter htWordMatrix EntriesInRing cliffordTLibrary)

local notation "omega" => QAlgorithms.gateT true true

local notation "sqrtTwo" => ((Real.sqrt 2 : ℝ) : ℂ)

/-- Remark 3, equations (2),(3), PDF p.2: conjugation and both squared-norm identities. -/
theorem _root_.solution (a : DyadicCoordinates) :
    star (dyadicValue a.val) =
      -(a.val 2 : ℂ) * omega ^ 3 - (a.val 1 : ℂ) * omega ^ 2 -
        (a.val 0 : ℂ) * omega + (a.val 3 : ℂ) ∧
    (Complex.normSq (dyadicValue a.val) : ℂ) =
      star (dyadicValue a.val) * dyadicValue a.val ∧
    Complex.normSq (dyadicValue a.val) =
      coordinateWeight a.val +
        (a.val 2 * a.val 3 + a.val 1 * a.val 2 + a.val 0 * a.val 1 - a.val 3 * a.val 0) *
          Real.sqrt 2 := by
  let x := a.val
  have hval : dyadicValue x = (x 0 : ℂ) * g73p_w ^ 3 + (x 1 : ℂ) * g73p_w ^ 2 +
      (x 2 : ℂ) * g73p_w + (x 3 : ℂ) := by
    unfold dyadicValue coordinateValue
    rw [Fin.sum_univ_four]
    simp (config := { decide := true }) [g73p_w] <;> ring
  have h3 : g73p_w ^ 3 = g73p_w * Complex.I := by rw [← g73p_w2]; ring
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  change star (dyadicValue x) = -(x 2 : ℂ) * g73p_w ^ 3 - (x 1 : ℂ) * g73p_w ^ 2 -
        (x 0 : ℂ) * g73p_w + (x 3 : ℂ) ∧ _ ∧ _
  constructor
  · rw [hval,h3,g73p_w2,g73p_w_eq]
    apply Complex.ext <;>
      simp [Complex.star_def,Complex.mul_re,Complex.mul_im] <;> ring
  constructor
  · exact Complex.normSq_eq_conj_mul_self
  · change Complex.normSq (dyadicValue x) = coordinateWeight x + _
    rw [hval,h3,g73p_w2,g73p_w_eq,Complex.normSq_apply]
    simp [coordinateWeight,Fin.sum_univ_four,Complex.mul_re,Complex.mul_im]
    dsimp [x] at *
    linear_combination (((a.val 0)^2 + (a.val 2)^2)/2) * hs

end QAlgorithms.Papers.Independent.Intakethird100.P85

end
