-- Prove2me | solution 1 for PPSLattice.ppsGame_advantage_eq_half
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T22:37:50.292507+00:00
-- url     : https://prove2.me/submissions/b726973d-fc57-4efc-87d7-dee257babdfb

import Mathlib
import Definitions.hex_85.hex_b3.Def_PPSLattice_PPS_ModeInd
import Definitions.hex_b7.hex_31.Def_PPSLattice_PPS_PayloadHiding
import Definitions.hex_42.hex_dc.Def_PPSLattice_GuessAndNonceGames

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PPSLattice

/-- Turn the adversary's guess into a success bit for a fixed hidden bit. -/
def scoreGuess (bit : Bool) (guess : Bool) : Bool := decide (guess = bit)

/-- A random guess scores a random success bit for either challenge value. -/
theorem uniform_scoreGuess (bit : Bool) :
    (PMF.uniformOfFintype Bool).map (scoreGuess bit) = PMF.uniformOfFintype Bool := by
  apply PMF.ext
  intro b
  cases bit <;> cases b <;>
    simp [PMF.map_apply, tsum_fintype, scoreGuess]

private theorem bool_masses (p : PMF Bool) : p false + p true = 1 := by
  simpa [tsum_fintype, Fintype.sum_bool, add_comm] using p.tsum_coe

private theorem bool_masses_real (p : PMF Bool) : (p false).toReal + (p true).toReal = 1 := by
  rw [← ENNReal.toReal_add (p.apply_ne_top false) (p.apply_ne_top true), bool_masses]
  simp

/-- A uniform binary challenge has success advantage exactly half the difference in
acceptance probabilities of its two fixed-challenge experiments. -/
theorem guessAdvantage_eq_half (guesses : Bool → PMF Bool) :
    |(((PMF.uniformOfFintype Bool).bind (fun bit => (guesses bit).map (scoreGuess bit))) true).toReal -
        1 / 2| =
      |((guesses true) true).toReal - ((guesses false) true).toReal| / 2 := by
  have hfalse : ((guesses false).map (scoreGuess false)) true = guesses false false := by
    simp [PMF.map_apply, tsum_fintype, scoreGuess]
  have htrue : ((guesses true).map (scoreGuess true)) true = guesses true true := by
    simp [PMF.map_apply, tsum_fintype, scoreGuess]
  have hmix :
      ((PMF.uniformOfFintype Bool).bind (fun bit => (guesses bit).map (scoreGuess bit))) true =
        (2:ℝ≥0∞)⁻¹ * guesses false false + (2:ℝ≥0∞)⁻¹ * guesses true true := by
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, hfalse, htrue]
    simp [add_comm]
  rw [hmix, ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_mul]
  · have hmass := bool_masses_real (guesses false)
    have htwo : ((2:ℝ≥0∞)⁻¹).toReal = 1/2 := by norm_num
    rw [htwo, show 1 / 2 * (guesses false false).toReal +
        1 / 2 * (guesses true true).toReal - 1 / 2 =
        ((guesses true true).toReal - (guesses false true).toReal) / 2 by linarith]
    rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  · exact ENNReal.mul_ne_top (by norm_num) ((guesses false).apply_ne_top false)
  · exact ENNReal.mul_ne_top (by norm_num) ((guesses true).apply_ne_top true)

end PPSLattice

namespace PPSLattice

/-- The published success-bit experiment is the mixture of the two fixed-challenge experiments. -/
theorem ppsGame_eq_guessMixture (payload : Bool) (E : PPS)
    (A : RestrictedDec.Adversary) (lam : ℕ) :
    ppsGame payload E A lam = (PMF.uniformOfFintype Bool).bind fun b =>
      (ppsGuess payload E A lam b).map (scoreGuess b) := by
  unfold ppsGuess
  simp only [PMF.map_bind]
  rw [← PMF.bind_comm]
  unfold ppsGame
  congr 1
  funext initial
  simp only [ppsGuessFromInitial]
  split
  · simp only [PMF.map_bind]
    rfl
  · simp only [uniform_scoreGuess, PMF.bind_const]

/-- The PPS security advantage is half the absolute difference in fixed-challenge
acceptance probabilities. -/
theorem _root_.solution (payload : Bool) (E : PPS)
    (A : RestrictedDec.Adversary) (lam : ℕ) :
    |((ppsGame payload E A lam) true).toReal - 1/2| =
      |((ppsGuess payload E A lam true) true).toReal -
        ((ppsGuess payload E A lam false) true).toReal| / 2 := by
  rw [ppsGame_eq_guessMixture]
  exact guessAdvantage_eq_half (ppsGuess payload E A lam)


end PPSLattice

#print axioms solution
