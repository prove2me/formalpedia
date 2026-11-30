-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.divided_power_zero_of_gl_action_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:17:21.727228+00:00
-- url     : https://prove2.me/submissions/472a7a57-beeb-4294-8fef-b7075a8b0dbe

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Theorems.hex_15.hex_b3.Thm_Formalism_MainNotions_LemmaBAlt_gl_action_pow_eq_factorial_smul
import Theorems.hex_37.hex_50.Thm_Formalism_MainNotions_LemmaBAlt_map_divided_power

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution {ι : Type*} [Fintype ι] {n : ℕ} (LL : Letters ι) (S : Set ι) (a b : Fin n) (hab : a ≠ b)
    (G : MvPolynomial (ι × Fin n) ℤ) (hG : glAct ℤ LL S a b G = 0) (R : Type*) [CommRing R] (k : ℕ) (hk : 1 ≤ k) :
    divPow R LL S a b k (MvPolynomial.map (Int.castRingHom R) G) = 0 := by
  have h1 : ((glAct ℤ LL S a b : Module.End ℤ (MvPolynomial (ι × Fin n) ℤ)) ^ k) G = 0 := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ, Module.End.mul_apply, hG, map_zero]
  rw [gl_action_pow_eq_factorial_smul LL S a b hab k, LinearMap.smul_apply] at h1
  have h2 : divPow ℤ LL S a b k G = 0 := by
    rcases smul_eq_zero.1 h1 with h | h
    · exact absurd h (Nat.factorial_ne_zero k)
    · exact h
  rw [← map_divided_power, h2, map_zero]
end Formalism.MainNotions.LemmaBAlt
