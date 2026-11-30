-- Prove2me | solution 1 for GlobalTheory.KroneckerCongruence.eOm_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:21:57.494583+00:00
-- url     : https://prove2.me/submissions/cd63af37-76b0-4896-b4a0-77313445d01c

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_2e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesCoeffRingHomMapCoeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KroneckerCongruence
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KroneckerCongruence
theorem _root_.solution (hε : Function.Injective ε) (y : ℚ) :
    ε (eOm ε y) = Complex.exp (2 * Real.pi * Complex.I * (y : ℂ)) := by
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  haveI : CharZero Ω := (RingHom.charZero_iff hε).2 inferInstance
  have hn : 0 < y.den := y.den_pos
  haveI : NeZero y.den := ⟨hn.ne'⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω y.den
  have hεω := hω.map_of_injective hε
  have hz : (Complex.exp (2 * Real.pi * Complex.I * (y : ℂ))) ^ y.den = 1 := by
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨y.num, ?_⟩
    have e : (y.den : ℂ) * (y : ℂ) = (y.num : ℂ) := by
      have := Rat.mul_den_eq_num y
      exact_mod_cast (by rw [mul_comm]; exact this)
    linear_combination (2 * Real.pi * Complex.I) * e
  obtain ⟨i, -, hi⟩ := hεω.eq_pow_of_pow_eq_one hz
  have hr : ∃ w, ε w = Complex.exp (2 * Real.pi * Complex.I * (y : ℂ)) := ⟨ω ^ i, by rw [map_pow, hi]⟩
  exact Function.invFun_eq hr
end GlobalTheory.KroneckerCongruence
