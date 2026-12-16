-- Prove2me | solution 2 for GlobalTheory.TraitLift.isLocalHom_and_injective
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T18:42:11.895651+00:00
-- url     : https://prove2.me/submissions/c87e778c-a4b3-4365-8f43-3c2e6b476e58

import Mathlib
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_28.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowNotMemMaximalIdealPowSucc
import Definitions.hex_9b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalFibreIsReducedOfField
import Definitions.hex_a7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftAdicCompletion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Poinc.Eq8
open scoped TensorProduct
open GlobalTheory GlobalTheory.TraitLift
theorem _root_.solution {V V' : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing V'] [IsDomain V'] (h : V →+* V') (hh : ∀ ϖ : V, Irreducible ϖ → Irreducible (h ϖ)) :
    Function.Injective h ∧ IsLocalHom h := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have hϖ' := hh ϖ hϖ
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hne
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne hϖ
    rw [map_mul, map_pow] at hx
    have hu : IsUnit (h u) := u.isUnit.map h
    have : h ϖ ^ n ≠ 0 := pow_ne_zero _ hϖ'.ne_zero
    exact this ((hu.mul_right_eq_zero).1 hx)
  · constructor
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; simp at hx
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hϖ
    rw [map_mul, map_pow] at hx
    rcases n with _ | n
    · simp
    · exfalso
      have h1 := isUnit_of_mul_isUnit_right hx
      exact hϖ'.not_isUnit ((isUnit_pow_iff (Nat.succ_ne_zero n)).1 h1)
