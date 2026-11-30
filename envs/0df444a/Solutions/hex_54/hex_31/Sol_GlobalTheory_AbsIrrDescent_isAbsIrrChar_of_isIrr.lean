-- Prove2me | solution 1 for GlobalTheory.AbsIrrDescent.isAbsIrrChar_of_isIrr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:17:10.992853+00:00
-- url     : https://prove2.me/submissions/cce78fd2-6954-4ff5-89cc-6d5fc5522b2b

import Mathlib
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_83.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsCharOfIsPrimitiveRoot
import Definitions.hex_19.hex_32.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsCharacterOverSubfieldOfRepresentation
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSimpleModuleOfFinrankEnd
import Theorems.hex_f9.hex_b9.Thm_GlobalTheory_AbsIrrDescent_isIrreducible_of_norm_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_70.hex_0e.Thm_GlobalTheory_BI_isChar_and_isIrrChar_of_rep
import Theorems.hex_57.hex_3f.Thm_GlobalTheory_BI_isChar_of_isPrimitiveRoot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.AbsIrrDescent
namespace GlobalTheory.AbsIrrDescent
theorem _root_.solution : ∀ (K : Type) [Field K] (σ : K →+* ℂ) (G : Type) [Group G] [Fintype G] (χ : G → K), IsIrr (fun t => σ (χ t)) → Formalism.L2.DIV.IsAbsIrrChar χ := by
  intro K _ σ G _ _ χ h
  obtain ⟨V, hV, hχ⟩ := h
  haveI : CharZero K := σ.charZero
  letI : Algebra K ℂ := σ.toAlgebra
  let τ : AlgebraicClosure K →ₐ[K] ℂ := IsAlgClosed.lift
  letI : Algebra (AlgebraicClosure K) ℂ := τ.toRingHom.toAlgebra
  have hτ : ∀ x : K, algebraMap (AlgebraicClosure K) ℂ (algebraMap K (AlgebraicClosure K) x) = σ x :=
    fun x => τ.commutes x
  have hinj : Function.Injective (algebraMap (AlgebraicClosure K) ℂ) := RingHom.injective _
  have hm : Nat.card G ≠ 0 := Nat.card_pos.ne'
  haveI : NeZero (Nat.card G) := ⟨hm⟩
  haveI : NeZero (Nat.card G : AlgebraicClosure K) := ⟨Nat.cast_ne_zero.2 hm⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) (Nat.card G)
  have hch : GlobalTheory.BI.IsChar ℂ ℂ (fun t => σ (χ t)) := by
    have h := (GlobalTheory.BI.isChar_and_isIrrChar_of_rep ℂ ℂ G V V.ρ).1
    have e : (fun t => σ (χ t)) = fun g => algebraMap ℂ ℂ (Representation.character V.ρ g) := by
      funext g
      exact (hχ g).symm
    rw [e]
    exact h
  obtain ⟨n, ρ, hρ⟩ := GlobalTheory.BI.isChar_of_isPrimitiveRoot (AlgebraicClosure K) ℂ (Nat.card G) ζ hm hζ G
    (fun g => pow_card_eq_one') _ hch
  have hρ' : ∀ t, ρ.character t = algebraMap K (AlgebraicClosure K) (χ t) := fun t =>
    hinj (by rw [hτ]; exact (hρ t).symm)
  refine ⟨n, ρ, isIrreducible_of_norm_one ρ (hinj ?_), hρ'⟩
  have hn := (FDRep.simple_iff_char_is_norm_one V).1 hV
  rw [map_natCast, ← hn, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_mul, hρ', hρ', hτ, hτ, hχ, hχ]
end GlobalTheory.AbsIrrDescent
