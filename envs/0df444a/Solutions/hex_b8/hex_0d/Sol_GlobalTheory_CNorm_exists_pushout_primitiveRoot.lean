-- Prove2me | solution 1 for GlobalTheory.CNorm.exists_pushout_primitiveRoot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:11:28.63184+00:00
-- url     : https://prove2.me/submissions/8e7cec11-861f-4619-baef-101b2365f12c

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_f9.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsPushoutPrimitiveRoot
import Theorems.hex_64.hex_cd.Thm_GlobalTheory_CNorm_isField_tensor_of_coprime
import Theorems.hex_38.hex_58.Thm_GlobalTheory_CNorm_coprime_finrank_cyclotomic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
open GlobalTheory GlobalTheory.CNorm
namespace GlobalTheory.CNorm
theorem _root_.solution : ∀ (p : ℕ) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E], p.Prime → p ≠ 2 → Module.finrank F E = p → ∃ (F' E' : Type) (_ : Field F') (_ : NumberField F') (_ : Field E') (_ : NumberField E') (_ : Algebra F F') (_ : Algebra F' E') (_ : Algebra E E') (_ : Algebra F E') (_ : IsScalarTower F F' E') (_ : IsScalarTower F E E') (ζ : F'), Algebra.IsPushout F F' E E' ∧ IsTotallyComplex F' ∧ IsGalois F' E' ∧ IsPrimitiveRoot ζ p ∧ Module.finrank F' E' = p ∧ Nat.Coprime (Module.finrank F F') p := by
  intro p F E _ _ _ _ _ _ hp h2 hdeg
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let A : Type := CyclotomicField p F
  haveI : IsCyclotomicExtension {p} F A := CyclotomicField.isCyclotomicExtension p F
  haveI : NumberField A := IsCyclotomicExtension.numberField {p} F A
  have hco := coprime_finrank_cyclotomic p hp F A
  have hf : IsField (A ⊗[F] E) := isField_tensor_of_coprime F A E (by rwa [hdeg])
  letI : Field (A ⊗[F] E) := hf.toField
  letI : Algebra E (A ⊗[F] E) := Algebra.TensorProduct.rightAlgebra
  haveI : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  haveI : Module.Finite A (A ⊗[F] E) := inferInstance
  haveI : NumberField (A ⊗[F] E) := NumberField.of_module_finite A (A ⊗[F] E)
  have hζ := IsCyclotomicExtension.zeta_spec p F A
  have hr : Module.finrank A (A ⊗[F] E) = p := by
    rw [Module.finrank_baseChange, hdeg]
  have h3 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm h2)
  refine ⟨A, A ⊗[F] E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    IsCyclotomicExtension.zeta p F A, inferInstance, ?_, ?_, hζ, hr, hco⟩
  · exact NumberField.nrRealPlaces_eq_zero_iff.mp
      (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt h3 hζ)
  · apply IsGalois.of_card_aut_eq_finrank
    apply le_antisymm
    · rw [Nat.card_eq_fintype_card]; exact AlgEquiv.card_le
    · rw [Module.finrank_baseChange, ← IsGalois.card_aut_eq_finrank]
      refine Nat.card_le_card_of_injective
        (fun g : E ≃ₐ[F] E => (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) g)) ?_
      intro g h hgh
      ext x
      have := DFunLike.congr_fun hgh ((1 : A) ⊗ₜ[F] x)
      simp only [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul] at this
      exact (algebraMap E (A ⊗[F] E)).injective this
end GlobalTheory.CNorm
