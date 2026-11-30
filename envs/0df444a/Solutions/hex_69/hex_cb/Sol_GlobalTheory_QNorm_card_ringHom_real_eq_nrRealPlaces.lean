-- Prove2me | solution 1 for GlobalTheory.QNorm.card_ringHom_real_eq_nrRealPlaces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T19:43:46.115947+00:00
-- url     : https://prove2.me/submissions/ebead408-bc62-425a-bf0e-0db159fbecf7

import Mathlib
import Definitions.hex_e1.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_SqSubLeNormSub
import Definitions.hex_f6.hex_36.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CardRingHomRealEqNrRealPlaces

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.QNorm
open scoped WithZero
open GlobalTheory GlobalTheory.QNorm
namespace GlobalTheory.QNorm
theorem _root_.solution :
    ∀ (F : Type) [Field F] [NumberField F], Nat.card (F →+* ℝ) = InfinitePlace.nrRealPlaces F := by
  intro F _ _
  let e : (F →+* ℝ) ≃ {φ : F →+* ℂ // ComplexEmbedding.IsReal φ} :=
    { toFun := fun ψ => ⟨Complex.ofRealHom.comp ψ, by
        rw [ComplexEmbedding.isReal_iff]
        ext x
        simp [ComplexEmbedding.conjugate_coe_eq]⟩
      invFun := fun φ => φ.2.embedding
      left_inv := fun ψ => by
        ext x
        simp [ComplexEmbedding.IsReal.embedding]
      right_inv := fun φ => by
        apply Subtype.ext
        ext x
        simp }
  classical
  rw [Nat.card_congr (e.trans InfinitePlace.mkReal), Nat.card_eq_fintype_card]
end GlobalTheory.QNorm
