-- Prove2me | solution 1 for GlobalTheory.Mem.exists_rep_pow_classNumber
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:10:11.49528+00:00
-- url     : https://prove2.me/submissions/19abd799-4a91-4a7a-86c6-819c23841800

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_64.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubmoduleEqSpanOfPowEqSpanPow
import Definitions.hex_3d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdNormEmbeddingsEqAbsNorm
import Definitions.hex_7c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetTypeNormPrincipal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem
namespace GlobalTheory.Mem
theorem _root_.solution (E : Type) [Field E] [NumberField E] (c : ClassGroup (𝓞 E)) :
    ∃ (𝔠 : (Ideal (𝓞 E))⁰) (γ : 𝓞 E), ClassGroup.mk0 𝔠 = c ∧ γ ≠ 0 ∧
      (𝔠 : Ideal (𝓞 E)) ^ Fintype.card (ClassGroup (𝓞 E)) = Ideal.span {γ} := by
  obtain ⟨𝔠, h𝔠⟩ := ClassGroup.mk0_surjective c
  have h1 : ClassGroup.mk0 (𝔠 ^ Fintype.card (ClassGroup (𝓞 E))) = 1 := by
    rw [map_pow, pow_card_eq_one]
  have h2 := (ClassGroup.mk0_eq_one_iff (𝔠 ^ Fintype.card (ClassGroup (𝓞 E))).2).1 h1
  obtain ⟨γ, hγ⟩ := h2
  have hγ' : (𝔠 : Ideal (𝓞 E)) ^ Fintype.card (ClassGroup (𝓞 E)) = Ideal.span {γ} := hγ
  refine ⟨𝔠, γ, h𝔠, ?_, hγ'⟩
  rintro rfl
  rw [Ideal.span_singleton_zero] at hγ'
  exact pow_ne_zero _ (nonZeroDivisors.ne_zero 𝔠.2) hγ'
end GlobalTheory.Mem
