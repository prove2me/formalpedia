-- Prove2me | solution 1 for GlobalTheory.St.G.PsiLoc.exists_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:40:15.534453+00:00
-- url     : https://prove2.me/submissions/3fa1c5c6-1945-46b7-896d-967f26dc45a4

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicProperties
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_7a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardAdditiveCharacterLocalNeOneSplitPrime
import Theorems.hex_4a.hex_21.Thm_GlobalTheory_St_G_PsiLoc_not_dvd_different
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.PsiLoc
namespace GlobalTheory.St.G.PsiLoc
theorem _root_.solution {E : Type} [Field E] [NumberField E] {p : ℕ} (hp : p.Prime) (h : SplitsIn E p)
    (x : 𝓞 E) (hx : ∀ y : 𝓞 E, ∃ n : ℤ, (n : ℚ) = Algebra.trace ℚ E ((p : E)⁻¹ * x * y)) :
    ∃ z : 𝓞 E, (x : E) = p * z := by
  have hp0 : (p : E) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hcop : differentIdeal ℤ (𝓞 E) ⊔ Ideal.span {(p : 𝓞 E)} = ⊤ := by
    by_contra hne
    obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal _ hne
    have hpP : (p : 𝓞 E) ∈ P := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    exact not_dvd_different hp h P hpP (Ideal.dvd_iff_le.2 (le_trans le_sup_left hle))
  have hdual : (p : E)⁻¹ * x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) := by
    rw [FractionalIdeal.mem_dual (@one_ne_zero (FractionalIdeal (nonZeroDivisors (𝓞 E)) E) _ _ _)]
    intro a ha
    obtain ⟨y, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 ha
    obtain ⟨n, hn⟩ := hx y
    refine ⟨n, ?_⟩
    rw [Algebra.traceForm_apply, eq_intCast, hn]
  have hmul : ∀ d ∈ differentIdeal ℤ (𝓞 E), ∃ b : 𝓞 E, (d : E) * ((p : E)⁻¹ * x) = b := by
    intro d hd
    have h1 : (d : E) ∈ ((differentIdeal ℤ (𝓞 E) : Ideal (𝓞 E)) : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) :=
      (FractionalIdeal.mem_coeIdeal _).2 ⟨d, hd, rfl⟩
    rw [coeIdeal_differentIdeal ℤ ℚ] at h1
    have h2 := FractionalIdeal.mul_mem_mul h1 hdual
    rw [inv_mul_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ (@one_ne_zero (FractionalIdeal (nonZeroDivisors (𝓞 E)) E) _ _ _))] at h2
    obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff _).1 h2
    exact ⟨b, hb.symm⟩
  have h1 : (1 : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E) ⊔ Ideal.span {(p : 𝓞 E)} := hcop ▸ Submodule.mem_top
  obtain ⟨d, hd, q, hq, hdq⟩ := Submodule.mem_sup.1 h1
  obtain ⟨b, hb⟩ := hmul d hd
  have hdx : d * x = p * b := by
    apply RingOfIntegers.ext
    push_cast
    rw [show (p : E) * (b : E) = p * ((d : E) * ((p : E)⁻¹ * x)) by rw [hb]]
    field_simp
  have hxp : x ∈ Ideal.span {(p : 𝓞 E)} := by
    have : x = d * x + q * x := by rw [← add_mul, hdq, one_mul]
    rw [this, hdx]
    exact add_mem (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
      (Ideal.mul_mem_right _ _ hq)
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hxp
  exact ⟨z, by rw [← hz]; push_cast; ring⟩
end GlobalTheory.St.G.PsiLoc
