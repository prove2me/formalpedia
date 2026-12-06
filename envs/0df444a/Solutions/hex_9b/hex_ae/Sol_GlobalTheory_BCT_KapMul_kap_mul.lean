-- Prove2me | solution 1 for GlobalTheory.BCT.KapMul.kap_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:31:18.752559+00:00
-- url     : https://prove2.me/submissions/dcdf98cb-343c-4dcc-9487-55418f364494

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedCentralizerIsNormOneTorus
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_4a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaConstantMulOfCoprimeEllipticPolynomials
import Theorems.hex_42.hex_24.Thm_GlobalTheory_BCT_KapMul_exists_norm
import Theorems.hex_2b.hex_66.Thm_GlobalTheory_BCT_KapMul_mass_mul
import Theorems.hex_46.hex_8d.Thm_GlobalTheory_BCT_KapMul_mul_mem_Ell
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_ba.hex_2d.Thm_GlobalTheory_CuspRep_NormTriv_exists_norm
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.KapMul
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.BCT.KapMul
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ (a b : ℕ) (P₁ P₂ : E[X]), P₁ ∈ Ell E a → P₂ ∈ Ell E b → IsCoprime P₁ P₂ → kap (P₁ * P₂) = kap P₁ * kap P₂ ∧ (∃ δ : GL (Fin a) E, (δ * thE E a δ).val.charpoly = P₁) ∧ P₁ * P₂ ∈ Ell E (a + b) := by
  intro E _ _ _ _ a b P₁ P₂ h₁ h₂ hc
  have h := mul_mem_Ell h₁ h₂ hc
  refine ⟨?_, exists_norm E h₁, h⟩
  have hn : P₁.natDegree + P₂.natDegree = (P₁ * P₂).natDegree := (h₁.1.natDegree_mul h₂.1).symm
  have e₁ := exists_norm E (n := P₁.natDegree) ⟨h₁.1, rfl, h₁.2.2⟩
  have e₂ := exists_norm E (n := P₂.natDegree) ⟨h₂.1, rfl, h₂.2.2⟩
  have e := exists_norm E (n := (P₁ * P₂).natDegree) ⟨h.1, rfl, h.2.2⟩
  unfold kap
  rw [dif_pos e, dif_pos e₁, dif_pos e₂, mass_mul hn e.choose e₁.choose e₂.choose
    (by rw [e₁.choose_spec, e₂.choose_spec]; exact hc) (by rw [e.choose_spec]; exact h.2.2.1)
    (by rw [e.choose_spec, e₁.choose_spec, e₂.choose_spec]),
    UniqueFactorizationMonoid.normalizedFactors_mul h₁.1.ne_zero h₂.1.ne_zero, Multiset.card_add, pow_add,
    mul_div_mul_comm]
end GlobalTheory.BCT.KapMul
