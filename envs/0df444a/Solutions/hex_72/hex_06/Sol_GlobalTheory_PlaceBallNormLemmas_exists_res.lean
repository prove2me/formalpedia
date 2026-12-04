-- Prove2me | solution 1 for GlobalTheory.PlaceBallNormLemmas.exists_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:20:29.137876+00:00
-- url     : https://prove2.me/submissions/732fb259-1719-41ed-8086-44e4f336b1bb

import Definitions.hex_65.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwoClassFrameHasLevelSetting
import Definitions.hex_74.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockPairCycPow
import Definitions.hex_fc.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseRangeOfIsAlgClosed
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.PlaceBallNormLemmas
variable {l : ℕ} [Fact l.Prime]
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
omit [NumberField E]
namespace GlobalTheory.PlaceBallNormLemmas
theorem _root_.solution [Normal E Ω] (j : Ω →+* PadicAlgCl l) (σ : PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l)
    (h : ∀ x : E, σ (j (algebraMap E Ω x)) = j (algebraMap E Ω x)) : ∃ g : Ω ≃ₐ[E] Ω, ∀ x, σ (j x) = j (g x) := by
  letI : Algebra Ω (PadicAlgCl l) := j.toAlgebra
  letI : Algebra E (PadicAlgCl l) := (j.comp (algebraMap E Ω)).toAlgebra
  haveI : IsScalarTower E Ω (PadicAlgCl l) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ψ : PadicAlgCl l →ₐ[E] PadicAlgCl l := { (σ : PadicAlgCl l →+* PadicAlgCl l) with commutes' := h }
  exact ⟨ψ.restrictNormal' Ω, fun x => (ψ.restrictNormal_commutes Ω x).symm⟩
end GlobalTheory.PlaceBallNormLemmas
