-- Prove2me | solution 1 for GlobalTheory.CMVal.ObjModel.isLatSum_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:58:35.375774+00:00
-- url     : https://prove2.me/submissions/9505559f-1b04-4785-a25d-a07e281c6ac4

import Mathlib
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_f2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfVal
import Definitions.hex_31.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasSumZeroOfTwoLe
import Theorems.hex_6f.hex_da.Thm_GlobalTheory_CMVal_ObjModel_term_differentiable
import Theorems.hex_c6.hex_e8.Thm_GlobalTheory_CMVal_ObjModel_hasSum_smul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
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
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.ObjModel
variable {E : Type} [Field E] [NumberField E]
variable {I : Type} [Fintype I]
namespace GlobalTheory.CMVal.ObjModel
theorem _root_.solution [IsTotallyComplex E] {φ : I → E →+* ℂ} (h : IsCMType φ) {s : ℕ} {κ : I → ℕ} {L L' : Set E} (a : Eˣ)
    (hL : ∀ x, (a : E) * x ∈ L' ↔ x ∈ L) {S : ℂ → ℂ} (hS : IsLatSum φ (2 * s) κ L S) :
    IsLatSum φ (2 * s) κ L' fun σ => term φ (2 * s) κ σ a * S σ :=
  ⟨(term_differentiable φ _ κ a.ne_zero).mul hS.1, fun σ hσ => hasSum_smul h a hL (hS.2 σ hσ)⟩
end GlobalTheory.CMVal.ObjModel
