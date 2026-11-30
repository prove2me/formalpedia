-- Prove2me | solution 1 for GlobalTheory.K4.map_mem_ringOfIntegers_of_fix_mdl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:06:58.018588+00:00
-- url     : https://prove2.me/submissions/30d3a741-0a80-4c9b-904a-63f9eec29754

import Mathlib
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff
import Definitions.hex_7e.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapConstEqOfIsAlgClosed
import Theorems.hex_bf.hex_b9.Thm_GlobalTheory_K4_exists_map_const_eq_of_isAlgClosed
import Theorems.hex_73.hex_58.Thm_GlobalTheory_K4_isIntegral_map_of_map_range
import Theorems.hex_23.hex_fe.Thm_GlobalTheory_K4_jK_mem_mdl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open Polynomial
open GlobalTheory GlobalTheory.K4
namespace GlobalTheory.K4
theorem _root_.solution :
    ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra ℚ Ω] [Algebra.IsAlgebraic ℚ Ω] (ε : Ω →+* ℂ)
      (X : GlobalTheory.KZ.Tower Ω ε) (Γ' : Subgroup SL(2, ℤ)) (S : Subgroup (Ω ≃ₐ[ℚ] Ω)),
      letI := GlobalTheory.K4.algPoly X Γ'
      letI := GlobalTheory.K4.algMdl X Γ' S
      ∀ (σ : GlobalTheory.K4.lev X Γ' ≃ₐ[GlobalTheory.K4.mdl X Γ' S] GlobalTheory.K4.lev X Γ') (x : GlobalTheory.K4.lev X Γ'),
        x ∈ FunctionField.ringOfIntegers Ω (GlobalTheory.K4.lev X Γ') →
          σ x ∈ FunctionField.ringOfIntegers Ω (GlobalTheory.K4.lev X Γ') := by
  intro Ω _ _ _ _ ε X Γ' S
  letI := GlobalTheory.K4.algPoly X Γ'
  letI := GlobalTheory.K4.algMdl X Γ' S
  intro σ x hx
  have hj : σ ⟨X.jK, jK_mem_lev X Γ'⟩ = ⟨X.jK, jK_mem_lev X Γ'⟩ :=
    σ.commutes (⟨X.jK, jK_mem_mdl X Γ' S⟩ : mdl X Γ' S)
  have key : ∀ P : Polynomial Ω, ∃ Q : Polynomial Ω, σ (jPoly X Γ' P) = jPoly X Γ' Q := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P P' hP hP' =>
      obtain ⟨Q, hQ⟩ := hP
      obtain ⟨Q', hQ'⟩ := hP'
      exact ⟨Q + Q', by rw [map_add, map_add, hQ, hQ', map_add]⟩
    | monomial n c =>
      obtain ⟨c', hc'⟩ := exists_map_const_eq_of_isAlgClosed (levConst X Γ') (σ : lev X Γ' →+* lev X Γ') c
      refine ⟨Polynomial.monomial n c', ?_⟩
      simp only [jPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, map_mul, map_pow]
      rw [hj, ← hc']
      rfl
  exact isIntegral_map_of_map_range (R := Polynomial Ω) (σ : lev X Γ' →+* lev X Γ') key hx
end GlobalTheory.K4
