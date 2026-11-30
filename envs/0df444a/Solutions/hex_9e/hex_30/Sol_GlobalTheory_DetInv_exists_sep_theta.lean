-- Prove2me | solution 1 for GlobalTheory.DetInv.exists_sep_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:37:18.682219+00:00
-- url     : https://prove2.me/submissions/8a8e0821-b64b-4f39-b763-d8c438a9db81

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomsDvrCardEqFinrank
import Definitions.hex_18.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeLatticeElementPropertyStatement
import Definitions.hex_45.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrEmbeddingRingHomProperty
import Theorems.hex_95.hex_25.Thm_GlobalTheory_DetInv_eq_of_isTheta_of_isTheta
import Theorems.hex_b4.hex_03.Thm_GlobalTheory_AinfXi_ainf_local_xi_order
import Theorems.hex_c2.hex_3a.Thm_GlobalTheory_T_relative_lattice_element_property
import Theorems.hex_08.hex_7a.Thm_GlobalTheory_card_ringHom_to_integers_eq_finrank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv
namespace GlobalTheory.DetInv
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (ε : PreTilt O p), IsPrimitiveRoot (root ε).untilt p → ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ], ∀ τ : Λ →+* O, ∃ s : RL p O Λ, (∀ f, IsTheta τ f → f s ≠ 0) ∧ (∀ σ f, σ ≠ τ → IsTheta σ f → f s = 0) ∧ ∀ f, IsTheta τ f → ∀ r, f r = 0 → (inA (xi ε) : RL p O Λ) ∣ s * r := by
  intro p _ C _ _ _ v O _ _ _ _ hv ε hε Λ _ _ _ _ _ _ τ
  haveI : NoZeroDivisors O := hv.hom_inj.noZeroDivisors _ (map_zero _) (map_mul _)
  haveI : Nontrivial O := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact (Fact.out : ¬IsUnit (p : O)) (isUnit_of_subsingleton _)
  haveI : Finite (Λ →+* O) := (GlobalTheory.card_ringHom_to_integers_eq_finrank p C v O hv Λ).1
  letI : Fintype (Λ →+* O) := Fintype.ofFinite _
  have hsurj := (GlobalTheory.AinfXi.ainf_local_xi_order p C v O hv ε hε).2.2.2.1
  have hl : ∀ σ : Λ →+* O, σ ≠ τ → ∃ l : Λ, σ l ≠ τ l := by
    intro σ h
    by_contra hc
    push_neg at hc
    exact h (RingHom.ext hc)
  classical
  choose! l hl using hl
  choose a ha using fun σ : Λ →+* O => hsurj (σ (l σ))
  let S : Finset (Λ →+* O) := Finset.univ.filter (· ≠ τ)
  let fac : (Λ →+* O) → RL p O Λ := fun σ => (1 : Ainf p O) ⊗ₜ[ℤ_[p]] l σ - a σ ⊗ₜ[ℤ_[p]] (1 : Λ)
  have hfac : ∀ (ρ : Λ →+* O) (f : RL p O Λ →+* O), IsTheta ρ f → ∀ σ, f (fac σ) = ρ (l σ) - σ (l σ) := by
    intro ρ f hf σ
    simp only [fac]
    rw [map_sub, hf, hf, ha, map_one, map_one, one_mul, mul_one]
  refine ⟨∏ σ ∈ S, fac σ, ?_, ?_, ?_⟩
  · intro f hf
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun σ hσ => ?_
    rw [hfac τ f hf σ]
    have hστ : σ ≠ τ := (Finset.mem_filter.mp hσ).2
    exact sub_ne_zero.mpr (hl σ hστ).symm
  · intro σ f hστ hf
    rw [map_prod]
    refine Finset.prod_eq_zero (i := σ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hστ⟩) ?_
    rw [hfac σ f hf σ, sub_self]
  · intro f hf r hr
    apply GlobalTheory.T.relative_lattice_element_property p C v O hv ε hε Λ
    intro σ g hg
    by_cases hστ : σ = τ
    · subst hστ
      rw [eq_of_isTheta_of_isTheta hg hf, map_mul, hr, mul_zero]
    · rw [map_mul, map_prod]
      rw [Finset.prod_eq_zero (i := σ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hστ⟩)
        (by rw [hfac σ g hg σ, sub_self]), zero_mul]
end GlobalTheory.DetInv
