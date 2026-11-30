-- Prove2me | solution 1 for WeylAlgebra.nf_surjective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:07:16.659907+00:00
-- url     : https://prove2.me/submissions/11c49eed-88b3-4d37-abc2-2e7e73624599

module
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
public import Definitions.hex_f1.hex_9c.Def_DixJac_Faithful
public import Theorems.hex_89.hex_ed.Thm_WeylAlgebra_nf_C
public import Theorems.hex_74.hex_4b.Thm_P2M_WeylAlgebra___mul_nf_mem_4405c71577c3
public import Theorems.hex_14.hex_ca.Thm_WeylAlgebra_y_mul_nf_mem

set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable {R : Type*} [CommRing R] {σ : Type*}
namespace WeylAlgebra
theorem _root_.solution :
    Function.Surjective (nf : MvPolynomial σ (MvPolynomial σ R) →+ WeylAlgebra R σ) := by
  have key : ∀ w : FreeAlgebra R (σ ⊕ σ), ∀ m ∈ (nf : MvPolynomial σ (MvPolynomial σ R) →+
      WeylAlgebra R σ).range, mkAlgHom R σ w * m ∈ (nf : MvPolynomial σ (MvPolynomial σ R) →+
      WeylAlgebra R σ).range := by
    intro w
    induction w using FreeAlgebra.induction with
    | grade0 r =>
      rintro _ ⟨P, rfl⟩
      rw [AlgHom.commutes, ← (ι R σ).commutes r]
      exact ι_mul_nf_mem _ P
    | grade1 v =>
      rintro _ ⟨P, rfl⟩
      rcases v with i | j
      · have : mkAlgHom R σ (FreeAlgebra.ι R (Sum.inl i)) = ι R σ (X i) := by
          rw [ι_X]; rfl
        rw [this]
        exact ι_mul_nf_mem _ P
      · exact y_mul_nf_mem j P
    | mul a b ha hb =>
      intro m hm
      rw [map_mul, mul_assoc]
      exact ha _ (hb m hm)
    | add a b ha hb =>
      intro m hm
      rw [map_add, add_mul]
      exact AddSubgroup.add_mem _ (ha m hm) (hb m hm)
  intro z
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel R σ) z
  have h1 : (1 : WeylAlgebra R σ) ∈ (nf : MvPolynomial σ (MvPolynomial σ R) →+
      WeylAlgebra R σ).range := ⟨C 1, by rw [nf_C, map_one]⟩
  obtain ⟨P, hP⟩ := key w 1 h1
  exact ⟨P, by rw [hP, mul_one]; rfl⟩
end WeylAlgebra
