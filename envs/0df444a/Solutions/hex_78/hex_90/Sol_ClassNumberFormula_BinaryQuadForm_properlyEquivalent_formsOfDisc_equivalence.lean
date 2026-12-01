-- Prove2me | solution 1 for ClassNumberFormula.BinaryQuadForm.properlyEquivalent_formsOfDisc_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-30T18:37:11.42864+00:00
-- url     : https://prove2.me/submissions/8e476d6f-02c9-4977-8467-ddcbf5d87847

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace
open ClassNumberFormula

private lemma comp_one' (f : BinaryQuadForm) : f.comp 1 = f := by
  ext <;> simp [BinaryQuadForm.comp]

private lemma comp_mul' (f : BinaryQuadForm)
    (γ δ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : (f.comp γ).comp δ = f.comp (γ * δ) := by
  ext <;> simp [BinaryQuadForm.comp, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem solution (d : ℤ) :
    Equivalence (fun f g : FormsOfDisc d => BinaryQuadForm.ProperlyEquivalent f.1 g.1) := by
  refine ⟨fun f => ⟨1, comp_one' f.1⟩, ?_, ?_⟩
  · rintro f g ⟨γ, h⟩
    exact ⟨γ⁻¹, by rw [← h, comp_mul', mul_inv_cancel, comp_one']⟩
  · rintro f g k ⟨γ, h1⟩ ⟨δ, h2⟩
    exact ⟨γ * δ, by rw [← comp_mul', h1, h2]⟩
