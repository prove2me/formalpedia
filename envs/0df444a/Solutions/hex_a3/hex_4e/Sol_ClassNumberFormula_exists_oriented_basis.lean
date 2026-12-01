-- Prove2me | solution 1 for ClassNumberFormula.exists_oriented_basis
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-30T19:05:05.121161+00:00
-- url     : https://prove2.me/submissions/451333b7-b4df-4068-9f71-91a1b98ca889

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace
open ClassNumberFormula



theorem solution (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (b : Module.Basis (Fin 2) ℤ (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))))
    {I : Ideal (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))} (hI : I ≠ 0) :
    ∃ e : Module.Basis (Fin 2) ℤ I, BinaryQuadForm.OrientedBasis m b e := by
  classical
  have hI' : I ≠ ⊥ := hI
  let e := Ideal.selfBasis b I hI'
  have habs := Ideal.natAbs_det_basis_change b I e
  rw [Module.Basis.det_apply] at habs
  have hM : ∀ (e' : Module.Basis (Fin 2) ℤ I),
      Matrix.det (fun i j => b.repr (e' j : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) i)
        = (b.toMatrix ((↑) ∘ e')).det := by
    intro e'; rfl
  rcases Int.natAbs_eq (b.toMatrix ((↑) ∘ e)).det with h | h
  · refine ⟨e, ?_⟩
    unfold BinaryQuadForm.OrientedBasis
    rw [hM, h, habs]
  · have hw : ∀ i, IsUnit (![(-1 : ℤ), 1] i) := by
      intro i; fin_cases i <;> simp
    have hD : (Ideal.absNorm I : ℤ) = -(b.toMatrix ((↑) ∘ e)).det := by
      rw [← habs]; omega
    refine ⟨e.isUnitSMul hw, ?_⟩
    unfold BinaryQuadForm.OrientedBasis
    rw [hM, hD, Matrix.det_fin_two, Matrix.det_fin_two]
    simp [Module.Basis.toMatrix_apply, Module.Basis.isUnitSMul_apply]
    ring
