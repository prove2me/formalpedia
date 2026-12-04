-- Prove2me | solution 1 for AlgebraicGeometry.Scheme.exists_finite_etale_units_torsion_model_of_smoothProperCurve
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @tomasz
-- created : 2026-12-03T12:38:45.395154+00:00
-- url     : https://prove2.me/submissions/a2916922-77d6-4099-a709-c94d8b300c5d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_24.hex_40.Def_AlgebraicGeometry_EtaleKummerRestriction
import Theorems.hex_3c.hex_68.Thm_AlgebraicGeometry_Scheme_hasJacobianPointModel_of_smoothProperCurve

noncomputable section

section



end

section
open PhilipponKummerSequence (units)

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

theorem solution
    (K E : Type u) [Field K] [IsAlgClosed K] [Field E] [IsAlgClosed E] (φ : K →+* E)
    {X T : Scheme.{u}} [IsIntegral X] (r : X ⟶ Spec (.of K)) [IsProper r] [Smooth r]
    (hdim : topologicalKrullDim X = 1) (s : T ⟶ Spec (.of E)) (a : T ⟶ X)
    (h : IsPullback s a (Spec.map (CommRingCat.ofHom φ)) r)
    (p : ℕ) (hp : p.Prime) (hinv : (p : K) ≠ 0) :
    letI : Algebra K E := φ.toAlgebra
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra K A) (_ : Module.Finite K A),
      Nonempty ({x : (units X).H 1 // p • x = 0} ≃ (A →ₐ[K] K)) ∧
      Nonempty ({x : (units T).H 1 // p • x = 0} ≃ (A →ₐ[K] E)) := by
  let : Algebra K E := φ.toAlgebra
  exact PhilipponJacobianPicardReduction.exists_finite_torsion_model r s a h
    (AlgebraicGeometry.Scheme.hasJacobianPointModel_of_smoothProperCurve K r hdim) p hinv
end

