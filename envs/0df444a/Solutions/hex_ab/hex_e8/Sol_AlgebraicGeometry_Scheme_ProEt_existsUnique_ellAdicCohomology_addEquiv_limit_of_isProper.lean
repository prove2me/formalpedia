-- Prove2me | solution 1 for AlgebraicGeometry.Scheme.ProEt.existsUnique_ellAdicCohomology_addEquiv_limit_of_isProper
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-27T07:23:44.888801+00:00
-- url     : https://prove2.me/submissions/ac5eff0c-e409-4a0c-abc2-98411eab2554
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_85.hex_b2.Def_ProEtale_Comparator_Definitions
import Theorems.hex_ae.hex_c7.Thm_AlgebraicGeometry_Scheme_ProEt_existsUnique_ellAdicCohomology_addEquiv_limit_of_finite
import Theorems.hex_b0.hex_4c.Thm_AlgebraicGeometry_Scheme_ProEt_finite_etaleCohomologySystem_of_isProper

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option relaxedAutoImplicit false

universe u
open CategoryTheory Limits Opposite Abelian
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.ProEt

theorem solution (K : Type u) [Field K] [IsSepClosed K] (X : Scheme.{u}) (π : X ⟶ Spec (.of K)) [IsProper π] (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) :
    ∃! e : X.EllAdicCohomology ℓ (i + 1) ≃+
        ↥(limit (EllAdicEtaleComparison.etaleCohomologySystem X ℓ (i + 1))),
      ∀ x, ConcreteCategory.hom (limMap
          (EllAdicEtaleComparison.etaleToProetaleCohomologySystemHom X ℓ (i + 1)))
          (e x) =
        ConcreteCategory.hom
          (EllAdicEtaleComparison.ellAdicCohomologyToLimit X ℓ (i + 1)) x :=
  AlgebraicGeometry.Scheme.ProEt.existsUnique_ellAdicCohomology_addEquiv_limit_of_finite X ℓ i
    (fun n => AlgebraicGeometry.Scheme.ProEt.finite_etaleCohomologySystem_of_isProper K X π ℓ i n)
