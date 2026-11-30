-- Prove2me | solution 1 for P2M_GroundTheory_Arith_SchemeCoh_subsingleton_H_X__21182fd668e8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:03:14.44768+00:00
-- url     : https://prove2.me/submissions/cdbe87b5-7d3a-44b4-b4cb-fb49f1847caf

import Mathlib
import Definitions.hex_42.hex_28.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_GlobalGen
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
import Definitions.hex_06.hex_c4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ModulesAbExact
import Definitions.hex_8c.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_SheafH
import Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
import Definitions.hex_9b.hex_13.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_SerrePAux
import Theorems.hex_46.hex_a5.Thm_GroundTheory_Arith_SchemeCoh_shortExact_abSC
import Theorems.hex_78.hex_53.Thm_P2M_GroundTheory_Arith_SchemeCoh_H_exact__598dfd24061d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
variable {X : Scheme.{u}}
  [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})]
  (A : Type*) [CommRing A] [Algebra A Γ(X, ⊤)]
  {S : ShortComplex X.Modules} (hS : S.ShortExact)
include hS
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (p : ℕ) [Subsingleton (Sheaf.H.{w'} (modulesAb S.X₂) p)]
    [Subsingleton (Sheaf.H.{w'} (modulesAb S.X₁) (p + 1))] :
    Subsingleton (Sheaf.H.{w'} (modulesAb S.X₃) p) := by
  have key : ∀ y : Sheaf.H.{w'} (modulesAb S.X₃) p, y = 0 := fun y => by
    have : Subsingleton (Sheaf.H.{w'} (abSC S).X₁ (p + 1)) :=
      ‹Subsingleton (Sheaf.H.{w'} (modulesAb S.X₁) (p + 1))›
    obtain ⟨x, hx⟩ := H.exact₃ (shortExact_abSC hS) rfl y (Subsingleton.elim _ _)
    have : Subsingleton (Sheaf.H.{w'} (abSC S).X₂ p) := ‹Subsingleton (Sheaf.H.{w'} (modulesAb S.X₂) p)›
    rw [← hx, Subsingleton.elim x 0, map_zero]
    rfl
  exact ⟨fun y z => (key y).trans (key z).symm⟩
end GroundTheory.Arith.SchemeCoh
