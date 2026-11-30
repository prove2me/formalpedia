-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Semi.Rosenlicht.torusGamma_const
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T03:51:14.1363+00:00
-- url     : https://prove2.me/submissions/c761a697-26a0-4149-af57-2f23d98b6e37

import Definitions.hex_fc.hex_42.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_SplitTori_SplitTorusIsCommMonObjSt
import Definitions.hex_f0.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsaRos
import Definitions.hex_4c.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_Torus2GammaBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
universe u
namespace ReciprocityTheory.ChartRestriction.G.Semi
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.Obj MonObj TensorProduct
open AddMonoidAlgebra
namespace Rosenlicht
private theorem comp_appTop_lemma {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).appTop = g.appTop ≫ f.appTop := by
  first
  | rfl
  | (simp; done)
  | exact Scheme.Hom.comp_appTop f g
section
variable {S : Scheme.{u}}
end
section
variable (K : Type u) [Field K] (X : Type u) [AddCommGroup X]
attribute [local instance] zuAlgebra
open scoped AlgebraMonoidAlgebra
end
section
variable (K : Type u) [Field K] (X : Type u) [AddCommGroup X]
end
section
variable (K : Type u) [Field K] (X : Type u) [AddCommGroup X]
end
end Rosenlicht
end ReciprocityTheory.ChartRestriction.G.Semi
end

set_option autoImplicit false
universe u
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.Obj MonObj TensorProduct
open AddMonoidAlgebra
open ReciprocityTheory.ChartRestriction.G.Semi.Rosenlicht
variable (K : Type u) [Field K] (X : Type u) [AddCommGroup X]
attribute [local instance] zuAlgebra
open scoped AlgebraMonoidAlgebra
namespace ReciprocityTheory.ChartRestriction.G.Semi.Rosenlicht
theorem _root_.solution (c : Γ(Spec (.of K), ⊤)) :
    (torusGamma K X).hom ((splitTorus (Spec (.of K)) X).hom.appTop.hom c) =
      single 0 ((Scheme.ΓSpecIso (.of K)).hom.hom c) := by
  have key : (splitTorus (Spec (.of K)) X).hom.appTop ≫ (torusIso K X).hom.appTop =
      ((torusIso K X).hom ≫ (splitTorus (Spec (.of K)) X).hom).appTop := (comp_appTop_lemma _ _).symm
  have e1 : (splitTorus (Spec (.of K)) X).hom.appTop ≫ torusGamma K X =
      (Scheme.ΓSpecIso (.of K)).hom ≫ CommRingCat.ofHom (algebraMap K (AddMonoidAlgebra K X)) := by
    rw [torusGamma, ← Category.assoc, key, torusIso_hom_hom, Scheme.ΓSpecIso_naturality]
  refine (congrArg (fun φ => φ.hom c) e1).trans ?_
  first
  | (simp; done)
  | (simp [AddMonoidAlgebra.coe_algebraMap]; done)
end ReciprocityTheory.ChartRestriction.G.Semi.Rosenlicht
