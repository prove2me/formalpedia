-- Prove2me | solution 1 for UpperTheory.equiv_of_constant_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:56:50.246151+00:00
-- url     : https://prove2.me/submissions/07ab5cad-94a6-4573-83da-7b84d0c4f31a

import Mathlib
import Definitions.hex_24.hex_69.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BothToSecondRelation
import Definitions.hex_f3.hex_0e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EquivOfConstantSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut UpperTheory.Aff
namespace UpperTheory.SimplicialRelations
open SimplicialObject Simplicial
private theorem qi_of_ed (R : Type) [CommRing R] (A : SimplicialObject.Augmented PSh)
    (ed : Augmented.ExtraDegeneracy A) :
    QuasiIso ((chainsN R).map (X := A.left) (Y := disc.obj A.right) A.hom) := by
  let W := (Augmented.whiskering PSh (Shv R)).obj (free R)
  let φ : A ⟶ Augmented.const.obj A.right :=
    { left := A.hom, right := 𝟙 _, w := by
        change A.hom ≫ 𝟙 _ = A.hom ≫ (SimplicialObject.const PSh).map (𝟙 _)
        rw [CategoryTheory.Functor.map_id] }
  have h1 := (ed.map (free R)).homotopyEquiv.quasiIso_hom
  have h2 := ((Augmented.ExtraDegeneracy.const A.right).map (free R)).homotopyEquiv.quasiIso_hom
  have nat := (AlgebraicTopology.AlternatingFaceMapComplex.ε (C := Shv R)).naturality (W.map φ)
  have hp : (Augmented.point ⋙ ChainComplex.single₀ _).map (W.map φ) = 𝟙 _ := by
    change (ChainComplex.single₀ _).map ((free R).map (𝟙 A.right)) = 𝟙 _
    rw [(free R).map_id, CategoryTheory.Functor.map_id]
  rw [hp] at nat
  have nat' := nat.trans (Category.comp_id (AlgebraicTopology.AlternatingFaceMapComplex.ε.app (W.obj A)))
  haveI : QuasiIso (AlgebraicTopology.AlternatingFaceMapComplex.ε.app (W.obj (Augmented.const.obj A.right))) := h2
  have key : QuasiIso ((Augmented.drop ⋙ AlgebraicTopology.alternatingFaceMapComplex (Shv R)).map (W.map φ) ≫
      AlgebraicTopology.AlternatingFaceMapComplex.ε.app (W.obj (Augmented.const.obj A.right))) := by
    rw [nat']; exact h1
  exact (quasiIso_iff_comp_right _ (AlgebraicTopology.AlternatingFaceMapComplex.ε.app
    (W.obj (Augmented.const.obj A.right)))).1 key
variable {X M : RF} (ρ : X.Hom M) (hc : ρ.Const)
  (hr : ∀ {A : Type} [CommRing A] {x y : X.obj A}, ρ.app A x = ρ.app A y → X.rel x y)
  (γ : M.Hom X) (hγ : ∀ {A : Type} [CommRing A] (m : M.obj A), ρ.app A (γ.app A m) = m)
end UpperTheory.SimplicialRelations
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut UpperTheory.Aff
namespace UpperTheory
theorem _root_.solution :
    A1 → ∀ (R : Type) [CommRing R] (F : Shv R) {X M : RF} (ρ : X.Hom M) (hc : ρ.Const), (∀ {A : Type} [CommRing A] {x y : X.obj A}, ρ.app A x = ρ.app A y → X.rel x y) → ∀ γ : M.Hom X, (∀ {A : Type} [CommRing A] (m : M.obj A), ρ.app A (γ.app A m) = m) → Eqv R (CN.proj ρ hc) F := by
  intro hA R _ F X M ρ hc hr γ hγ n
  have q : QuasiIso ((chainsN R).map (CN.proj ρ hc)) :=
    UpperTheory.SimplicialRelations.qi_of_ed R (UpperTheory.SimplicialRelations.augOf ρ hc) (UpperTheory.SimplicialRelations.edOf ρ hc hr γ hγ)
  have q2 : QuasiIso ((chains R).map (CN.proj ρ hc)) := by
    change QuasiIso (HomologicalComplex.extendMap ((chainsN R).map (CN.proj ρ hc)) ComplexShape.embeddingDownNat)
    infer_instance
  exact hA R ((chains R).map (CN.proj ρ hc)) F n
end UpperTheory
