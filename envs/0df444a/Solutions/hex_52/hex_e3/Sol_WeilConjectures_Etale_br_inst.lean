-- Prove2me | solution 1 for WeilConjectures.Etale.br_inst
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T00:29:10.287137+00:00
-- url     : https://prove2.me/submissions/b32c7046-539d-4b4e-b6fb-4dbf52c1cbf9

import Mathlib
import Definitions.hex_43.hex_77.Def_WeilConjectures_PoincareDuality_TraceFKChartTopGlobalSections
import Definitions.hex_4f.hex_cd.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceFiniteModelApp
import Theorems.hex_2e.hex_29.Thm_WeilConjectures_Etale_finiteChartCorner_heq_lerayShriekCorner
import Theorems.hex_00.hex_af.Thm_WeilConjectures_Etale_specMap_algebraMap_eq_specAlgebraMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.br_inst`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.Etale.TorsionColim
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

set_option backward.isDefEq.respectTransparency.types false in

/-- Unfolding the finite chart corner as a Leray corner -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {X W W' : Scheme.{0}} (g : X ⟶ Spec (.of K)) [IsProper g]
    (hproj : LocallyProjective K g) (d : ℕ) (ι : W ⟶ X) [IsOpenImmersion ι] (ι' : W' ⟶ X) [IsOpenImmersion ι']
    (b : W' ⟶ W) [IsFinite b] [Flat b] [LocallyOfFinitePresentation b]
    [TopologicalSpace.NoetherianSpace W] [TopologicalSpace.NoetherianSpace W'] (hbproj : LocallyProjective K b)
    (hdf : ∀ s : Spec (.of K), topologicalKrullDim ↥((ι ≫ g).base ⁻¹' {s}) ≤ d)
    (hfac : (𝟙 W' ≫ ι') ≫ g = ((𝟙 W' ≫ b) ≫ ι) ≫ g) (fac'' : (𝟙 W' ≫ ι') ≫ g = (𝟙 W' ≫ b) ≫ ι ≫ g)
    [LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K K)))]
    (hS : IsUnit (ℓ : Γ(Spec (.of K), ⊤))) (ν : ℕ) :
    haveI : ∀ x, ((lerayShriekAb (𝟙 W') b).obj ((CurveTr.Dsh ℓ W' ⋙ DerivedCategory.Plus.singleFunctor _ 0).obj x)).IsLE
        ((2 * 0 : ℕ) : ℤ) := fun x => finiteFirst_isLE_first ℓ (𝟙 W') b x
    haveI : IsFinite (openFiniteModel (𝟙 W') b).p := (inferInstance : IsFinite b)
    haveI : LocallyQuasiFinite (𝟙 W' ≫ b) := inferInstance
    HEq ((terminalEvaluation (Spec (.of K))).map ((lerayShriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K K))) (𝟙 W' ≫ ι') g ι g (𝟙 W') b hproj hproj
          hbproj hfac d 0 ℓ hdf hS (CurveTr.Dsh ℓ W') (constantLevelComplex_isLevel ℓ W')
          (fun x y => constantLevelShriek_isPrimary ℓ (𝟙 W') b x y)).hom.app ν))
      ((terminalEvaluation (Spec (.of K))).map ((finiteChartCorner ℓ hℓ K d (𝟙 W' ≫ b) (openFiniteModel (𝟙 W') b) hbproj ({ P := X, j := ι, p := g, fac := rfl } : Model (ι ≫ g)) hproj hdf rfl
        ({ P := X, j := 𝟙 W' ≫ ι', p := g, fac := fac'' } : Model ((𝟙 W' ≫ b) ≫ ι ≫ g)) hproj).hom.app ν)) := by
  haveI : ∀ x, ((lerayShriekAb (𝟙 W') b).obj ((CurveTr.Dsh ℓ W' ⋙ DerivedCategory.Plus.singleFunctor _ 0).obj x)).IsLE
      ((2 * 0 : ℕ) : ℤ) := fun x => finiteFirst_isLE_first ℓ (𝟙 W') b x
  haveI : IsFinite (openFiniteModel (𝟙 W') b).p := (inferInstance : IsFinite b)
  haveI : LocallyQuasiFinite (𝟙 W' ≫ b) := inferInstance
  have hk := (finiteChartCorner_heq_lerayShriekCorner ℓ hℓ K d (𝟙 W' ≫ b) (openFiniteModel (𝟙 W') b) hbproj
    ({ P := X, j := ι, p := g, fac := rfl } : Model (ι ≫ g)) hproj hdf rfl
    ({ P := X, j := 𝟙 W' ≫ ι', p := g, fac := fac'' } : Model ((𝟙 W' ≫ b) ≫ ι ≫ g)) hproj
    (Spec.map (CommRingCat.ofHom (algebraMap K K))) (specMap_algebraMap_eq_specAlgebraMap K) X X W' rfl rfl rfl
    (𝟙 W' ≫ ι') HEq.rfl g HEq.rfl ι HEq.rfl g HEq.rfl (𝟙 W') HEq.rfl b HEq.rfl
    hproj hproj hbproj hfac hdf hS (terminalEvaluation (Spec (.of K))) ν)
  exact hk

end WeilConjectures.Etale
end

end
