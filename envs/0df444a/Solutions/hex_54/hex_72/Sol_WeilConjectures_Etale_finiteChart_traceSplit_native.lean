-- Prove2me | solution 1 for WeilConjectures.Etale.finiteChart_traceSplit_native
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T08:05:48.641582+00:00
-- url     : https://prove2.me/submissions/135b0813-c85f-4457-92e5-65a2f4745a6b

import Mathlib
import Definitions.hex_0d.hex_ae.Def_WeilConjectures_Etale_O4e8mtiotaHeavy1
import Definitions.hex_3b.hex_7a.Def_WeilConjectures_Etale_O4e8mtiotaHeavy2
import Definitions.hex_cf.hex_af.Def_WeilConjectures_Etale_O4e8shEqHeavy1
import Theorems.hex_30.hex_4d.Thm_WeilConjectures_Etale_finiteChart_modelTrace_corner_const
import Theorems.hex_90.hex_a5.Thm_WeilConjectures_Etale_finiteCorner_globalSections_HFinite
import Theorems.hex_04.hex_41.Thm_WeilConjectures_Etale_o4e8_locallyProjective

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finiteChart_traceSplit_native`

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

set_option Elab.async false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency.types false in

/-- Splitting of the trace on a chart, native levels -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {X : Scheme.{0}} (g : X ⟶ Spec (.of K)) [IsProper g]
    (hproj : LocallyProjective K g) (d : ℕ) [SmoothOfRelativeDimension d g]
    (f : X ⟶ X) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] (hf : f ≫ g = g) (ν : ℕ)
    {W W' : Scheme.{0}} (ι : W ⟶ X) [IsOpenImmersion ι] (ι' : W' ⟶ X) [IsOpenImmersion ι']
    (D : ChartDatum K d (𝟙 X) g ι) (b : W' ⟶ W) [IsFinite b] [Flat b] [LocallyOfFinitePresentation b]
    [TopologicalSpace.NoetherianSpace W'] (hpb : IsPullback ι' b f ι)
    (a' : Model (b ≫ D.u)) [IsFinite a'.p] (ha' : LocallyProjective K a'.p)
    (hu : D.u ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = ι ≫ g)
    (fac'' : (𝟙 W' ≫ ι') ≫ g = (𝟙 W' ≫ b) ≫ ι ≫ g) (afac : a'.j ≫ a'.p = (𝟙 W' ≫ b) ≫ D.u) :
    haveI : TopologicalSpace.NoetherianSpace W := D.noeth
    haveI : IsFinite (openFiniteModel (𝟙 W') b).p := (inferInstance : IsFinite b)
    haveI : LocallyQuasiFinite (𝟙 W' ≫ b) := inferInstance
    ∃ C : (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).obj ((shriek (𝟙 W' ≫ ι')).obj ((CurveTr.Dsh ℓ W').obj ν)) ⟶
        (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).obj ((shriek ι).obj ((RfShriek.higher (𝟙 W') b 0).obj ((CurveTr.Dsh ℓ W').obj ν))),
      C ≫ (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).map ((sq10Exchange (𝟙 W') ι' b f ι hpb).app ((CurveTr.Dsh ℓ W').obj ν)) =
        o4e8HF f ((shriek (𝟙 W' ≫ ι')).obj ((CurveTr.Dsh ℓ W').obj ν)) d ∧
      C ≫ o4e8Qι d ι b ((CurveTr.Lseq ℓ).obj ν) ≫ o4e8mtι ℓ hℓ d g hproj ι D hu ν =
      o4e8mtι' ℓ hℓ d g hproj ι D ι' b a' ha' hu fac'' afac ν := by
  haveI : TopologicalSpace.NoetherianSpace W := D.noeth
  have hbproj : LocallyProjective K b := WeilConjectures.Etale.o4e8_locallyProjective K (ι ≫ g) b
  have hfproj : LocallyProjective K f := WeilConjectures.Etale.o4e8_locallyProjective K g f
  haveI : SmoothOfRelativeDimension d (ι ≫ g) := by
    simpa using (inferInstance : SmoothOfRelativeDimension (0 + d) (ι ≫ g))
  have hdf : ∀ s : Spec (.of K), topologicalKrullDim ↥((ι ≫ g).base ⁻¹' {s}) ≤ d := fun s =>
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le (ι ≫ g) d s
  have fac' : (𝟙 W' ≫ ι') ≫ g = b ≫ ι ≫ g := by
    calc (𝟙 W' ≫ ι') ≫ g = ι' ≫ (f ≫ g) := by rw [hf, Category.id_comp]
      _ = b ≫ ι ≫ g := by rw [← Category.assoc, hpb.w, Category.assoc]
  haveI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K K))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hS : IsUnit (ℓ : Γ(Spec (.of K), ⊤)) := isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K K))) ℓ hℓ
  have hfac : (𝟙 W' ≫ ι') ≫ g = ((𝟙 W' ≫ b) ≫ ι) ≫ g := by rw [fac', Category.id_comp, Category.assoc]
  haveI : ∀ x, ((lerayShriekAb (𝟙 W') b).obj ((CurveTr.Dsh ℓ W' ⋙ DerivedCategory.Plus.singleFunctor _ 0).obj x)).IsLE
      ((2 * 0 : ℕ) : ℤ) := fun x => finiteFirst_isLE_first ℓ (𝟙 W') b x
  haveI : IsNoetherianRing K := inferInstance

  have hg := finiteCorner_globalSections_HFinite ℓ (𝟙 W') ι' f hfproj b ι g hpb (𝟙 W' ≫ ι') rfl g hf
    hproj hproj hbproj hfac d hdf hS ν
  have h0 : (WeilConjectures.TraceFormula.Additivity.shriekEqIso (rfl : 𝟙 W' ≫ ι' = 𝟙 W' ≫ ι')).hom.app
      ((CurveTr.Dsh ℓ W').obj ν) = 𝟙 _ := rfl
  have key : (lerayShriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K K))) (𝟙 W' ≫ ι') g ι g (𝟙 W') b hproj hproj
          hbproj hfac d 0 ℓ hdf hS (CurveTr.Dsh ℓ W') (constantLevelComplex_isLevel ℓ W')
          (fun x y => constantLevelShriek_isPrimary ℓ (𝟙 W') b x y)).hom.app ν ≫
      (higherDirectImage g (2 * d)).map ((sq10Exchange (𝟙 W') ι' b f ι hpb).app ((CurveTr.Dsh ℓ W').obj ν) ≫
        (smallEtalePushforward f).map ((WeilConjectures.TraceFormula.Additivity.shriekEqIso
          (rfl : 𝟙 W' ≫ ι' = 𝟙 W' ≫ ι')).hom.app ((CurveTr.Dsh ℓ W').obj ν))) =
      (lerayShriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K K))) (𝟙 W' ≫ ι') g ι g (𝟙 W') b hproj hproj
          hbproj hfac d 0 ℓ hdf hS (CurveTr.Dsh ℓ W') (constantLevelComplex_isLevel ℓ W')
          (fun x y => constantLevelShriek_isPrimary ℓ (𝟙 W') b x y)).hom.app ν ≫ (higherDirectImage g (2 * d)).map ((sq10Exchange (𝟙 W') ι' b f ι hpb).app ((CurveTr.Dsh ℓ W').obj ν)) := by
    rw [h0, CategoryTheory.Functor.map_id]
    exact congrArg (_ ≫ ·) (congrArg _ (Category.comp_id _))
  have hgm : (cohomologyAsHigherSectionsNatIso g (2 * d)).hom.app ((shriek (𝟙 W' ≫ ι')).obj ((CurveTr.Dsh ℓ W').obj ν)) ≫
      (terminalEvaluation (Spec (.of K))).map ((lerayShriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K K))) (𝟙 W' ≫ ι') g ι g (𝟙 W') b hproj hproj
          hbproj hfac d 0 ℓ hdf hS (CurveTr.Dsh ℓ W') (constantLevelComplex_isLevel ℓ W')
          (fun x y => constantLevelShriek_isPrimary ℓ (𝟙 W') b x y)).hom.app ν ≫ (higherDirectImage g (2 * d)).map ((sq10Exchange (𝟙 W') ι' b f ι hpb).app ((CurveTr.Dsh ℓ W').obj ν))) =
      o4e8HF f ((shriek (𝟙 W' ≫ ι')).obj ((CurveTr.Dsh ℓ W').obj ν)) d ≫
        (cohomologyAsHigherSectionsNatIso g (2 * d)).hom.app ((smallEtalePushforward f).obj ((shriek (𝟙 W' ≫ ι')).obj ((CurveTr.Dsh ℓ W').obj ν))) := by
    ext z
    exact (congrArg (fun φ => (terminalEvaluation (Spec (.of K))).map φ ((cohomologyAsHigherSectionsNatIso g (2 * d)).hom.app ((shriek (𝟙 W' ≫ ι')).obj ((CurveTr.Dsh ℓ W').obj ν)) z)) key).symm.trans
      (hg z)
  have nat : (cohomologyAsHigherSectionsNatIso g (2 * d)).inv.app ((shriek ι).obj ((RfShriek.higher (𝟙 W') b 0).obj ((CurveTr.Dsh ℓ W').obj ν))) ≫
      (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).map ((sq10Exchange (𝟙 W') ι' b f ι hpb).app ((CurveTr.Dsh ℓ W').obj ν)) =
      (terminalEvaluation (Spec (.of K))).map ((higherDirectImage g (2 * d)).map ((sq10Exchange (𝟙 W') ι' b f ι hpb).app ((CurveTr.Dsh ℓ W').obj ν))) ≫
        (cohomologyAsHigherSectionsNatIso g (2 * d)).inv.app ((smallEtalePushforward f).obj ((shriek (𝟙 W' ≫ ι')).obj ((CurveTr.Dsh ℓ W').obj ν))) :=
    ((cohomologyAsHigherSectionsNatIso g (2 * d)).inv.naturality ((sq10Exchange (𝟙 W') ι' b f ι hpb).app ((CurveTr.Dsh ℓ W').obj ν))).symm
  have P1 : ((cohomologyAsHigherSectionsNatIso g (2 * d)).hom.app ((shriek (𝟙 W' ≫ ι')).obj ((CurveTr.Dsh ℓ W').obj ν)) ≫ (terminalEvaluation (Spec (.of K))).map ((lerayShriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K K))) (𝟙 W' ≫ ι') g ι g (𝟙 W') b hproj hproj
          hbproj hfac d 0 ℓ hdf hS (CurveTr.Dsh ℓ W') (constantLevelComplex_isLevel ℓ W')
          (fun x y => constantLevelShriek_isPrimary ℓ (𝟙 W') b x y)).hom.app ν) ≫
      (cohomologyAsHigherSectionsNatIso g (2 * d)).inv.app ((shriek ι).obj ((RfShriek.higher (𝟙 W') b 0).obj ((CurveTr.Dsh ℓ W').obj ν)))) ≫
      (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).map ((sq10Exchange (𝟙 W') ι' b f ι hpb).app ((CurveTr.Dsh ℓ W').obj ν)) = o4e8HF f ((shriek (𝟙 W' ≫ ι')).obj ((CurveTr.Dsh ℓ W').obj ν)) d := by
    rw [Category.assoc, Category.assoc, nat, ← Category.assoc ((terminalEvaluation (Spec (.of K))).map _),
      ← Functor.map_comp, ← Category.assoc, hgm, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

  refine ⟨(cohomologyAsHigherSectionsNatIso g (2 * d)).hom.app ((shriek (𝟙 W' ≫ ι')).obj ((CurveTr.Dsh ℓ W').obj ν)) ≫ (terminalEvaluation (Spec (.of K))).map ((lerayShriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K K))) (𝟙 W' ≫ ι') g ι g (𝟙 W') b hproj hproj
          hbproj hfac d 0 ℓ hdf hS (CurveTr.Dsh ℓ W') (constantLevelComplex_isLevel ℓ W')
          (fun x y => constantLevelShriek_isPrimary ℓ (𝟙 W') b x y)).hom.app ν) ≫
      (cohomologyAsHigherSectionsNatIso g (2 * d)).inv.app ((shriek ι).obj ((RfShriek.higher (𝟙 W') b 0).obj ((CurveTr.Dsh ℓ W').obj ν))), P1, ?_⟩
  have hk := ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
    (finiteChart_modelTrace_corner_const ℓ hℓ g hproj d ι ι' b hbproj D.u hu D.a D.ha a' ha' hdf hfac fac'' afac hS ν)))
  exact hk

end WeilConjectures.Etale
end

end
