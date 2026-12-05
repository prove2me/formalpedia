-- Prove2me | solution 1 for WeilConjectures.Etale.finiteChart_modelTrace_corner
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T10:14:23.057572+00:00
-- url     : https://prove2.me/submissions/53258e43-4073-403d-866d-502785cd3a54

import Mathlib
import Theorems.hex_59.hex_9d.Thm_WeilConjectures_Etale_modelTraceLevels_comp_finite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finiteChart_modelTrace_corner`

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

set_option maxRecDepth 8192 in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency.types false in

/-- Model traces through the finite chart corner, natural form -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (d : ℕ) {W W' : Scheme.{0}} [TopologicalSpace.NoetherianSpace W]
    [TopologicalSpace.NoetherianSpace W']
    (b : W' ⟶ W) [Flat b] [LocallyOfFinitePresentation b] [LocallyQuasiFinite b]
    (m : Model b) [IsFinite m.p] (hm : LocallyProjective K m.p)
    {f : W ⟶ Spec (.of K)} (c : Model f) (hc : LocallyProjective K c.p)
    (hdf : ∀ s : Spec (.of K), topologicalKrullDim ↥(f.base ⁻¹' {s}) ≤ d)
    (c' : Model (b ≫ f)) (hc' : LocallyProjective K c'.p)
    (u : W ⟶ Spec (.of (MvPolynomial (Fin d) K))) [Flat u] [LocallyOfFinitePresentation u]
    [LocallyQuasiFinite u]
    (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = f)
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (a' : Model (b ≫ u)) [IsFinite a'.p] (ha' : LocallyProjective K a'.p)
    :
    modelTraceLevels ℓ hℓ d c' hc' (b ≫ u) (by rw [Category.assoc, hu]) a' ha' =
      Functor.whiskerLeft (CurveTr.Dsh ℓ W' ⋙ shriek c'.j) (cohomologyAsHigherSectionsNatIso c'.p (2 * d)).hom ≫
      (Functor.associator ((CurveTr.Dsh ℓ W') ⋙ (shriek c'.j)) (higherDirectImage c'.p (2 * d)) (terminalEvaluation (Spec (.of K)))).inv ≫
      Functor.whiskerRight (Functor.associator (CurveTr.Dsh ℓ W') (shriek c'.j) (higherDirectImage c'.p (2 * d))).hom (terminalEvaluation (Spec (.of K))) ≫
      Functor.whiskerRight (finiteChartCorner ℓ hℓ K d b m hm c hc hdf rfl c' hc').hom
        (terminalEvaluation (Spec (.of K))) ≫
      Functor.whiskerRight (Functor.whiskerLeft (CurveTr.Dsh ℓ W') (Functor.associator (RfShriek.higher m.j m.p 0) (shriek c.j) (higherDirectImage c.p (2 * d))).inv) (terminalEvaluation (Spec (.of K))) ≫
      Functor.whiskerRight (Functor.associator (CurveTr.Dsh ℓ W') ((RfShriek.higher m.j m.p 0) ⋙ (shriek c.j)) (higherDirectImage c.p (2 * d))).inv (terminalEvaluation (Spec (.of K))) ≫
      (Functor.associator ((CurveTr.Dsh ℓ W') ⋙ ((RfShriek.higher m.j m.p 0) ⋙ (shriek c.j))) (higherDirectImage c.p (2 * d)) (terminalEvaluation (Spec (.of K)))).hom ≫
      Functor.whiskerLeft (CurveTr.Dsh ℓ W' ⋙ RfShriek.higher m.j m.p 0 ⋙ shriek c.j)
        (cohomologyAsHigherSectionsNatIso c.p (2 * d)).inv ≫
      (Functor.associator (CurveTr.Dsh ℓ W') ((RfShriek.higher m.j m.p 0) ⋙ (shriek c.j)) (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology c.P) (2 * d))).hom ≫
      Functor.whiskerLeft (CurveTr.Dsh ℓ W') (Functor.associator (RfShriek.higher m.j m.p 0) (shriek c.j) (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology c.P) (2 * d))).hom ≫
      (Functor.associator (CurveTr.Dsh ℓ W') (RfShriek.higher m.j m.p 0) ((shriek c.j) ⋙ (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology c.P) (2 * d)))).inv ≫
      Functor.whiskerRight (Functor.associator (CurveTr.Lseq ℓ) (constantSheaf (smallEtaleSiteTopology W') Ab.{1}) (RfShriek.higher m.j m.p 0)).hom
        ((shriek c.j) ⋙ (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology c.P) (2 * d))) ≫
      Functor.whiskerRight (Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst m))
        (shriek c.j ⋙ Sheaf.functorH.{1, 1} (smallEtaleSiteTopology c.P) (2 * d)) ≫
      modelTraceLevels ℓ hℓ d c hc u hu a ha := by
  refine NatTrans.ext (funext fun ν ↦ ?_)
  rw [modelTraceLevels_comp_finite ℓ hℓ d b m hm c hc hdf c' hc' u hu a ha a' ha' ν]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

end WeilConjectures.Etale
end

end
