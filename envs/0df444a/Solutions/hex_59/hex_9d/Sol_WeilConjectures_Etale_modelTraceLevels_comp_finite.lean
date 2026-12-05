-- Prove2me | solution 1 for WeilConjectures.Etale.modelTraceLevels_comp_finite
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T08:39:11.778483+00:00
-- url     : https://prove2.me/submissions/48958363-e266-4b94-be17-0ea99631fb05

import Mathlib
import Definitions.hex_31.hex_e0.Def_WeilConjectures_Etale_ChartDatum_RecOnHeavy
import Theorems.hex_4c.hex_72.Thm_WeilConjectures_Etale_relativeChartAt_comp_finite_corner

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.modelTraceLevels_comp_finite`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

private theorem k_read (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (d : ℕ) {W : Scheme.{0}} {f : W ⟶ Spec (.of K)} (c : Model f)
    (hc : LocallyProjective K c.p)
    (u : W ⟶ Spec (.of (MvPolynomial (Fin d) K))) [Flat u] [LocallyOfFinitePresentation u]
    [LocallyQuasiFinite u] [TopologicalSpace.NoetherianSpace W]
    (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = f)
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p) (ν : ℕ) :
    (modelTraceLevels ℓ hℓ d c hc u hu a ha).app ν =
      (cohomologyAsHigherSectionsNatIso c.p (2 * d)).hom.app ((shriek c.j).obj ((CurveTr.Dsh ℓ W).obj ν)) ≫
        (terminalEvaluation (Spec (.of K))).map
          ((relativeChartAt ℓ hℓ K d u a ha (relativePolynomialModel K K d)
            (relativePolynomialModel_locallyProjective K K d) hu c hc).app ν) ≫
        (pointConstantSectionsNatIso K).hom.app ((CurveTr.Lseq ℓ).obj ν) := by
  simp only [modelTraceLevels, NatTrans.comp_app, Iso.trans_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Iso.symm_hom, Functor.associator_inv_app, Functor.associator_hom_app,
    Functor.whiskerRight_app, Functor.rightUnitor_hom_app, Category.id_comp, Category.comp_id]
  erw [Category.comp_id]

private theorem k_chase {𝒞 𝒮 : Type*} [Category* 𝒞] [Category* 𝒮] (E : 𝒞 ⥤ 𝒮) {x y z w : 𝒞}
    {s0 s1 s2 t : 𝒮} (e1 : s0 ⟶ E.obj x) (Θ : x ⟶ y) (Rσ : y ⟶ z) (rc : z ⟶ w) (pt : E.obj w ⟶ t)
    (einvY : E.obj y ⟶ s1) (Hσ : s1 ⟶ s2) (einvX : E.obj z ⟶ s2) (ehomX : s2 ⟶ E.obj z)
    (hn : E.map Rσ ≫ einvX = einvY ≫ Hσ) (hi : einvX ≫ ehomX = 𝟙 _) :
    e1 ≫ E.map (Θ ≫ Rσ ≫ rc) ≫ pt = e1 ≫ E.map Θ ≫ einvY ≫ Hσ ≫ ehomX ≫ E.map rc ≫ pt := by
  rw [← reassoc_of% hn, reassoc_of% hi]
  simp

set_option backward.isDefEq.respectTransparency.types false in

/-- Model trace after a first flat quasi-finite step with finite model -/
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
    (a' : Model (b ≫ u)) [IsFinite a'.p] (ha' : LocallyProjective K a'.p) (ν : ℕ) :
    (modelTraceLevels ℓ hℓ d c' hc' (b ≫ u) (by rw [Category.assoc, hu]) a' ha').app ν =
      (cohomologyAsHigherSectionsNatIso c'.p (2 * d)).hom.app ((shriek c'.j).obj ((CurveTr.Dsh ℓ W').obj ν)) ≫
        (terminalEvaluation (Spec (.of K))).map
          ((finiteChartCorner ℓ hℓ K d b m hm c hc hdf rfl c' hc').hom.app ν) ≫
        (cohomologyAsHigherSectionsNatIso c.p (2 * d)).inv.app
          ((shriek c.j).obj ((RfShriek.higher m.j m.p 0).obj ((CurveTr.Dsh ℓ W').obj ν))) ≫
        (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology c.P) (2 * d)).map ((shriek c.j).map
          ((qfTraceConst m).app ((CurveTr.Lseq ℓ).obj ν) :
            (RfShriek.higher m.j m.p 0).obj ((CurveTr.Dsh ℓ W').obj ν) ⟶ (CurveTr.Dsh ℓ W).obj ν)) ≫
        (modelTraceLevels ℓ hℓ d c hc u hu a ha).app ν := by
  rw [k_read, k_read]
  have hu'F : (b ≫ u) ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = b ≫ f := by
    rw [Category.assoc, hu]
  have h13 := relativeChartAt_comp_finite_corner ℓ hℓ K d b m hm c hc hdf rfl c' hc' ν u hu a ha
    (relativePolynomialModel K K d) (relativePolynomialModel_locallyProjective K K d)
    (b ≫ u : W' ⟶ Spec (.of (MvPolynomial (Fin d) K))) rfl hu'F a' ha'
  rw [← h13]
  have hn : (terminalEvaluation (Spec (.of K))).map ((RfShriek.higher c.j c.p (2 * d)).map
        ((qfTraceConst m).app ((CurveTr.Lseq ℓ).obj ν) :
          (RfShriek.higher m.j m.p 0).obj ((CurveTr.Dsh ℓ W').obj ν) ⟶ (CurveTr.Dsh ℓ W).obj ν)) ≫
        (cohomologyAsHigherSectionsNatIso c.p (2 * d)).inv.app ((shriek c.j).obj ((CurveTr.Dsh ℓ W).obj ν)) =
      (cohomologyAsHigherSectionsNatIso c.p (2 * d)).inv.app
          ((shriek c.j).obj ((RfShriek.higher m.j m.p 0).obj ((CurveTr.Dsh ℓ W').obj ν))) ≫
        (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology c.P) (2 * d)).map ((shriek c.j).map
          ((qfTraceConst m).app ((CurveTr.Lseq ℓ).obj ν) :
            (RfShriek.higher m.j m.p 0).obj ((CurveTr.Dsh ℓ W').obj ν) ⟶ (CurveTr.Dsh ℓ W).obj ν)) :=
    (cohomologyAsHigherSectionsNatIso c.p (2 * d)).inv.naturality _
  exact k_chase (terminalEvaluation (Spec (.of K))) _ _ _ _ _ _ _ _ _ hn (Iso.inv_hom_id_app _ _)

end WeilConjectures.Etale
end

end
