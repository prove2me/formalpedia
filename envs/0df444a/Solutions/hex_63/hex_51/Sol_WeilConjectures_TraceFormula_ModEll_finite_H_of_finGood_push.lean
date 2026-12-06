-- Prove2me | solution 1 for WeilConjectures.TraceFormula.ModEll.finite_H_of_finGood_push
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T13:45:43.517924+00:00
-- url     : https://prove2.me/submissions/9d772fa5-0d8d-49cd-8908-97ea8c451188

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_89.hex_a8.Def_WeilConjectures_TraceFormula_CorollaryModEllFinGood
import Definitions.hex_36.hex_2b.Def_WeilConjectures_TraceFormula_CorollaryModEllLeray
import Definitions.hex_b4.hex_6f.Def_WeilConjectures_TraceFormula_ProjBaseChange
import Theorems.hex_a3.hex_b6.Thm_WeilConjectures_TraceFormula_ModEll_finite_hom_of_push

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.ModEll.finite_H_of_finGood_push`

The Stacks Project, Étale Cohomology, Proposition 59.54.2 (Tag 03QC); Derived Categories, Section 13.27 (Tag 06XP). Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite
  FiniteFields.Etale DerivedCategory

namespace WeilConjectures.TraceFormula.ModEll

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

section Hom

variable {X : Scheme.{0}}

/-- **`H^q(X, F)` is finite iff `Hom_{D(X)}(ℤ, F⟦q⟧)` is finite.** -/
theorem finite_H_iff_hom (F : SmallEtaleAbelianSheaf X) (q : ℕ) :
    Finite (F.H q) ↔ Finite (VT (topEtale X) ⟶ ((singleFunctor _ 0).obj F)⟦(q : ℤ)⟧) := by
  let A := freeSheaf (smallEtaleSiteTopology X) (topEtale X)
  let e₁ : Ext A F q ≃ ((singleFunctor _ 0).obj A ⟶ ((singleFunctor _ 0).obj F)⟦(q : ℤ)⟧) :=
    Ext.homEquiv
  let e₂ := (((singleFunctorIsoCompQ (SmallEtaleAbelianSheaf X) 0).app A).homCongr
    (Iso.refl (((singleFunctor _ 0).obj F)⟦(q : ℤ)⟧)))
  exact (((extTopEquiv F q).symm.trans e₁).trans e₂).finite_iff

end Hom

section Leray

variable {X Y : Scheme.{0}} (f : Y ⟶ X)

/-- **Leray, first half** (Stacks 03QC, 06XP): if `f_* R` is `FinGood` for an injective resolution `R` of `F`, every
`H^q(Y, F)` is finite. -/
theorem _root_.solution {F : SmallEtaleAbelianSheaf Y} (R : InjectiveResolution F)
    (h : FinGood (VT (topEtale X)) (Q.obj ((cxPush f).obj R.cochainComplex))) (q : ℕ) :
    Finite (F.H q) := by
  let I := R.cochainComplex⟦(q : ℤ)⟧
  have : I.IsStrictlyGE (-q) := R.cochainComplex.isStrictlyGE_shift 0 q (-q) (by omega)
  have : ∀ n, Injective (I.X n) := fun n ↦
    inferInstanceAs (Injective (R.cochainComplex.X (n + q)))
  let e : (Q.obj ((cxPush f).obj R.cochainComplex))⟦(q : ℤ)⟧ ≅ Q.obj ((cxPush f).obj I) :=
    (Q.commShiftIso (q : ℤ)).symm.app _ ≪≫
      Q.mapIso (((cxPush f).commShiftIso (q : ℤ)).symm.app _)
  have hY := finite_hom_of_push f I (-q) (finite_hom_of_iso e (h q))
  let eT : Q.obj I ≅ ((singleFunctor _ 0).obj F)⟦(q : ℤ)⟧ :=
    (Q.commShiftIso (q : ℤ)).app R.cochainComplex ≪≫ (shiftFunctor _ (q : ℤ)).mapIso
      ((asIso (Q.map R.ι')).symm ≪≫ ((singleFunctorIsoCompQ _ 0).app F).symm)
  exact (finite_H_iff_hom F q).2 (finite_hom_of_iso eT hY)

end Leray

section Shift

variable {X : Scheme.{0}} {S : ShortComplex (SmallEtaleAbelianSheaf X)} (hS : S.ShortExact)

end Shift

end WeilConjectures.TraceFormula.ModEll
