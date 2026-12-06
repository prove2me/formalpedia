-- Prove2me | solution 1 for WeilConjectures.TraceFormula.ModEll.finGood_single
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T13:44:24.09574+00:00
-- url     : https://prove2.me/submissions/1fdb9766-4797-4c79-9e1d-d171c306877a

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_89.hex_a8.Def_WeilConjectures_TraceFormula_CorollaryModEllFinGood
import Definitions.hex_36.hex_2b.Def_WeilConjectures_TraceFormula_CorollaryModEllLeray
import Definitions.hex_b4.hex_6f.Def_WeilConjectures_TraceFormula_ProjBaseChange
import Definitions.hex_47.hex_16.Def_WeilConjectures_TraceFormula_ProjDevissageGE
import Definitions.hex_5a.hex_ac.Def_WeilConjectures_TraceFormula_ProjResGlue

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.ModEll.finGood_single`

The Stacks Project, Derived Categories, Section 13.27 (Tag 06XP). Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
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

/-- **The complexes `single_n(A)` are `FinGood`** as soon as every `H^m(A)` is finite (Stacks 06XP:
`H^m(A) = Ext^m(ℤ, A) = Hom_D(ℤ, A[m])`; negative shifts give zero by the t-structure). -/
theorem _root_.solution {A : SmallEtaleAbelianSheaf X} (hA : ∀ m : ℕ, Finite (A.H m)) (n : ℤ) :
    FinGood (VT (topEtale X)) ((singleFunctor _ n).obj A) := by
  intro k
  let e : ((singleFunctor _ n).obj A)⟦k⟧ ≅ ((singleFunctor _ 0).obj A)⟦k - n⟧ :=
    (shiftFunctor _ k).mapIso (((singleFunctors _).shiftIso (-n) n 0 (by omega)).app A).symm ≪≫
      ((shiftFunctorAdd' _ (-n) k (k - n) (by omega)).app _).symm
  refine finite_hom_of_iso e.symm ?_
  rcases lt_or_ge (k - n) 0 with h | h
  · have : (((singleFunctor _ 0).obj A)⟦k - n⟧).IsGE (n - k) :=
      TStructure.t.isGE_shift _ 0 (k - n) (n - k) (by omega)
    have := subsingleton_hom_of_isLE_of_isGE (VT (topEtale X))
      (((singleFunctor _ 0).obj A)⟦k - n⟧) 0 (n - k) (by omega)
    infer_instance
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = k - n := ⟨(k - n).toNat, by omega⟩
    rw [← hm]
    exact (finite_H_iff_hom A m).1 (hA m)

end Hom

section Leray

variable {X Y : Scheme.{0}} (f : Y ⟶ X)

end Leray

section Shift

variable {X : Scheme.{0}} {S : ShortComplex (SmallEtaleAbelianSheaf X)} (hS : S.ShortExact)

end Shift

end WeilConjectures.TraceFormula.ModEll
