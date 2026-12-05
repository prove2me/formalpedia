-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.sectionGraphPoint_of_range
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T05:50:19.27104+00:00
-- url     : https://prove2.me/submissions/aaa1772c-289d-4d7f-9b67-e48b919f71c8

import Mathlib
import Definitions.hex_78.hex_5c.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalc

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.sectionGraphPoint_of_range`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

section Square

variable {P V C X : Scheme.{0}} {b : P ⟶ C} {p : P ⟶ V} {f : C ⟶ X}
  {g : V ⟶ X} (h : IsPullback b p f g) [IsFinite f]
  {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)

end Square

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

variable {V C X : Scheme.{0}} (a : V ⟶ C) [Etale a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)] {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)

local notation "p" => finiteShriekGraphLeft a f
local notation "b" => finiteShriekGraphRight a f
local notation "d" => finiteShriekGraph a f
local notation "s" => u ≫ (a ≫ f)

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TraceFlat

variable {V : Scheme.{0}} {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)

section Section

variable {P : Scheme.{0}} (d : V ⟶ P) [IsOpenImmersion d] [IsClosedImmersion d]
  (p : P ⟶ V) (hd : d ≫ p = 𝟙 V)

end Section
end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

variable {V P C : Scheme.{0}}
  (d : V ⟶ P)
  [IsOpenImmersion d]
  [IsClosedImmersion d]
  (p : P ⟶ V)
  (b : P ⟶ C)
  (a : V ⟶ C)
  (hd : d ≫ p = 𝟙 V)
  {K : Type}
  [Field K]
  [IsAlgClosed K]
  (u : Spec (.of K) ⟶ V)

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

variable {V C X : Scheme.{0}} (a : V ⟶ C) [IsOpenImmersion a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)] {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ X)

/-- A fibre point in the image of a section is the graph point -/
theorem _root_.solution {V P : Scheme.{0}}
    (d : V ⟶ P) [IsOpenImmersion d] [IsClosedImmersion d]
    (p : P ⟶ V) (hd : d ≫ p = 𝟙 V) {K : Type} [Field K] [IsAlgClosed K]
    (u : Spec (.of K) ⟶ V) (t : FibPt p u) (ht : t.val default ∈ Set.range d) :
    t = sectionGraphPoint u d p hd := by
  have hr : Set.range t.val ⊆ Set.range d := by
    rintro _ ⟨v, rfl⟩
    rw [Subsingleton.elim v default]
    exact ht
  let w := IsOpenImmersion.lift d t.val hr
  have hw : w ≫ d = t.val := IsOpenImmersion.lift_fac _ _ _
  have hw' : w = u := by
    calc
      w = (w ≫ d) ≫ p := by
        rw [Category.assoc, hd, Category.comp_id]
      _ = u := (congrArg (fun m ↦ m ≫ p) hw).trans t.property
  exact Subtype.ext (hw.symm.trans (congrArg (fun m ↦ m ≫ d) hw'))

variable (u : Spec (.of K) ⟶ V)

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

variable {V C X : Scheme.{0}} (a : V ⟶ C) [Etale a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)] {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)


end WeilConjectures.Etale.TraceFlat
end
end
end
end
end
end

end
