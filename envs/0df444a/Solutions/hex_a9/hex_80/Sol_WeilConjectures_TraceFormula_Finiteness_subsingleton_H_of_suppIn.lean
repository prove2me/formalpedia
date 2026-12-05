-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.subsingleton_H_of_suppIn
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:21:40.647423+00:00
-- url     : https://prove2.me/submissions/5b84c9fd-7f1f-47ad-b9b5-5b75e5e3d3df

import Mathlib
import Definitions.hex_f8.hex_87.Def_WeilConjectures_Etale_ClosedCohomology
import Definitions.hex_16.hex_bb.Def_WeilConjectures_TraceFormula_FinitenessCdCurvePoints
import Definitions.hex_75.hex_a1.Def_WeilConjectures_TraceFormula_FinitenessCdFieldKummer
import Theorems.hex_ea.hex_c7.Thm_WeilConjectures_Etale_excision_shortExact
import Theorems.hex_d8.hex_28.Thm_WeilConjectures_TraceFormula_Finiteness_suppIn_shriek

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.subsingleton_H_of_suppIn`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}}

variable {k : Type} [Field k] (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
  [SmoothOfRelativeDimension 1 c]

include c in

/-- Sheaves supported at finitely many closed points of a curve have no higher cohomology -/
theorem _root_.solution [IsAlgClosed k] (S : Finset X)
    (hS : ∀ x ∈ S, IsClosed ({x} : Set X)) :
    ∀ T : SmallEtaleAbelianSheaf X, SuppIn T S → ∀ q, Subsingleton (T.H (q + 1)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro T hT q
    exact subsingleton_H_of_isZero (isZero_of_subsingleton_sections fun V ↦
      hT V fun v ↦ by simp) _
  | insert x S hxS ih =>
    intro T hT q
    have hx : IsClosed ({x} : Set X) := hS x (Finset.mem_insert_self _ _)
    have : IsClosedImmersion (X.fromSpecResidueField x) :=
      isClosed_singleton_iff_isClosedImmersion.mp hx
    let i := X.fromSpecResidueField x
    have hi : Set.range i = {x} := Scheme.range_fromSpecResidueField x
    have hSE := excision_shortExact i T
    have h1 : Subsingleton ((excisionComplex i T).X₁.H (q + 1)) :=
      ih (fun y hy ↦ hS y (Finset.mem_insert_of_mem hy)) _
        (suppIn_shriek i hi (by simpa using hT)) q
    have : IsSepClosed (X.residueField x) := isSepClosed_residueField c x hx
    have h3 : Subsingleton ((excisionComplex i T).X₃.H (q + 1)) :=
      ⟨fun a b ↦ (HClosedEquiv i _ (q + 1)).injective
        ((H_eq_zero (K := X.residueField x) _ q _).trans
          (H_eq_zero (K := X.residueField x) _ q _).symm)⟩
    exact subsingleton_H_middle hSE (q + 1)

end WeilConjectures.TraceFormula.Finiteness
end

end
