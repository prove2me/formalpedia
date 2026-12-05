-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.exists_chartCurve_finiteModelRefinement
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:21:36.663131+00:00
-- url     : https://prove2.me/submissions/078fe9f5-5c3b-4e65-91c8-46be7f6f1950

import Mathlib
import Definitions.hex_f3.hex_83.Def_WeilConjectures_CurveTrace_LccCurveCartesian
import Theorems.hex_4c.hex_c8.Thm_WeilConjectures_CurveTrace_CurveExtension_finite_of_proper_dominant
import Theorems.hex_59.hex_58.Thm_WeilConjectures_PoincareDuality_TraceFK_chartDominantCurve_flat
import Theorems.hex_f9.hex_0b.Thm_AlgebraicGeometry_exists_comp_eq_of_isOpenImmersion_of_isProper_of_isDiscreteValuationRing_stalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.exists_chartCurve_finiteModelRefinement`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory AlgebraicGeometry
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.CurveExtension

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

theorem exists_chartCurve_extendProper {k : Type} [Field k] {U P Y : Scheme.{0}}
    [IsIntegral U] [IsIntegral P]
    (cP : P ⟶ Spec (.of k)) [IsProper cP] [SmoothOfRelativeDimension 1 cP]
    (cY : Y ⟶ Spec (.of k)) [IsProper cY]
    (j : U ⟶ P) [IsOpenImmersion j] (g : U ⟶ Y)
    (h : g ≫ cY = j ≫ cP) :
    ∃ p : P ⟶ Y, p ≫ cY = cP ∧ j ≫ p = g := by
  have hreg : ∀ x : P, x ∉ Set.range j.base →
      IsDiscreteValuationRing (P.presheaf.stalk x) := by
    intro x hx
    rcases WeilConjectures.TraceFormula.Finiteness.isClosed_or_eq_genericPoint cP x with hx' | rfl
    · exact WeilConjectures.Curve.isDVR_stalk cP x hx'
    · exact (hx ⟨genericPoint U, genericPoint_eq_of_isOpenImmersion j⟩).elim
  exact exists_comp_eq_of_isOpenImmersion_of_isProper_of_isDiscreteValuationRing_stalk cP j hreg cY g h

set_option backward.isDefEq.respectTransparency.types false in

/-- Finite models of a cover of curves -/
theorem _root_.solution {k : Type} [Field k]
    {U P Q Y : Scheme.{0}} [IsIntegral U] [IsIntegral P] [IsIntegral Y]
    (cP : P ⟶ Spec (.of k)) [IsProper cP] [SmoothOfRelativeDimension 1 cP]
    (cY : Y ⟶ Spec (.of k)) [IsProper cY] [SmoothOfRelativeDimension 1 cY]
    (j : U ⟶ P) (j' : U ⟶ Q) [IsOpenImmersion j] [IsOpenImmersion j']
    (p : Q ⟶ Y) [IsFinite p] [IsDominant (j' ≫ p)]
    (h : j' ≫ p ≫ cY = j ≫ cP) :
    ∃ r : P ⟶ Q, IsPullback (𝟙 U) j j' r ∧ (r ≫ p) ≫ cY = cP ∧
      IsFinite r ∧ IsFinite (r ≫ p) ∧ Flat (r ≫ p) ∧
      LocallyOfFinitePresentation (r ≫ p) ∧ IsDominant (r ≫ p) := by
  obtain ⟨r, hr, hj⟩ := exists_chartCurve_extendProper cP (p ≫ cY) j j' h
  have hrc : (r ≫ p) ≫ cY = cP := (Category.assoc _ _ _).trans hr
  have hjc : j ≫ (r ≫ p) = j' ≫ p :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) hj)
  have : IsDominant (j ≫ (r ≫ p)) := by
    rw [hjc]
    infer_instance
  have : IsDominant (r ≫ p) := IsDominant.of_comp j (r ≫ p)
  have : IsProper ((r ≫ p) ≫ cY) := by
    rw [hrc]
    infer_instance
  have : IsProper (r ≫ p) := IsProper.of_comp (r ≫ p) cY
  have : IsFinite (r ≫ p) := finite_of_proper_dominant cP cY (r ≫ p)
  have : IsFinite r := IsFinite.of_comp r p
  have : IsLocallyNoetherian Y := isLocallyNoetherian_of_curve cY
  have hpb : IsPullback (𝟙 U) j j' r :=
    compactified_isPullback (𝟙 U) j j' r (hj.trans (Category.id_comp j').symm)
  exact ⟨r, hpb, hrc, ‹_›, ‹_›, chartDominantCurve_flat (r ≫ p) cY, inferInstance, ‹_›⟩

end WeilConjectures.PoincareDuality.TraceFK
end

end
