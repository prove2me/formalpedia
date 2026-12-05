-- Prove2me | solution 1 for WeilConjectures.CurveTrace.CurveExtension.exists_finite_compactified_cover
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:21:20.820288+00:00
-- url     : https://prove2.me/submissions/3bb3ad95-15cc-4581-9002-05b4726caa46

import Mathlib
import Definitions.hex_a3.hex_ad.Def_WeilConjectures_CurveTrace_LccCurveCompactificationHeavy
import Theorems.hex_76.hex_38.Thm_WeilConjectures_CurveTrace_CurveExtension_exists_proper_model_map
import Theorems.hex_4c.hex_c8.Thm_WeilConjectures_CurveTrace_CurveExtension_finite_of_proper_dominant
import Theorems.hex_f9.hex_0b.Thm_AlgebraicGeometry_exists_comp_eq_of_isOpenImmersion_of_isProper_of_isDiscreteValuationRing_stalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.CurveExtension.exists_finite_compactified_cover`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory AlgebraicGeometry
open WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace.CurveExtension

set_option backward.isDefEq.respectTransparency false

variable {Y U X : Scheme.{0}} [IsIntegral Y] [IsIntegral U] [IsIntegral X]
  {k : Type} [Field k] [PerfectField k] [Infinite k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (j : U ⟶ X) [IsOpenImmersion j] (p : Y ⟶ U) [IsDominant p]
  [SmoothOfRelativeDimension 1 (p ≫ j ≫ c)] [IsSeparated (p ≫ j ≫ c)]

/-- A dominant cover of an open of a proper curve extends to a finite map of proper curves -/
theorem _root_.solution :
    ∃ (C : Scheme.{0}) (d : C ⟶ Spec (CommRingCat.of k)) (a : Y ⟶ C) (f : C ⟶ X),
      IsIntegral C ∧ IsProper d ∧ SmoothOfRelativeDimension 1 d ∧ IsOpenImmersion a ∧
      a ≫ d = p ≫ j ≫ c ∧ f ≫ c = d ∧ a ≫ f = p ≫ j ∧ IsFinite f ∧
      ∃ (Z : Scheme.{0}) (i : Z ⟶ C), IsClosedImmersion i ∧
        Set.range i = (Set.range a)ᶜ ∧ IsFinite (i ≫ d) := by
  obtain ⟨C, d, a, hC, hd, hs, ha, had, Z, i, hi, hia, hid⟩ :=
    exists_finite_boundary_compactification (p ≫ j ≫ c)
  letI := hC
  letI := hd
  letI := hs
  letI := ha
  have hreg : ∀ x : C, x ∉ Set.range a.base →
      IsDiscreteValuationRing (C.presheaf.stalk x) := by
    intro x hx
    apply WeilConjectures.Curve.isDVR_stalk d x
    rcases isClosed_or_eq_genericPoint d x with hclosed | rfl
    · exact hclosed
    · exact (hx ⟨genericPoint Y, genericPoint_eq_of_isOpenImmersion a⟩).elim
  obtain ⟨f, hfc, haf⟩ :=
    AlgebraicGeometry.exists_comp_eq_of_isOpenImmersion_of_isProper_of_isDiscreteValuationRing_stalk
      d a hreg c (p ≫ j) (by simpa only [Category.assoc] using had.symm)
  have : IsDominant j := ⟨j.isOpenEmbedding.isOpen_range.dense
    (Set.range_nonempty _)⟩
  have : IsDominant (a ≫ f) := haf ▸ inferInstanceAs (IsDominant (p ≫ j))
  have : IsDominant f := IsDominant.of_comp a f
  have : IsProper (f ≫ c) := hfc ▸ hd
  have : IsProper f := IsProper.of_comp f c
  have : QuasiCompact d := inferInstance
  have hf : IsFinite f := finite_of_proper_dominant d c f
  exact ⟨C, d, a, f, hC, hd, hs, ha, had, hfc, haf, hf, Z, i, hi, hia, hid⟩

end WeilConjectures.CurveTrace.CurveExtension
end

end
