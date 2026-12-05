-- Prove2me | solution 1 for WeilConjectures.Etale.exists_compactification_of_integral_affine
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:11:58.719133+00:00
-- url     : https://prove2.me/submissions/934c686d-4bc8-4345-8388-a821686cd742

import Mathlib
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_a3.hex_ad.Def_WeilConjectures_CurveTrace_LccCurveCompactificationHeavy
import Theorems.hex_76.hex_38.Thm_WeilConjectures_CurveTrace_CurveExtension_exists_proper_model_map
import Theorems.hex_2c.hex_e1.Thm_WeilConjectures_PoincareDuality_isFinite_of_extension
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction
import Theorems.hex_f9.hex_0b.Thm_AlgebraicGeometry_exists_comp_eq_of_isOpenImmersion_of_isProper_of_isDiscreteValuationRing_stalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_compactification_of_integral_affine`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section FundCurve

variable {K : Type} [Field K] [IsAlgClosed K] {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K))
  (i : Zc ⟶ Xb) [IsClosedImmersion i] [IsProper g]

theorem isDVR_stalk_of_not_mem_range {k : Type} [Field k] {C U : Scheme.{0}}
    (d : C ⟶ Spec (.of k)) [IsIntegral C] [SmoothOfRelativeDimension 1 d] (u : U ⟶ C)
    [IsOpenImmersion u] [IsIntegral U] (x : C) (hx : x ∉ Set.range u.base) :
    IsDiscreteValuationRing (C.presheaf.stalk x) := by
  apply WeilConjectures.Curve.isDVR_stalk d x
  rcases TraceFormula.Finiteness.isClosed_or_eq_genericPoint d x with hcl | rfl
  · exact hcl
  · exact (hx ⟨genericPoint U, genericPoint_eq_of_isOpenImmersion u⟩).elim

section Functoriality

set_option backward.isDefEq.respectTransparency false

variable {U V V₁ W : Scheme.{0}}
  (j : V ⟶ U)
  [AlgebraicGeometry.Etale j]
  (h₁ : V₁ ⟶ V)
  [AlgebraicGeometry.Etale h₁]
  (h₂ : W ⟶ V₁)
  [AlgebraicGeometry.Etale h₂]

end Functoriality

end FundCurve

end WeilConjectures.PoincareDuality
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale

open WeilConjectures.PoincareDuality in
open WeilConjectures WeilConjectures.Etale in

/-- Smooth compactification of an integral affine curve étale over a smooth curve -/
theorem _root_.solution
    {K : Type} [Field K] [IsAlgClosed K] {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K)) [IsProper g]
    (i : Zc ⟶ Xb) [IsClosedImmersion i] [SmoothOfRelativeDimension 1 (jCompl i ≫ g)]
    {V : Scheme.{0}} [IsIntegral V] [IsAffine V] (j : V ⟶ (openCompl i).toScheme)
    [AlgebraicGeometry.Etale j] :
    ∃ (C : Scheme.{0}) (d : C ⟶ Spec (.of K)) (_ : IsIntegral C) (_ : IsProper d)
      (_ : SmoothOfRelativeDimension 1 d) (D : Scheme.{0}) (iD : D ⟶ C) (_ : IsClosedImmersion iD)
      (_ : IsFinite (iD ≫ d)) (e : V ⟶ (openCompl iD).toScheme) (_ : IsIso e) (f : C ⟶ Xb)
      (_ : IsFinite f), e ≫ jCompl iD ≫ f = j ≫ jCompl i := by
  obtain ⟨b⟩ : Nonempty V := inferInstance
  let c₁ : V ⟶ Spec (.of K) := j ≫ jCompl i ≫ g
  have : SmoothOfRelativeDimension 0 j := by
    rwa [← AlgebraicGeometry.Etale.iff_smoothOfRelativeDimension_zero]
  have : SmoothOfRelativeDimension 1 c₁ := by
    have h' : SmoothOfRelativeDimension (0 + 1) (j ≫ jCompl i ≫ g) := inferInstance
    simpa only [Nat.zero_add, c₁] using h'

  obtain ⟨C, d, u, hC, hd, hs, hu, hud, D, iD, hiD, hrange, hDf⟩ :=
    WeilConjectures.CurveTrace.CurveExtension.exists_finite_boundary_compactification c₁
  have := hC; have := hd; have := hs; have := hu; have := hiD; have := hDf

  have hsub : Set.range u.base ⊆ Set.range (jCompl iD).base := by
    rw [Scheme.Opens.range_ι]
    intro x hx
    change x ∉ Set.range iD.base
    rw [hrange]
    exact fun h ↦ h hx
  let e : V ⟶ (openCompl iD).toScheme := IsOpenImmersion.lift (jCompl iD) u hsub
  have he : e ≫ jCompl iD = u := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion (e ≫ jCompl iD) := by rw [he]; infer_instance
  have : IsOpenImmersion e := IsOpenImmersion.of_comp e (jCompl iD)
  have : IsIso e := by
    rw [isIso_iff_isOpenImmersion_and_epi_base]
    refine ⟨inferInstance, (TopCat.epi_iff_surjective _).mpr fun y ↦ ?_⟩
    have hy : (jCompl iD).base y ∈ Set.range u.base := by
      have : (jCompl iD).base y ∉ Set.range iD.base := y.2
      rw [hrange] at this
      simpa using this
    obtain ⟨x, hx⟩ := hy
    refine ⟨x, (jCompl iD).isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, he, hx]

  obtain ⟨f, hfg, huf⟩ :=
    AlgebraicGeometry.exists_comp_eq_of_isOpenImmersion_of_isProper_of_isDiscreteValuationRing_stalk
      d u (isDVR_stalk_of_not_mem_range d u) g (j ≫ jCompl i) (by simpa only [c₁, Category.assoc] using hud.symm)
  have : IsProper (f ≫ g) := hfg ▸ hd
  have : IsProper f := IsProper.of_comp f g
  have : SmoothOfRelativeDimension 0 (u ≫ f) := by
    rw [huf]
    have h' : SmoothOfRelativeDimension (0 + 0) (j ≫ jCompl i) := inferInstance
    simpa only [Nat.zero_add] using h'
  have hf : IsFinite f := isFinite_of_extension d f u c₁ b
  exact ⟨C, d, hC, hd, hs, D, iD, hiD, hDf, e, inferInstance, f, hf, by rw [reassoc_of% he, huf]⟩
end

end
