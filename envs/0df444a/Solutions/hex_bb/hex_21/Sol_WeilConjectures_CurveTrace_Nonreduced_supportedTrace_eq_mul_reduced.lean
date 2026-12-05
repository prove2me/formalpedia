-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.supportedTrace_eq_mul_reduced
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T11:01:11.412169+00:00
-- url     : https://prove2.me/submissions/23b522f2-0c9b-4917-80a3-f821591552ce

import Mathlib
import Theorems.hex_55.hex_37.Thm_WeilConjectures_CurveTrace_Nonreduced_hom_ext_shriek_of_restrict
import Theorems.hex_64.hex_5b.Thm_WeilConjectures_CurveTrace_Nonreduced_reducedTransferCoeff_component
import Theorems.hex_d6.hex_9d.Thm_WeilConjectures_CurveTrace_Nonreduced_reduced_geometric_generic_length
import Theorems.hex_c3.hex_6c.Thm_WeilConjectures_CurveTrace_Nonreduced_supportedTrace_stalk_eq_sum_source_lengths
import Theorems.hex_94.hex_44.Thm_WeilConjectures_Etale_hom_to_constant_eq_of_generic_stalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.supportedTrace_eq_mul_reduced`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open WeilConjectures.CurveTrace (genericMultiplicity)

namespace WeilConjectures.CurveTrace.Nonreduced

set_option backward.isDefEq.respectTransparency.types false in

private theorem q4s_normal {k : Type} [Field k] {Y P : Scheme.{0}} (jY : Y ⟶ P) (pY : P ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 (jY ≫ pY)] [IrreducibleSpace Y] :
    ∀ x : Y.nilradical.subscheme, IsDomain (Y.nilradical.subscheme.presheaf.stalk x) ∧
      IsIntegrallyClosed (Y.nilradical.subscheme.presheaf.stalk x) := by
  have : IsReduced Y := AlgebraicGeometry.isReduced_of_smooth_of_field (jY ≫ pY)
  have : IsIntegral Y := isIntegral_of_irreducibleSpace_of_isReduced Y
  have : IsIso Y.nilradical.subschemeι :=
    (Scheme.isIso_subschemeι_iff_eq_bot _).2 Scheme.nilradical_eq_bot
  intro x
  let e : Y.presheaf.stalk (Y.nilradical.subschemeι x) ≃+* Y.nilradical.subscheme.presheaf.stalk x :=
    (asIso (Y.nilradical.subschemeι.stalkMap x)).commRingCatIsoToRingEquiv
  have hic : IsIntegrallyClosed (Y.presheaf.stalk (Y.nilradical.subschemeι x)) := by
    rcases WeilConjectures.TraceFormula.Finiteness.isClosed_or_eq_genericPoint (jY ≫ pY)
      (Y.nilradical.subschemeι x) with hcl | hg
    · have := WeilConjectures.Curve.isDVR_stalk (jY ≫ pY) _ hcl
      infer_instance
    · rw [hg]
      exact inferInstanceAs (IsIntegrallyClosed Y.functionField)
  exact ⟨Function.Injective.isDomain e.symm.toRingHom e.symm.injective, IsIntegrallyClosed.of_equiv e⟩

set_option backward.isDefEq.respectTransparency.types false in

/-- The supported trace of a non-reduced model is $d$ times that of the reduced model -/
theorem _root_.solution {k : Type} [Field k] [IsAlgClosed k]
    {X Y Q P : Scheme.{0}} (u : X ⟶ Y) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (jY : Y ⟶ P) [IsOpenImmersion jY] (pY : P ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 (jY ≫ pY)] [IrreducibleSpace Y]
    (j : X ⟶ Q) [IsOpenImmersion j] (p : Q ⟶ P) [IsFinite p]
    (h : j ≫ p = u ≫ jY) [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    [IrreducibleSpace X] (d : ℕ) (hd : ∀ i, genericMultiplicity X i = d)
    [Flat (reducedOpenMap j ≫ reductionInclusion Q ≫ p)]
    [LocallyOfFinitePresentation (reducedOpenMap j ≫ reductionInclusion Q ≫ p)]
    (n : ℕ) (hn : (n : k) ≠ 0) :
    (supportedTrace j p).app ((shriek jY).obj (mu Y n)) =
      d • (reducedTransferCoeff j p ((shriek jY).obj (mu Y n)) ≫
        (supportedTrace (reducedOpenMap j) (reductionInclusion Q ≫ p)).app ((shriek jY).obj (mu Y n))) := by
  have : NeZero n := ⟨fun h0 ↦ hn (by rw [h0, Nat.cast_zero])⟩
  have : NeZero (n : k) := ⟨hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k n
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (jY ≫ pY)
  let F := (shriek jY).obj (mu Y n)
  let e : (smallEtalePullback jY).obj F ≅ constZN Y n :=
    ((restrIsoPullback jY).app F).symm ≪≫ (asIso ((shriekAdj jY).unit.app (mu Y n))).symm ≪≫
      (asIso (phi (jY ≫ pY) n hζ)).symm
  apply hom_ext_shriek_of_restrict jY
  rw [← cancel_mono e.hom]
  let η := algPt Y (genericPoint Y)
  refine WeilConjectures.Etale.hom_to_constant_eq_of_generic_stalk Y (q4s_normal jY pY) n _ η
    (algPt_default Y _) _ _ _ ?_
  rw [Functor.map_comp, Functor.map_comp]
  congr 1
  rw [← cancel_epi ((sheafFiberPullbackIso jY η).hom.app _), ← Functor.comp_map,
    ← (sheafFiberPullbackIso jY η).hom.naturality, ← Functor.comp_map,
    ← (sheafFiberPullbackIso jY η).hom.naturality]
  congr 1

  let : ((Scheme.pointSmallEtale (η ≫ jY)).sheafFiber (A := Ab.{1})).Additive :=
    Functor.additive_of_preserves_binary_products _
  let E := reducedFibPtEquiv j p (η ≫ jY)
  have : Finite (FibPt (j ≫ p) (η ≫ jY)) := by
    have hfin : Finite (FibPt p (η ≫ jY)) := fibPt_finite
    have hinj : Function.Injective (fun t : FibPt (j ≫ p) (η ≫ jY) ↦
        (⟨t.val ≫ j, by rw [Category.assoc, t.property]⟩ : FibPt p (η ≫ jY))) := fun a b hab ↦
      Subtype.ext ((cancel_mono j).1 (congrArg Subtype.val hab))
    exact @Finite.of_injective _ _ hfin _ hinj
  have : Finite (FibPt (reducedOpenMap j ≫ reductionInclusion Q ≫ p) (η ≫ jY)) := Finite.of_equiv _ E
  let := Fintype.ofFinite (FibPt (j ≫ p) (η ≫ jY))
  let := Fintype.ofFinite (FibPt (reducedOpenMap j ≫ reductionInclusion Q ≫ p) (η ≫ jY))
  rw [Functor.map_nsmul, Functor.map_comp, supportedTrace_stalk_eq_sum_source_lengths,
    supportedTrace_stalk_eq_sum_source_lengths, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Preadditive.comp_sum, Finset.smul_sum, ← Equiv.sum_comp E]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  dsimp only
  rw [Preadditive.comp_nsmul, reducedTransferCoeff_component, smul_smul]
  have hl := reduced_geometric_generic_length u jY pY j p h d hd η (algPt_default Y _) t
  dsimp only at hl
  rw [← hl]

end WeilConjectures.CurveTrace.Nonreduced
end

end
