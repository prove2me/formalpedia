-- Prove2me | solution 1 for WeilConjectures.Etale.P1Vanish.vanish_chart
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T14:50:05.541194+00:00
-- url     : https://prove2.me/submissions/09163484-0a14-495d-aa68-1999a01092c1

import Mathlib
import Definitions.hex_75.hex_e9.Def_WeilConjectures_Etale_P1VanishChartHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.P1Vanish.vanish_chart`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.Etale.EtaleAlg WeilConjectures.Etale.LargeIndex WeilConjectures.Etale.SmallIndex WeilConjectures.Etale.etaleForget WeilConjectures.Etale.etaleProperty WeilConjectures.Etale.etale_right_of_comp WeilConjectures.Etale.targetUnder from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private EtaleAlg LargeIndex SmallIndex etaleForget etaleProperty etale_right_of_comp targetUnder from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

universe u

private instance instSolutionAux1 : etaleProperty.IsStableUnderComposition where
  comp_mem f g hf hg := RingHom.Etale.stableUnderComposition f.hom g.hom hf hg

private instance instSolutionAux2 : etaleProperty.IsStableUnderCobaseChange :=
  RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
    RingHom.Etale.isStableUnderBaseChange

private instance instSolutionAux3 : etaleProperty.ContainsIdentities where
  id_mem X := RingHom.Etale.containsIdentities X

private instance instSolutionAux4 : etaleProperty.RespectsIso :=
  RingHom.toMorphismProperty_respectsIso_iff.mp RingHom.Etale.respectsIso

private instance instSolutionAux5 : etaleProperty.HasOfPrecompProperty etaleProperty where
  of_precomp f g hf hfg := etale_right_of_comp f.hom g.hom hf hfg

private instance etaleAlg_essentiallySmall (A : Type u) [CommRing A] :
    EssentiallySmall.{u} (EtaleAlg A) :=
  essentiallySmall_of_le
    (fun _ _ f hf ↦ RingHom.FiniteType.of_finitePresentation
      ((RingHom.Etale.iff_flat_and_formallyUnramified (f := f.hom)).mp hf).2.2)
    (CommRingCat.of A)

private instance etaleAlg_hasFiniteColimits (A : Type u) [CommRing A] :
    HasFiniteColimits (EtaleAlg A) := by
  infer_instance

private instance etaleForget_preservesFiniteColimits (A : Type u) [CommRing A] :
    PreservesFiniteColimits (etaleForget A) := by
  infer_instance

variable {A C : Type u} [CommRing A] [CommRing C]

private instance largeIndex_essentiallySmall (f : A →+* C) :
    EssentiallySmall.{u} (LargeIndex f) := by
  infer_instance

private instance largeIndex_hasInitial (f : A →+* C) : HasInitial (LargeIndex f) := by
  infer_instance

private instance largeIndex_hasPushouts (f : A →+* C) : HasPushouts (LargeIndex f) := by
  infer_instance

private instance largeIndex_hasFiniteColimits (f : A →+* C) :
    HasFiniteColimits (LargeIndex f) :=
  hasFiniteColimits_of_hasInitial_and_pushouts

private instance largeIndex_filtered (f : A →+* C) : IsFiltered (LargeIndex f) :=
  IsFiltered.of_hasFiniteColimits _

private instance smallIndex_filtered (f : A →+* C) : IsFiltered (SmallIndex f) :=
  IsFiltered.of_equivalence (equivSmallModel (LargeIndex f))

variable {D : Type u} [CommRing D]

variable {B : Type u} [CommRing B]

end WeilConjectures.Etale
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.P1Vanish

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

open Henselization

section Henselization

variable {X : Scheme.{u}} {B : Type u} [CommRing B] (K : Ideal B)
  (u : Spec (CommRingCat.of B) ⟶ X) [Etale u]

variable {K u}

end Henselization

/-- Vanishing on the reduction of an étale chart -/
theorem _root_.solution {X : Scheme.{u}} {J : SmallEtaleAbelianSheaf X} {n : ℕ} (hn : 0 < n)
    (hJn : n • 𝟙 J = 0) (hJ : Acyclic J) {B : Type u} [CommRing B] (K : Ideal B)
    (hG : GabberHyp K) (u : Spec (CommRingCat.of B) ⟶ X) [Etale u] {T : Scheme.{u}}
    (e : T ⟶ Spec (CommRingCat.of (B ⧸ K))) [IsIso e] (g : T ⟶ X)
    (hg : e ≫ HenselPair.specMk K ≫ u = g) : Vanish T ((smallEtalePullback g).obj J) := by
  let H := pairHenselization K
  let KH := K.map (algebraMap B H)
  let F := (smallEtalePullback (chartToBase K u)).obj J
  have hF : HenselPair.IsTorsionSheaf F :=
    LambdaInj.isTorsionSheaf_of_nsmul_id hn (nsmul_id_pullback _ hJn)

  have h1 : Vanish _ ((smallEtalePullback (HenselPair.specMk KH)).obj F) :=
    vanish_quotient_of_gabber KH (fun q ↦ hG (q + 1) F hF) (vanish_henselization hJ)
  have h2 : Vanish _ ((smallEtalePullback (HenselPair.specMk KH ≫ chartToBase K u)).obj J) :=
    vanish_pullback_comp _ _ h1

  let φ : CommRingCat.of (H ⧸ KH) ≅ CommRingCat.of (B ⧸ K) := (quotientEquiv K).toCommRingCatIso
  let e' : T ⟶ Spec (CommRingCat.of (H ⧸ KH)) := e ≫ Spec.map φ.hom
  have h3 := vanish_pullback_comp e' _ (vanish_pullback_of_isIso e' h2)
  refine vanish_pullback_congr ?_ h3
  rw [← hg]
  change (e ≫ Spec.map φ.hom) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk KH)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap B H)) ≫ u =
      e ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K)) ≫ u
  simp only [Category.assoc, ← Spec.map_comp_assoc]
  congr 3
  ext x
  exact quotientEquiv_mk_algebraMap K x

end WeilConjectures.Etale.P1Vanish
end

end
