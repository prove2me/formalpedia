-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.bijective_res_phiY_closed
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T22:02:19.23701+00:00
-- url     : https://prove2.me/submissions/9bfb70e0-3664-4251-91c7-42b71e22485c

import Mathlib
import Definitions.hex_a4.hex_b5.Def_WeilConjectures_P1Proper_StalkClosedHeavy1
import Definitions.hex_52.hex_88.Def_WeilConjectures_P1Proper_StrictDescentAllHeavy3
import Definitions.hex_1e.hex_a4.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedBCHeavy1
import Theorems.hex_af.hex_9f.Thm_WeilConjectures_Etale_HenselNoeth_isNoetherianRing_OSh
import Theorems.hex_e6.hex_d5.Thm_WeilConjectures_TraceFormula_Finiteness_bijective_res_bcMap_kmap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.bijective_res_phiY_closed`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.Etale.IndEtalePresentation.etaleMorphismProperty WeilConjectures.Etale.IndEtalePresentation.etalePreIndSpreads from Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private IndEtalePresentation.etaleMorphismProperty IndEtalePresentation.etalePreIndSpreads from Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale

universe u

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

attribute [instance] IndEtalePresentation.categoryIndex IndEtalePresentation.filteredIndex

namespace IndEtalePresentation
open private etaleMorphismProperty etalePreIndSpreads from Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale

private instance instSolutionAux1 : etaleMorphismProperty.IsStableUnderCobaseChange :=
  (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff (P := RingHom.Etale)).mpr
    RingHom.Etale.isStableUnderBaseChange

private instance instSolutionAux2 : MorphismProperty.PreIndSpreads.{u} etaleMorphismProperty.{u} :=
  etalePreIndSpreads

private instance instSolutionAux3 : etaleMorphismProperty.IsStableUnderComposition where
  comp_mem f g hf hg := RingHom.Etale.stableUnderComposition f.hom g.hom hf hg

end IndEtalePresentation

end WeilConjectures.Etale
end

end

section

open private WeilConjectures.Etale.etaleProperty WeilConjectures.Etale.etale_right_of_comp from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private etaleProperty etale_right_of_comp from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

universe u

private instance instSolutionAux4 : etaleProperty.IsStableUnderComposition where
  comp_mem f g hf hg := RingHom.Etale.stableUnderComposition f.hom g.hom hf hg

private instance instSolutionAux5 : etaleProperty.IsStableUnderCobaseChange :=
  RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
    RingHom.Etale.isStableUnderBaseChange

private instance instSolutionAux6 : etaleProperty.ContainsIdentities where
  id_mem X := RingHom.Etale.containsIdentities X

private instance instSolutionAux7 : etaleProperty.RespectsIso :=
  RingHom.toMorphismProperty_respectsIso_iff.mp RingHom.Etale.respectsIso

private instance instSolutionAux8 : etaleProperty.HasOfPrecompProperty etaleProperty where
  of_precomp f g hf hfg := etale_right_of_comp f.hom g.hom hf hfg

variable {A C : Type u} [CommRing A] [CommRing C]

variable {D : Type u} [CommRing D]

variable {B : Type u} [CommRing B]

end WeilConjectures.Etale
end

end

section

open private WeilConjectures.Etale.Henselization.S WeilConjectures.Etale.Henselization.algebra_S WeilConjectures.Etale.Henselization.commRing_S WeilConjectures.Etale.Henselization.idealJ WeilConjectures.Etale.Henselization.submersivePresentationS from Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private Henselization.S Henselization.algebra_S Henselization.commRing_S Henselization.idealJ Henselization.submersivePresentationS from Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair


universe u

variable {A C : Type u} [CommRing A] [CommRing C]

end WeilConjectures.Etale

namespace WeilConjectures.Etale.Henselization
open private S algebra_S commRing_S idealJ submersivePresentationS from Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair

open WeilConjectures.Etale

universe u

section Criterion

open Polynomial
open MvPolynomial Ideal Quotient Algebra

variable {R : Type u} [CommRing R] (f : R[X])

private instance instSolutionAux9 : IsStandardSmoothOfRelativeDimension 0 R (S f) := by
  unfold S
  constructor
  use (Fin 2), (Fin 2), inferInstance, inferInstance, (submersivePresentationS f)
  simp [Presentation.dimension]

end Criterion

end WeilConjectures.Etale.Henselization
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Geom

variable {A A' : Type} [CommRing A] [CommRing A'] [Algebra A A']
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ Spec (.of A'))

end Geom

set_option maxHeartbeats 1600000 in

/-- Restriction to the closed fibre along a closed subscheme -/
theorem _root_.solution (K : Type) [Field K] [PerfectField K] {A A' : Type} [CommRing A]
    [CommRing A'] [Algebra A A'] [Algebra K A] [Algebra.FiniteType K A]
    (hA : Function.Surjective (algebraMap A A')) {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s' : Spec (.of Ω) ⟶ Spec (.of A')) (q : ℕ) (G : SmallEtaleAbelianSheaf (P1 A))
    (hG : HenselPair.IsTorsionSheaf G) :
    Function.Bijective (GabberAffine.res (phiY (P1.isPullback_bcMap A A') s')
      ((smallEtalePullback (psh (s' ≫ gA A A') (P1.π A))).obj G) q) := by
  set s := s' ≫ gA A A'
  letI := (rho (gA A A') s').hom.toAlgebra
  letI := (kmap A s').toAlgebra
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  letI : Algebra K A' := ((algebraMap A A').comp (algebraMap K A)).toAlgebra
  have : IsScalarTower K A A' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.FiniteType A A' :=
    Algebra.FiniteType.of_surjective (Algebra.ofId A A') hA
  have : Algebra.FiniteType K A' := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType K A) (inferInstance : Algebra.FiniteType A A')
  have : IsNoetherianRing A' := Algebra.FiniteType.isNoetherianRing K A'
  have : IsNoetherianRing (OSh s) := HenselNoeth.isNoetherianRing_OSh s
  have : IsNoetherianRing (OSh s') := HenselNoeth.isNoetherianRing_OSh s'
  have hE : P1Proper.ESurj0A48 (OSh s) := WeilConjectures.P1Proper.StrictDescent.esurj0A48_OSh_all K
  have hE' : P1Proper.ESurj0A48 (OSh s') :=
    WeilConjectures.P1Proper.StrictDescent.esurj0A48_OSh_all K
  let e := P1BaseChange.yshIso s
  let e' := P1BaseChange.yshIso s'
  rw [bijective_res_iff_comp_left e'.hom _ _ _ (P1BaseChange.bijective_res_of_isIso _ _ _),
    yshIso_phiY, ← bijective_res_iff_comp_right _ e.hom _ _
      (P1BaseChange.bijective_res_of_isIso _ _ _)]
  let G1 := (smallEtalePullback (psh s (P1.π A))).obj G
  let H := (smallEtalePullback e.hom).obj G1
  let φ : H ≅ (smallEtalePullback (P1.bcMap A (OSh s))).obj G :=
    ((smallEtalePullbackComp e.hom (psh s (P1.π A))).app G).symm ≪≫
      eqToIso (congrArg (fun k ↦ (smallEtalePullback k).obj G) (P1BaseChange.yshIso_hom_psh s))
  have hH : HenselPair.IsTorsionSheaf H :=
    GabberAffine.isTorsionSheaf_of_epi φ.inv (P1BaseChange.isTorsionSheaf_pullback _ hG)
  have hΦH : HenselPair.IsTorsionSheaf
      ((smallEtalePullback (P1.bcMap (OSh s) (OSh s'))).obj H) :=
    P1BaseChange.isTorsionSheaf_pullback _ hH
  rw [bijective_res_iff_comp_left _ _ H q
      (P1Proper.Assembly.bijective_res_P1_of_esurj hE' q _ hΦH),
    iP1_bcMap, ← bijective_res_iff_comp_right _ _ H q
      (P1Proper.Assembly.bijective_res_P1_of_esurj hE q H hH)]
  exact bijective_res_bcMap_kmap s' hA _ q

section Iso

open ProLim CohPb

variable (K : Type) [Field K] [PerfectField K] {A A' : Type} [CommRing A] [CommRing A']
  [Algebra A A'] [Algebra K A] [Algebra.FiniteType K A]
  (hA : Function.Surjective (algebraMap A A'))

end Iso

end WeilConjectures.TraceFormula.Finiteness
end

end
