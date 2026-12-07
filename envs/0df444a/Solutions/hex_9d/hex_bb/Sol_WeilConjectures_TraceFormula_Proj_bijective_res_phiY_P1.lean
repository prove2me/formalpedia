-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Proj.bijective_res_phiY_P1
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T22:53:40.036373+00:00
-- url     : https://prove2.me/submissions/f37967db-e3c9-4625-974f-c67b24c50894

import Mathlib
import Definitions.hex_a4.hex_b5.Def_WeilConjectures_P1Proper_StalkClosedHeavy1
import Definitions.hex_1e.hex_a4.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedBCHeavy1
import Definitions.hex_ff.hex_c3.Def_WeilConjectures_TraceFormula_ProjP1PointsHeavy
import Theorems.hex_d3.hex_95.Thm_WeilConjectures_TraceFormula_Proj_bijective_res_bcMap_of_isAlgebraic
import Theorems.hex_cb.hex_88.Thm_WeilConjectures_TraceFormula_Proj_yshIsoW_phiY

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Proj.bijective_res_phiY_P1`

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

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.ProjLine WeilConjectures.P1Proper WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Geom

variable {W Y : Scheme.{0}} {f : Y ⟶ W} [QuasiCompact f] [QuasiSeparated f]
  {q : Y ⟶ P1 (ULift.{0} ℤ)} {c : W ⟶ SZ} (hY : IsPullback q f (P1.π (ULift.{0} ℤ)) c)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ W)

variable {W' Y' : Scheme.{0}} {f' : Y' ⟶ W'} [QuasiCompact f'] [QuasiSeparated f'] {g : W' ⟶ W} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) (s' : Spec (.of Ω) ⟶ W')

end Geom

set_option maxHeartbeats 1600000 in

/-- Restriction to the closed fibre of the projective line over a strict henselization -/
theorem _root_.solution {W Y W' Y' : Scheme.{0}} {f : Y ⟶ W} {q : Y ⟶ P1 (ULift.{0} ℤ)}
    {c : W ⟶ SZ} (hY : IsPullback q f (P1.π (ULift.{0} ℤ)) c) [QuasiCompact f] [QuasiSeparated f]
    {f' : Y' ⟶ W'} [QuasiCompact f'] [QuasiSeparated f'] {g : W' ⟶ W}
    {g' : Y' ⟶ Y} (h : IsPullback g' f' f g) [IsClosedImmersion g]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ W')
    [IsNoetherianRing (OSh (s' ≫ g))] [IsNoetherianRing (OSh s')]
    (hE : ESurj0A48 (OSh (s' ≫ g))) (hE' : ESurj0A48 (OSh s')) (n : ℕ)
    (G : SmallEtaleAbelianSheaf Y) (hG : HenselPair.IsTorsionSheaf G) :
    Function.Bijective (GabberAffine.res (phiY h s')
      ((smallEtalePullback (psh (s' ≫ g) f)).obj G) n) := by
  set s := s' ≫ g
  let _ := (rho g s').hom.toAlgebra
  let _ := (kmapG g s').toAlgebra
  let e := yshIsoW hY s
  let e' := yshIsoW (h.paste_horiz hY) s'
  rw [bijective_res_iff_comp_left e'.hom _ _ _ (P1BaseChange.bijective_res_of_isIso _ _ _),
    yshIsoW_phiY hY h s', ← bijective_res_iff_comp_right _ e.hom _ _
      (P1BaseChange.bijective_res_of_isIso _ _ _)]
  let G1 := (smallEtalePullback (psh s f)).obj G
  let H := (smallEtalePullback e.hom).obj G1
  let φ : H ≅ (smallEtalePullback (liftP1 hY s)).obj G :=
    ((smallEtalePullbackComp e.hom (psh s f)).app G).symm ≪≫
      eqToIso (congrArg (fun k ↦ (smallEtalePullback k).obj G) (yshIsoW_hom_psh hY s))
  have hH : HenselPair.IsTorsionSheaf H :=
    GabberAffine.isTorsionSheaf_of_epi φ.inv (P1BaseChange.isTorsionSheaf_pullback _ hG)
  have hΦH : HenselPair.IsTorsionSheaf
      ((smallEtalePullback (P1.bcMap (OSh s) (OSh s'))).obj H) :=
    P1BaseChange.isTorsionSheaf_pullback _ hH
  rw [bijective_res_iff_comp_left _ _ H n
      (P1Proper.Assembly.bijective_res_P1_of_esurj hE' n _ hΦH),
    iP1_bcMapG (g := g) s', ← bijective_res_iff_comp_right _ _ H n
      (P1Proper.Assembly.bijective_res_P1_of_esurj hE n H hH)]
  have : Algebra.IsAlgebraic (kG s) (kG s') := ⟨fun y ↦ by
    obtain ⟨x, rfl⟩ := surjective_kmapG g s' y
    exact isAlgebraic_algebraMap x⟩
  exact bijective_res_bcMap_of_isAlgebraic _ _ _ n

end WeilConjectures.TraceFormula.Proj
end

end
