-- Prove2me | solution 1 for WeilConjectures.Etale.isIso_higherDirectImageBaseChange_of_projective_of_isClosedImmersion
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:30:06.332694+00:00
-- url     : https://prove2.me/submissions/a587b24e-b9bc-4235-8c67-67b01fefa704

import Mathlib
import Definitions.hex_1e.hex_a4.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedBCHeavy1
import Definitions.hex_ff.hex_c3.Def_WeilConjectures_TraceFormula_ProjP1PointsHeavy
import Theorems.hex_0b.hex_be.Thm_WeilConjectures_Etale_ProperBaseChange_isIso_of_bijective_res_phiY
import Theorems.hex_dc.hex_29.Thm_WeilConjectures_TraceFormula_Proj_good_Ysh

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isIso_higherDirectImageBaseChange_of_projective_of_isClosedImmersion`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
open WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.Finiteness
open WeilConjectures.Etale.ProperBaseChange (isIso_of_bijective_res_phiY)

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Proper base change along a closed immersion for projective morphisms over affine bases -/
theorem _root_.solution
    (K L : Type) [fieldK : Field K] [perfectK : PerfectField K] [fieldL : Field L]
    [perfectL : PerfectField L]
    {A B : Type} [ringA : CommRing A] [ringB : CommRing B] [algKA : Algebra K A]
    [algLB : Algebra L B] [finTypeA : Algebra.FiniteType K A] [finTypeB : Algebra.FiniteType L B]
    {Y Y' : Scheme.{0}} (f : Y ⟶ Spec (.of A)) (f' : Y' ⟶ Spec (.of B))
    [qcF : QuasiCompact f] [qsF : QuasiSeparated f] [qcF' : QuasiCompact f']
    [qsF' : QuasiSeparated f']
    {g : Spec (.of B) ⟶ Spec (.of A)} [closedG : IsClosedImmersion g] {g' : Y' ⟶ Y}
    (h : IsPullback g' f' f g)
    (N : ℕ) (j : Y ⟶ PS A N) [closedJ : IsClosedImmersion j] (hj : j ≫ ProjSpace.π A N = f)
    (N' : ℕ) (j' : Y' ⟶ PS B N') [closedJ' : IsClosedImmersion j']
    (hj' : j' ≫ ProjSpace.π B N' = f')
    (G : SmallEtaleAbelianSheaf Y) (hG : HenselPair.IsTorsionSheaf G) (q : ℕ) :
    IsIso (higherDirectImageBaseChange h q G) := by
  apply isIso_of_bijective_res_phiY
  intro Ω _ _ s'

  have compY : CompactSpace (Ysh (s' ≫ g) f) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd f (tc (s' ≫ g)))
  have qsepY : QuasiSeparatedSpace (Ysh (s' ≫ g) f) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd f (tc (s' ≫ g)))
  have compY' : CompactSpace (Ysh s' f') :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd f' (tc s'))
  have qsepY' : QuasiSeparatedSpace (Ysh s' f') :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd f' (tc s'))
  let F : SmallEtaleAbelianSheaf (Ysh (s' ≫ g) f) := (smallEtalePullback (psh (s' ≫ g) f)).obj G
  have hF : HenselPair.IsTorsionSheaf F := P1BaseChange.isTorsionSheaf_pullback (psh (s' ≫ g) f) hG
  have hF' : HenselPair.IsTorsionSheaf ((smallEtalePullback (phiY h s')).obj F) :=
    P1BaseChange.isTorsionSheaf_pullback (phiY h s') hF

  have good : Good (gκ f (s' ≫ g)) := good_Ysh K f N j hj (s' ≫ g)
  have good' : Good (gκ f' s') := good_Ysh L f' N' j' hj' s'

  have e₂ : iO s' ≫ WeilConjectures.Etale.ShStalk.psi g s' = Spec.map (CommRingCat.ofHom (kmapG g s')) ≫ iO (s' ≫ g) := by
    change Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (OSh s')))) ≫
        Spec.map (rho g s') =
      Spec.map (CommRingCat.ofHom (kmapG g s')) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (OSh (s' ≫ g)))))
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1

  let κmap : Yκ f' s' ⟶ Yκ f (s' ≫ g) :=
    pullback.map (pullback.snd f' (tc s')) (iO s') (pullback.snd f (tc (s' ≫ g))) (iO (s' ≫ g))
      (phiY h s') (Spec.map (CommRingCat.ofHom (kmapG g s'))) (WeilConjectures.Etale.ShStalk.psi g s')
      (isPullback_phiY h s').w.symm e₂
  have hsq : κmap ≫ gκ f (s' ≫ g) = gκ f' s' ≫ phiY h s' := pullback.lift_fst _ _ _
  have hsnd : κmap ≫ pullback.snd (pullback.snd f (tc (s' ≫ g))) (iO (s' ≫ g)) =
      pullback.snd (pullback.snd f' (tc s')) (iO s') ≫
        Spec.map (CommRingCat.ofHom (kmapG g s')) := pullback.lift_snd _ _ _

  have hbij : Function.Bijective (kmapG g s') := ⟨(kmapG g s').injective, surjective_kmapG g s'⟩
  have isoK : IsIso (CommRingCat.ofHom (kmapG g s')) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  have isoSpec : IsIso (Spec.map (CommRingCat.ofHom (kmapG g s'))) := inferInstance
  have hpb : IsPullback κmap (pullback.snd (pullback.snd f' (tc s')) (iO s'))
      (pullback.snd (pullback.snd f (tc (s' ≫ g))) (iO (s' ≫ g)))
      (Spec.map (CommRingCat.ofHom (kmapG g s'))) := by
    have outer := (IsPullback.of_hasPullback (pullback.snd f' (tc s')) (iO s')).paste_horiz
      (isPullback_phiY h s')
    rw [e₂] at outer
    have outer' : IsPullback (κmap ≫ gκ f (s' ≫ g)) (pullback.snd (pullback.snd f' (tc s')) (iO s'))
        (pullback.snd f (tc (s' ≫ g)))
        (Spec.map (CommRingCat.ofHom (kmapG g s')) ≫ iO (s' ≫ g)) := by
      rw [hsq]
      exact outer
    exact IsPullback.of_right outer' hsnd
      (IsPullback.of_hasPullback (pullback.snd f (tc (s' ≫ g))) (iO (s' ≫ g)))
  have isoκ : IsIso κmap := hpb.isIso_fst_of_isIso

  have h1 : Function.Bijective (GabberAffine.res (gκ f (s' ≫ g)) F q) := good F hF q
  have h2 : Function.Bijective
      (GabberAffine.res (gκ f' s') ((smallEtalePullback (phiY h s')).obj F) q) := good' _ hF' q
  have h3 : Function.Bijective
      (GabberAffine.res κmap ((smallEtalePullback (gκ f (s' ≫ g))).obj F) q) :=
    P1BaseChange.bijective_res_of_isIso κmap _ q
  have h4 : Function.Bijective (GabberAffine.res (κmap ≫ gκ f (s' ≫ g)) F q) :=
    (bijective_res_iff_comp_right κmap (gκ f (s' ≫ g)) F q h1).1 h3
  have h5 : Function.Bijective (GabberAffine.res (gκ f' s' ≫ phiY h s') F q) := by
    rw [← hsq]
    exact h4
  exact (bijective_res_iff_comp_left (gκ f' s') (phiY h s') F q h2).2 h5

end WeilConjectures.Etale
end

end
