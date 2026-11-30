-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Coc.Thick.affine_case
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:30:39.806355+00:00
-- url     : https://prove2.me/submissions/83b08703-4ff5-4672-b2d4-d67468b09538

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Definitions.hex_15.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowerSeriesExpansionInDeltaUnique
import Theorems.hex_0c.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_Coc_Thick_spec_case
import Theorems.hex_cb.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsIso_refl
import Theorems.hex_c6.hex_7d.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_refl
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Coc GlobalTheory.CompanionTheory.Ar.Coc.Thick
variable {k J : Type} [CommRing k] [CommRing J] [Algebra k J]
  {I : Type} [Fintype I] (b : Module.Basis I k J)
namespace GlobalTheory.CompanionTheory.Ar.Coc.Thick
theorem _root_.solution {U Y : Scheme.{0}} [IsAffine U] (p : Y ⟶ U) (q : Y ⟶ Sp J) (u : U ⟶ Sp k)
    (sq : IsPullback p q u (spMap (algebraMap k J))) (f : Γ(Y, ⊤)) :
    ∃! c : I → Γ(U, ⊤), f = ∑ i, p.appTop.hom (c i) * q.appTop.hom (toΓ J (b i)) := by
  let A : Type := Γ(U, ⊤)
  let g : k →+* A := (Spec.preimage (U.isoSpec.inv ≫ u)).hom
  letI : Algebra k A := g.toAlgebra
  have hg : spMap (algebraMap k A) = U.isoSpec.inv ≫ u := Spec.map_preimage _
  have sq' : IsPullback (p ≫ U.isoSpec.hom) q (spMap (algebraMap k A)) (spMap (algebraMap k J)) := by
    rw [hg]
    exact IsPullback.of_iso sq (Iso.refl _) U.isoSpec (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)
  let ψ : A →+* Γ(U, ⊤) := U.isoSpec.hom.appTop.hom.comp (toΓ A)
  haveI : IsIso U.isoSpec.hom.appTop := inferInstanceAs (IsIso (U.isoSpec.hom.app ⊤))
  have hψ : Function.Bijective ψ :=
    (ConcreteCategory.bijective_of_isIso U.isoSpec.hom.appTop).comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A)).inv)
  have hp : ∀ a : A, (p ≫ U.isoSpec.hom).appTop.hom (toΓ A a) = p.appTop.hom (ψ a) := by
    intro a
    rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
    rfl
  obtain ⟨c, hc, hu⟩ := spec_case b _ q sq' f
  refine ⟨fun i => ψ (c i), ?_, fun c' hc' => ?_⟩
  · refine Eq.trans hc (Finset.sum_congr rfl fun i _ => ?_)
    rw [hp]
  · choose d hd using fun i => hψ.2 (c' i)
    have : d = c := hu d (by
      refine Eq.trans hc' (Finset.sum_congr rfl fun i _ => ?_)
      rw [hp, hd])
    funext i
    rw [← hd i, this]
end GlobalTheory.CompanionTheory.Ar.Coc.Thick
