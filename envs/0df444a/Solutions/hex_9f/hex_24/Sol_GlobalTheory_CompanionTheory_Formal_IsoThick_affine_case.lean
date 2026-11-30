-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Formal.IsoThick.affine_case
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:21:52.483054+00:00
-- url     : https://prove2.me/submissions/d16cf3b0-d088-4ddc-bd79-73e3ae1a8037

import Mathlib
import Definitions.hex_6d.hex_1e.Def_PositivityTheory_PublishedTheorems_TowerLemmas_FormalTowerLemmas_Imports
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_55.hex_5f.Def_PositivityTheory_PublishedTheorems_UnitKilling_UnitAnnihilation_UnitAnnihilators_ExistsUnitKillsOfIdempotent
import Definitions.hex_5c.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsoOfThickenings
import Theorems.hex_19.hex_91.Thm_GlobalTheory_CompanionTheory_Formal_IsoThick_bijective_of_away
import Theorems.hex_73.hex_85.Thm_GlobalTheory_CompanionTheory_Formal_IsoThick_bijective_of_isIso_pullback
import Theorems.hex_be.hex_96.Thm_P2M_GlobalTheory_CompanionTheory_Formal_IsoThick_toSpec__comp_8f7f2870bff3
import Theorems.hex_ae.hex_94.Thm_GlobalTheory_CompanionTheory_Formal_IsoThick_ring_case
import Theorems.hex_4c.hex_46.Thm_GlobalTheory_CompanionTheory_Formal_IsoThick_over_pullback_fst
import Theorems.hex_6a.hex_cc.Thm_GlobalTheory_CompanionTheory_Formal_IsoThick_over_pullback_snd
import Theorems.hex_38.hex_d0.Thm_GlobalTheory_CompanionTheory_Formal_IsoThick_isIso_pullback_conj
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out PositivityTheory.FormalThickening
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Formal GlobalTheory.CompanionTheory.Formal.IsoThick
namespace GlobalTheory.CompanionTheory.Formal.IsoThick
theorem _root_.solution {R : Type} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
    (U V : Over (Spec (CommRingCat.of R))) (g : V ⟶ U) [IsAffine U.left] [IsAffine V.left]
    [IsProper g.left] [LocallyOfFiniteType U.hom]
    (h : ∀ e, IsIso ((Over.pullback (thick R I e)).map g).left) (x : U.left)
    (hx : I ≤ (U.hom x).asIdeal) :
    ∃ s : Γ(U.left, ⊤), x ∈ U.left.basicOpen s ∧ IsIso (g.left ∣_ U.left.basicOpen s) := by
  let aU : R →+* Γ(U.left, ⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ U.hom.appTop).hom
  let aV : R →+* Γ(V.left, ⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ V.hom.appTop).hom
  letI : Algebra R Γ(U.left, ⊤) := aU.toAlgebra
  letI : Algebra R Γ(V.left, ⊤) := aV.toAlgebra
  have hcomm : ((Scheme.ΓSpecIso (.of R)).inv ≫ U.hom.appTop) ≫ g.left.appTop =
      (Scheme.ΓSpecIso (.of R)).inv ≫ V.hom.appTop := by
    rw [← Over.w g, Scheme.Hom.comp_appTop, Category.assoc]
  let φ : Γ(U.left, ⊤) →ₐ[R] Γ(V.left, ⊤) :=
    { g.left.appTop.hom with
      commutes' := fun r => congrArg (fun f => f.hom r) hcomm }
  have wU : U.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (algebraMap R Γ(U.left, ⊤))) = U.hom :=
    toSpecΓ_comp U.hom
  have wV : V.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (algebraMap R Γ(V.left, ⊤))) = V.hom :=
    toSpecΓ_comp V.hom
  let eU : U ≅ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R Γ(U.left, ⊤)))) :=
    Over.isoMk U.left.isoSpec (by simpa [Scheme.isoSpec_hom] using wU)
  let eV : V ≅ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R Γ(V.left, ⊤)))) :=
    Over.isoMk V.left.isoSpec (by simpa [Scheme.isoSpec_hom] using wV)
  have hg' : (eV.inv ≫ g ≫ eU.hom).left = Spec.map (CommRingCat.ofHom φ.toRingHom) := by
    change V.left.isoSpec.inv ≫ g.left ≫ U.left.isoSpec.hom = _
    rw [Iso.inv_comp_eq, Scheme.isoSpec_hom, Scheme.isoSpec_hom, Scheme.toSpecΓ_naturality]
    rfl
  have hbij : ∀ e : ℕ, Function.Bijective
      (Algebra.TensorProduct.map φ (AlgHom.id R (R ⧸ I ^ (e + 1)))) := by
    intro e
    refine bijective_of_isIso_pullback (T := R ⧸ I ^ (e + 1)) φ
      ((Over.pullback (thick R I e)).map (eV.inv ≫ g ≫ eU.hom)).left ?_ ?_
      (isIso_pullback_conj _ g eV eU (h e))
    · rw [← hg']
      exact over_pullback_fst (thick R I e) (eV.inv ≫ g ≫ eU.hom)
    · exact over_pullback_snd (thick R I e) (eV.inv ≫ g ≫ eU.hom)
  haveI : IsFinite g.left := IsFinite.iff_isProper_and_isAffineHom.2 ⟨inferInstance, inferInstance⟩
  have hfin : φ.toRingHom.Finite := IsFinite.finite_app g.left ⊤ (isAffineOpen_top _)
  haveI : IsLocallyNoetherian U.left := LocallyOfFiniteType.isLocallyNoetherian U.hom
  haveI : IsNoetherianRing Γ(U.left, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  obtain ⟨s, hs1, hker, hcok⟩ := ring_case φ hfin I hbij
  refine ⟨s, ?_, ?_⟩
  · have hq : (U.hom x).asIdeal = (U.left.toSpecΓ x).asIdeal.comap aU := by
      conv_lhs => rw [← wU]
      rfl
    have hJ : I.map (algebraMap R Γ(U.left, ⊤)) ≤ (U.left.toSpecΓ x).asIdeal := by
      rw [Ideal.map_le_iff_le_comap]
      exact hx.trans hq.le
    have hs : s ∉ (U.left.toSpecΓ x).asIdeal := fun hs =>
      (U.left.toSpecΓ x).isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by
        have := Ideal.sub_mem _ hs (hJ hs1)
        simpa using this))
    rw [← Scheme.toSpecΓ_preimage_basicOpen]
    exact hs
  · have hD : IsAffineOpen (U.left.basicOpen s) := (isAffineOpen_top _).basicOpen s
    rw [isIso_morphismRestrict_iff_isIso_app g.left hD, ConcreteCategory.isIso_iff_bijective]
    have e : g.left ⁻¹ᵁ U.left.basicOpen s = V.left.basicOpen (φ s) :=
      Scheme.preimage_basicOpen_top g.left s
    refine bijective_of_away g.left.appTop.hom
      (U.left.presheaf.map (homOfLE le_top).op).hom (V.left.presheaf.map (homOfLE le_top).op).hom
      _ ?_ s ?_ ?_ hker hcok
    · intro a
      have := g.left.naturality (homOfLE (le_top : U.left.basicOpen s ≤ ⊤)).op
      exact congrArg (fun f => f.hom a) this
    · exact (isAffineOpen_top _).isLocalization_of_eq_basicOpen s _ rfl
    · exact (isAffineOpen_top _).isLocalization_of_eq_basicOpen (φ s) _ e
end GlobalTheory.CompanionTheory.Formal.IsoThick
