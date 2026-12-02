-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HTPull.om_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:24:49.919476+00:00
-- url     : https://prove2.me/submissions/51f421f2-8762-4e0f-80f7-1d411915a491

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_d3.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackCorrespondence
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_1c.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermStalkClosedPointToBaseChange
import Definitions.hex_a9.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateLatticeLeOmegaStatement
import Definitions.hex_ac.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeDominantCompatStatement
import Definitions.hex_9e.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsBaseChangeGroupStatement
import Definitions.hex_96.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalBaseChangeStatement
import Definitions.hex_63.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsHodgeTateFunctionalStatement
import Definitions.hex_c5.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalUniqueStatement
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_6e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeMapStatement
import Definitions.hex_7a.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueEquivStatement
import Definitions.hex_65.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_QuasiFiniteGroupFiniteStatement
import Definitions.hex_30.hex_16.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionAlongOrderDividesStatement
import Definitions.hex_3b.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionAlongBaseChangeStatement
import Definitions.hex_02.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionAlongGroupPullbackStatement
import Definitions.hex_b2.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionAlongUniqueUpToIsoStatement
import Definitions.hex_cc.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OmegaLatticeDominantCompat
import Theorems.hex_4c.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_HTPull_lieBC
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_92.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_smul
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_84.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_smul
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists
import Theorems.hex_49.hex_da.Thm_GlobalTheory_T_lie_model_finite_base_change
import Theorems.hex_0f.hex_77.Thm_GlobalTheory_finitePartMap_id
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_2e.hex_6b.Thm_P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.finitePartMap_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj
attribute [local simp] P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HTPull
namespace GlobalTheory.CompanionTheory.Ar.HTPull
theorem _root_.solution {R : Type} [CommRing R] [IsLocalRing R] {X : Scheme.{0}} {x : Sp R ⟶ X} {G : Over X} [GrpObj G]
    [IsCommMonObj G] {Ω Ω' : Type} [Field Ω] [Field Ω'] {k : R →+* Ω} {ξ : Sp Ω ⟶ X}
    {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω' V'] {M : LieModel G ξ V}
    (hξ : ξ = Spec.map (CommRingCat.ofHom k) ≫ x) (hsm : Smooth G.hom) (i : Ω →+* Ω') (j : V →+ V')
    (hjs : ∀ (a : Ω) e, j (a • e) = i a • j e) (hspan : Submodule.span Ω' (Set.range j) = ⊤)
    (jd : Module.Dual Ω V →+ Module.Dual Ω' V') (hjd : ∀ w e, jd w (j e) = i (w e)) :
    ∃ (n : ℕ) (δ : Fin n → Module.Dual Ω V) (b : Fin n → V),
      (∀ a, ∃ v : epsAt x ⟶ G, IsTanAt G x v ∧
        (M.pt (b a)).left = Spec.map (CommRingCat.ofHom (dualMap k)) ≫ v.left) ∧
      (∀ a e (v : epsAt x ⟶ G), IsTanAt G x v →
        (M.pt e).left = Spec.map (CommRingCat.ofHom (dualMap k)) ≫ v.left → δ a e ∈ k.range) ∧
      ∀ u' : Module.Dual Ω' V', u' = ∑ a, u' (j (b a)) • jd (δ a) := by
  obtain ⟨L, _, _, ⟨M₀⟩⟩ := lieModel_exists X G R x
  haveI : Smooth G.hom := hsm
  obtain ⟨hfin, hproj, -⟩ := GlobalTheory.T.lie_model_finite_base_change X G R x L M₀
  haveI := hfin
  haveI := hproj
  haveI : Module.Free R L := Module.free_of_flat_of_isLocalRing
  let b := Module.finBasis R L
  obtain ⟨j₁, hj₁, hj₁s, hj₁sp, hj₁ext⟩ := lieBC k _ ξ hξ hsm M₀ M
  choose δ hδ using fun a => hj₁ext (b.coord a)
  refine ⟨_, δ, fun a => j₁ (b a), fun a => ⟨M₀.pt (b a), M₀.tan _, hj₁ _⟩, ?_, ?_⟩
  · intro a e v hv hev
    obtain ⟨l, rfl⟩ := M₀.onto v hv
    have : e = j₁ l := M.inj (Over.OverMorphism.ext (hev.trans (hj₁ l).symm))
    subst this
    rw [hδ]
    exact ⟨_, rfl⟩
  · intro u'
    obtain ⟨P, hP⟩ : ∃ P, P = u' - ∑ a, u' (j (j₁ (b a))) • jd (δ a) := ⟨_, rfl⟩
    have A0 : ∀ a', P (j (j₁ (b a'))) = 0 := by
      intro a'
      rw [hP, LinearMap.sub_apply, LinearMap.sum_apply, Finset.sum_eq_single a']
      · rw [LinearMap.smul_apply, hjd, hδ]
        simp
      · intro a _ hne
        rw [LinearMap.smul_apply, hjd, hδ]
        simp [Module.Basis.coord_apply, Finsupp.single_apply, hne.symm]
      · simp
    have A : ∀ l, P (j (j₁ l)) = 0 := fun l => by
      have hl : l ∈ Submodule.span R (Set.range b) := by
        rw [b.span_eq]; trivial
      induction hl using Submodule.span_induction with
      | mem _ h => obtain ⟨a, rfl⟩ := h; exact A0 a
      | zero => simp
      | add a b _ _ ha hb => simp [ha, hb]
      | smul r a _ ha => rw [hj₁s, hjs, map_smul, ha, smul_zero]
    have B : ∀ v, P (j v) = 0 := fun v => by
      have hv : v ∈ Submodule.span Ω (Set.range j₁) := by rw [hj₁sp]; trivial
      induction hv using Submodule.span_induction with
      | mem _ h => obtain ⟨a, rfl⟩ := h; exact A a
      | zero => simp
      | add a b _ _ ha hb => simp [ha, hb]
      | smul r a _ ha => rw [hjs, map_smul, ha, smul_zero]
    have C : P = 0 := LinearMap.ext_on hspan (by rintro _ ⟨v, rfl⟩; simpa using B v)
    rw [hP] at C
    exact sub_eq_zero.1 C
end GlobalTheory.CompanionTheory.Ar.HTPull
