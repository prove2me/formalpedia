-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HTPull.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:12:15.098586+00:00
-- url     : https://prove2.me/submissions/36647de0-3978-46a8-90fc-61051565e3b7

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
import Theorems.hex_23.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_HTPull_forward
import Theorems.hex_09.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_HTPull_backward
import Theorems.hex_92.hex_40.Thm_GlobalTheory_CompanionTheory_Ar_HTPull_om_decomp
import Theorems.hex_c9.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_BT_CharMul_pull
import Theorems.hex_e9.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_BT_TorsionKilled_pow_eq_one
import Theorems.hex_03.hex_f1.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PullReg_stalkMap_comp_genMap
import Theorems.hex_95.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_of_pow
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_92.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_smul
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_84.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_smul
import Theorems.hex_3c.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_RegAtDom_spec_genMap
import Theorems.hex_a1.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_RegAtRing_regAt_ring
import Theorems.hex_2e.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_lieLat_carrier
import Theorems.hex_7b.hex_5a.Thm_GlobalTheory_T_hodge_tate_lattice_le_omega
import Theorems.hex_a6.hex_d3.Thm_GlobalTheory_T_lie_lattice_dominant_compat
import Theorems.hex_0f.hex_77.Thm_GlobalTheory_finitePartMap_id
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_2e.hex_6b.Thm_P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7
import Theorems.hex_36.hex_5e.Thm_PositivityTheory_HtPt_Htat_Hens_etaleColimit_isDomain
import Theorems.hex_2e.hex_df.Thm_PositivityTheory_HtPt_Htat_SeparatedTensorPullback_pull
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
namespace GlobalTheory.CompanionTheory.Ar.HTPull
theorem _root_.solution : ∀ (X X' : Scheme.{0}) (Ω Ω' : Type) [Field Ω] [Field Ω'] (ξ : Sp Ω ⟶ X) (ξ' : Sp Ω' ⟶ X') (f : X' ⟶ X) (i : Ω →+* Ω') (G : Over X) (G' : Over X') [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G'] (φ : G'.left ⟶ G.left) (V V' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω' V'] (M : LieModel G ξ V) (M' : LieModel G' ξ' V') (j : V →+ V'), IsCptGen ξ → IsCptGen ξ' → GlobalTheory.CompanionTheory.Ar.Dominates ξ' ξ f i → IsGrpPullback G' G f φ → Smooth G.hom → (∀ e, (M'.pt (j e)).left ≫ φ = Spec.map (CommRingCat.ofHom (dualMap i)) ≫ (M.pt e).left) → ∀ (jd : Module.Dual Ω V →+ Module.Dual Ω' V'), (∀ w e, jd w (j e) = i (w e)) → ∀ (N : ℕ), 0 < N → ∀ (p' : Cpt ξ') (h : genPt ξ ⤳ f p'.1), IsIntegrallyClosed (X.presheaf.stalk (f p'.1)) → IsNoetherianRing (X.presheaf.stalk (f p'.1)) → (∃ ζ : Ω, IsPrimitiveRoot ζ N) → M.IsHTFormAt N ⟨f p'.1, h⟩ 0 → M'.htLat N p' = (M.htLat N).pull ξ' f jd p' := by
  intro X X' Ω Ω' _ _ ξ ξ' f i G G' _ _ _ _ φ V V' _ _ _ _ M M' j gen gen' dom hφ hsm hj jd hjd N hN p' h hic hnoe
    hroot h0
  obtain ⟨ζ, hζ⟩ := hroot
  obtain ⟨hext, hspan, hlat⟩ := GlobalTheory.T.lie_lattice_dominant_compat X X' Ω Ω' ξ ξ' f i G G' φ V V' M M' j gen gen' dom hφ hsm hj
  have hsm' : Smooth G'.hom := MorphismProperty.of_isPullback hφ.1 hsm
  let p : Cpt ξ := ⟨f p'.1, h⟩
  let k := genMap ξ p
  let k' := genMap ξ' p'
  have hkinj : Function.Injective k := gen.inj p
  have hk'inj : Function.Injective k' := gen'.inj p'
  haveI : IsDomain (X.presheaf.stalk (f p'.1)) := hkinj.isDomain k
  haveI : IsDomain (X'.presheaf.stalk p'.1) := hk'inj.isDomain k'
  letI : Algebra (X.presheaf.stalk (f p'.1)) (X'.presheaf.stalk p'.1) := (f.stalkMap p'.1).hom.toAlgebra
  have hk : ∀ r, k' (algebraMap (X.presheaf.stalk (f p'.1)) (X'.presheaf.stalk p'.1) r) = i (k r) :=
    GlobalTheory.CompanionTheory.Ar.Flat.PullReg.stalkMap_comp_genMap dom p' h
  have hs : Function.Injective (algebraMap (X.presheaf.stalk (f p'.1)) (X'.presheaf.stalk p'.1)) := by
    intro a b e
    exact hkinj (i.injective (by rw [← hk, ← hk, e]))
  have hx : X'.fromSpecStalk p'.1 ≫ f = Spec.map (CommRingCat.ofHom
      (algebraMap (X.presheaf.stalk (f p'.1)) (X'.presheaf.stalk p'.1))) ≫ X.fromSpecStalk (f p'.1) :=
    (Scheme.SpecMap_stalkMap_fromSpecStalk f).symm
  have hξ : ξ = Spec.map (CommRingCat.ofHom k) ≫ X.fromSpecStalk (f p'.1) := (RegAtDom.spec_genMap ξ _ h).symm
  have hξ' : ξ' = Spec.map (CommRingCat.ofHom k') ≫ X'.fromSpecStalk p'.1 :=
    (RegAtDom.spec_genMap ξ' p'.1 p'.2).symm
  haveI := hic
  haveI := hnoe
  haveI : NeZero N := ⟨hN.ne'⟩

  have hfr := RegAtRing.regAt_ring X Ω ξ gen p
  haveI : IsFractionRing (regAt ξ p) Ω := hfr.1
  haveI : IsIntegrallyClosed (regAt ξ p) := hfr.2.2 hic
  have hζint : IsIntegral (regAt ξ p) ζ :=
    IsIntegral.of_pow hN (by rw [hζ.pow_eq_one]; exact isIntegral_one)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hζint
  obtain ⟨z, hz⟩ := y.2
  have hkz : k z = ζ := hz.trans hy
  have hzp : IsPrimitiveRoot z N := IsPrimitiveRoot.of_map_of_injective (by rw [hkz]; exact hζ : IsPrimitiveRoot (k z) N) hkinj
  have hN0 : (N : X'.presheaf.stalk p'.1) ≠ 0 := by
    intro e
    have e' : (N : Ω') = 0 := by simpa using congrArg k' e
    have e'' : (N : Ω) = 0 := i.injective (by simpa using e')
    exact (hζ.neZero').out e''
  have hjds : ∀ (a : Ω) (w : Module.Dual Ω V), jd (a • w) = i a • jd w := by
    intro a w
    refine LinearMap.ext_on hspan ?_
    rintro _ ⟨e, rfl⟩
    rw [hjd, LinearMap.smul_apply, LinearMap.smul_apply, hjd, smul_eq_mul, smul_eq_mul, map_mul]
  have hreg : ∀ c ∈ regAt ξ p, i c ∈ regAt ξ' p' := by
    rintro _ ⟨r, rfl⟩
    exact ⟨_, hk r⟩
  have hC : ∀ u' ∈ M'.omLat p', N • u' ∈ (M.htLat N).pull ξ' f jd p' := by
    intro u' hu'
    have hu'' : ∀ e ∈ M'.lat p', u' e ∈ regAt ξ' p' := hu'
    obtain ⟨n, δ, b, hb, hδ, hdec⟩ := HTPull.om_decomp (M := M) hξ hsm i j hext.1 hspan jd hjd
    have hδom : ∀ a, δ a ∈ M.omLat p := by
      intro a
      show ∀ e ∈ M.lat p, δ a e ∈ regAt ξ p
      intro e he
      obtain ⟨v, hv, hev⟩ := ((lieLat_carrier X G Ω ξ V M p).1 e).1 he
      exact hδ a e v hv hev
    have hNδ : ∀ a, (N : Ω) • δ a ∈ M.htLat N p := fun a =>
      (GlobalTheory.T.hodge_tate_lattice_le_omega X Ω ξ G V M N p gen hsm).2 h0 (δ a) (hδom a)
    have hc : ∀ a, u' (j (b a)) ∈ regAt ξ' p' := by
      intro a
      apply hu''
      rw [hlat]
      exact Submodule.subset_span ⟨h, b a, Submodule.subset_span (hb a), rfl⟩
    rw [hdec u', Finset.smul_sum]
    refine sum_mem fun a _ => ?_
    have e1 : N • (u' (j (b a)) • jd (δ a)) = u' (j (b a)) • jd ((N : Ω) • δ a) := by
      rw [Nat.cast_smul_eq_nsmul, map_nsmul, smul_comm]
    rw [e1]
    exact Submodule.smul_mem _ (⟨_, hc a⟩ : regAt ξ' p') (Submodule.subset_span ⟨h, _, hNδ a, rfl⟩)
  apply le_antisymm
  · refine Submodule.span_le.2 fun w' hw' => ?_
    obtain ⟨w, hwF, u', rfl, hu⟩ := HTPull.backward (M := M) (M' := M') hs hx hφ hsm hk hξ hξ' hj hN hN0 hzp h0 jd hjd hw'
    have hu' : u' ∈ M'.omLat p' := by
      intro e he
      obtain ⟨v, hv, hev⟩ := ((lieLat_carrier X' G' Ω' ξ' V' M' p').1 e).1 he
      exact hu e v hv hev
    exact add_mem (Submodule.subset_span ⟨h, w, Submodule.subset_span hwF, rfl⟩) (hC u' hu')
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨h', e, he, rfl⟩
    show jd e ∈ M'.htLat N p'
    have he' : e ∈ M.htLat N p := he
    clear he
    induction he' using Submodule.span_induction with
    | mem w hw =>
      exact Submodule.subset_span (HTPull.forward (M := M) (M' := M') hs hx hφ hsm hk hξ' hj (hjd w) hw)
    | zero => simp
    | add a b _ _ ha hb => simpa using add_mem ha hb
    | smul c a _ ha =>
      have e1 : jd (c • a) = i c • jd a := hjds c a
      rw [e1]
      exact Submodule.smul_mem _ (⟨i c, hreg c c.2⟩ : regAt ξ' p') ha
end GlobalTheory.CompanionTheory.Ar.HTPull
