-- Prove2me | solution 1 for GlobalTheory.ResRecip.reciprocity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:39:09.860487+00:00
-- url     : https://prove2.me/submissions/20b392fb-329f-458f-b870-48306d490bd5

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_16.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TamePairingStatement
import Definitions.hex_84.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvCupPairingOfInvCupCharactersStatement
import Definitions.hex_f1.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumInvEqZeroOfUnramifiedCocycleStatement
import Definitions.hex_94.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleUnramifiedOutsideVanishOnKernelStatement
import Definitions.hex_e5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActsTriviallyResidualOfComplexConjugateStatement
import Definitions.hex_da.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCupPairingReducedCocyclesStatement
import Definitions.hex_11.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReciprocityAuxiliaryPlacesSecondHalf
import Theorems.hex_2d.hex_6f.Thm_GlobalTheory_ResRecip_mem_NS
import Theorems.hex_dd.hex_af.Thm_GlobalTheory_ResRecip_eq_zero_of_forall_additive
import Theorems.hex_08.hex_e2.Thm_GlobalTheory_ResRecip_loc_eq_zero_of_subsingleton
import Theorems.hex_4b.hex_89.Thm_GlobalTheory_ResRecip_local_pair
import Theorems.hex_16.hex_7f.Thm_GlobalTheory_ResRecip_mem_bkOn
import Theorems.hex_83.hex_ae.Thm_GlobalTheory_ResRecip_vanish_NS
import Theorems.hex_0a.hex_22.Thm_GlobalTheory_ResRecip_spl_subset
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_88.hex_e6.Thm_GlobalTheory_PrimeToInertia_local_cohomology_vanishes
import Theorems.hex_e1.hex_a1.Thm_GlobalTheory_T_local_cup_pairing_reduced_cocycles
import Theorems.hex_d6.hex_b6.Thm_GlobalTheory_T_sum_local_inv_eq_zero_of_unramified_cocycle
import Theorems.hex_cc.hex_30.Thm_GlobalTheory_TwistDet_exists_isConjPl
import Theorems.hex_56.hex_38.Thm_GlobalTheory_TwistDet_isConjPl_unique
import Theorems.hex_e7.hex_cf.Thm_GlobalTheory_TwistDet_isPlaceOver_moveVal_cc
import Theorems.hex_e0.hex_94.Thm_GlobalTheory_TwistDet_ne_of_isSplitPl
import Theorems.hex_6b.hex_3a.Thm_GlobalTheory_TwistDet_over_refl
import Theorems.hex_5a.hex_ec.Thm_GlobalTheory_TwistDet_over_symm
import Theorems.hex_16.hex_98.Thm_GlobalTheory_TwistDet_over_trans
import Theorems.hex_14.hex_02.Thm_ReciprocityTheory_PGsh_exists_primitiveRoot
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
  GlobalTheory.Published.PoitouTate GlobalTheory.ResSel GlobalTheory.PrimeToInertia GlobalTheory.TwistDet GlobalTheory.AntiRamConj
open GlobalTheory GlobalTheory.ResRecip
namespace GlobalTheory.ResRecip
theorem _root_.solution : Cheb → PoitouTateTotallyComplex → CohDimTwo → TameLocal → LocalFiniteness → LocalTateDuality → LocalEulerChar → GlobalFiniteness → GlobalEulerChar → UnramifiedOrthogonality → Gen.ArchimedeanSignatureMatching → ∀ (D : Formalism.BasicNotions.D7) (N : NData D.R D.host D.what₂) (X : NTw D.R D.host D.what₂ D.LL0 N) (bkP : BKPh X) (i : X.Tw) (s : X.Sig i), GalHyp bkP i s → FirstHalf i s → Recip bkP i s := by
  intro _ hPT _ hT _ hLD _ _ _ _ _ D N X bkP i s h hF K _ _ _ _ hK ρ hρ M R P d φ φ' Q hM hpos hQ γ γ' hγ
  classical
  have hl : (X.l i).Prime := Fact.out
  haveI : NeZero (X.l i ^ 1) := ⟨pow_ne_zero _ hl.ne_zero⟩
  haveI : IsCMField D.host.E := D.host.isCMField_hostE
  haveI : IsAlgClosed N.Om := IsAlgClosure.isAlgClosed D.host.E
  haveI : CharZero N.Om := charZero_of_injective_algebraMap (algebraMap D.host.E N.Om).injective
  haveI : NeZero ((X.l i : ℕ) : N.Om) := ⟨Nat.cast_ne_zero.mpr hl.ne_zero⟩
  haveI := isLocalHom_of_isRes hK
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot N.Om (X.l i ^ 1)
  obtain ⟨inv, hinv, hsum⟩ := GlobalTheory.T.sum_local_inv_eq_zero_of_unramified_cocycle hPT D.host.E N.Om (X.l i) ζ hζ
  obtain ⟨haux, -, hφ⟩ := id hpos
  have hS0 : ∀ q v, Over (P q) v → v ∉ placesOver D.host.E (X.l i) ∧ v ∉ Spl (X := X) i := fun q v hv =>
    ⟨fun e => (haux.1 q v hv).2.2.2.1 (X.twistExcludedPlaces_contains_residueChar i e), fun e => (haux.1 q v hv).2.2.2.1 (spl_subset e)⟩
  have hq : ∀ q, normV (P q) ≡ 1 [MOD X.l i ^ 1] := fun q => by
    have h1 : normV (P q) ≡ 1 [MOD 2 * X.l i ^ M] := by
      have := (haux.1 q _ (over_refl _)).2.2.2.2.2
      rw [← this]
      exact (Nat.mod_modEq _ _).symm
    exact h1.of_dvd (Dvd.dvd.mul_left (pow_dvd_pow _ hM) 2)
  choose u hu using fun a : Fin R => local_pair hT h hK hρ hζ hinv (hS0 _ _ (over_refl (P (.inr a)))).1 (hq _)
    (hφ a).1 hM (d (.inr a)) (haux.2.2 _).1 (hγ a).1 (hγ a).2.1 (hφ a).2.1
  have hu0 : ∀ a, ((((u a : (ZMod (X.l i ^ 1))ˣ) : ZMod (X.l i ^ 1)).val : ℕ) : K) ≠ 0 := fun a e => by
    haveI : CharP K (X.l i ^ 1) := by
      rw [pow_one]; exact (CharP.charP_iff_prime_eq_zero hl).2 (l_eq_zero hK)
    haveI : Fact (1 < X.l i ^ 1) := ⟨by rw [pow_one]; exact hl.one_lt⟩
    rw [CharP.cast_eq_zero_iff K (X.l i ^ 1), ← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val] at e
    exact (u a).ne_zero e
  refine ⟨fun a => Units.mk0 _ (hu0 a), fun x y hx hy => ?_⟩
  refine eq_zero_of_forall_additive (l := X.l i) (fun k => by rw [nsmul_eq_mul, l_eq_zero hK, zero_mul]) _ fun lam => ?_
  choose Pb hPb using fun a : Fin R => exists_isConjPl (P (.inr a))
  have hne : ∀ a b, P (.inr a) ≠ Pb b := fun a b e => by
    have : Sum.inr b = Sum.inr a := haux.2.1 _ _ (Or.inr (e ▸ hPb b))
    obtain rfl : b = a := Sum.inr_injective this
    exact ne_of_isSplitPl (haux.1 _ _ (over_refl _)).1 (hPb b) e
  have hPbinj : Function.Injective Pb := fun a b e =>
    Sum.inr_injective (haux.2.1 (.inr a) (.inr b) (over_trans (Or.inr (hPb a)) (over_symm (Or.inr (e ▸ hPb b)))))
  have hPinj : Function.Injective fun a => P (.inr a) := fun a b e =>
    Sum.inr_injective (haux.2.1 (.inr a) (.inr b) (Or.inl e.symm))
  let Av : PlE D.host → ValuationSubring N.Om := Function.extend Pb
    (fun a => moveVal X.cc (N.plOm.1 (P (.inr a)))) N.plOm.1
  have hAb : ∀ a, Av (Pb a) = moveVal X.cc (N.plOm.1 (P (.inr a))) := fun a => hPbinj.extend_apply _ _ a
  have hAv : ∀ v, (¬ ∃ a, Pb a = v) → Av v = N.plOm.1 v := fun v hv => Function.extend_apply' _ _ v hv
  have hplace : ∀ v, IsPlaceOver (Av v) v := fun v => by
    by_cases hv : ∃ a, Pb a = v
    · obtain ⟨a, rfl⟩ := hv
      rw [hAb]
      exact isPlaceOver_moveVal_cc X (hPb a) (N.plOm.2 _)
    · rw [hAv v hv]
      exact N.plOm.2 v
  let S : Finset (PlE D.host) := (X.S0 i).filter (fun v => v ∈ placesOver D.host.E (X.l i) ∨ v ∈ Spl (X := X) i) ∪ Q
  have hmem : ∀ v, v ∈ S ↔ v ∈ placesOver D.host.E (X.l i) ∨ v ∈ Spl (X := X) i ∨ v ∈ Q := fun v => by
    rw [Finset.mem_union, Finset.mem_filter, ← or_assoc]
    exact or_congr_left ⟨fun e => e.2, fun e => ⟨e.elim (fun e => X.twistExcludedPlaces_contains_residueChar i e) fun e => spl_subset e, e⟩⟩
  have hout : ∀ v ∉ (S : Set (PlE D.host)), v ∉ placesOver D.host.E (X.l i) ∧ v ∉ Spl (X := X) i ∧ v ∉ Q := fun v hv => by
    simpa only [Finset.mem_coe, hmem, not_or] using hv
  have hxN := vanish_NS h hK (Or.inl rfl) hx hout
  have hyN := vanish_NS h hK (Or.inr hρ) hy (S := S) fun v hv => ⟨(hout v hv).1, (hout v hv).2.1, by simp⟩
  have hyI := vanish_NS h hK (Or.inr hρ) hy (S := placesOver D.host.E (X.l i) ∪ Spl (X := X) i)
    fun v hv => ⟨fun e => hv (Or.inl e), fun e => hv (Or.inr e), by simp⟩
  have hyI' : ∀ q v, Over (P q) v → ∀ B, IsPlaceOver B v → ∀ σ ∈ Ine (F := D.host.E) B, y.1 σ = 0 :=
    fun q v hv B hB σ hσ => (hyI σ (mem_NS (fun e => e.elim (hS0 q v hv).1 (hS0 q v hv).2) hB hσ)).1
  let t : ValuationSubring N.Om → ZMod (X.l i ^ 1) := fun A =>
    inv A (Submodule.Quotient.mk (locZ A (cupZ hK hρ lam x y)))
  have h0 : ∑ v ∈ S, t (Av v) = 0 :=
    hsum S (fun v hv => (hmem v).2 (Or.inl hv)) Av hplace (cupZ hK hρ lam x y) (fun g k n hn n' hn' => by
      change lam (x.1 (g * n) ⬝ᵥ red i K ρ (g * n) (y.1 (k * n'))) = lam (x.1 g ⬝ᵥ red i K ρ g (y.1 k))
      rw [x.2.2, y.2.2, (hxN n hn).1, (hyN n' hn').1, map_zero, map_zero, add_zero, add_zero, map_mul,
        Module.End.mul_apply, (hyN n hn).2]) (fun v => locZ (Av v) (cupZ hK hρ lam x y)) fun _ _ _ => rfl
  have h1 : ∑ q : Fin R ⊕ Fin R, t (Av (Sum.elim (fun a => P (.inr a)) Pb q)) = ∑ v ∈ S, t (Av v) := by
    refine Finset.sum_of_injOn (Sum.elim (fun a => P (.inr a)) Pb) (hPinj.sumElim hPbinj hne).injOn ?_ ?_ fun _ _ => rfl
    · rintro (a | a) -
      · exact (hmem _).2 (Or.inr (Or.inr ((hQ _).2 ⟨_, over_refl _⟩)))
      · exact (hmem _).2 (Or.inr (Or.inr ((hQ _).2 ⟨_, Or.inr (hPb a)⟩)))
    · intro v hv hv'
      rw [hAv v fun ⟨a, e⟩ => hv' ⟨.inr a, by simp, e⟩]
      have : (Submodule.Quotient.mk (locZ (N.plOm.1 v) (cupZ hK hρ lam x y)) : H2 _) = 0 := by
        rcases (hmem v).1 hv with e | e | e
        · exact GlobalTheory.T.local_cup_pairing_reduced_cocycles hLD D N X bkP i s h K hK ρ hρ v e (restrictCocycles1 _ _ continuous_subtype_val x)
            (restrictCocycles1 _ _ continuous_subtype_val y) (mem_bkOn hx e) (mem_bkOn hy e) lam _ fun _ _ => rfl
        · exact loc_eq_zero_of_subsingleton hK hρ lam x y v (local_cohomology_vanishes D N X bkP i s h v e K 1
            (by rw [MonoidHom.ker_one]; exact isOpen_univ) (fun g => ⟨0, by simp⟩) K (tors_field K) _ (Or.inl rfl)).2.1
        · obtain ⟨a | a, ha⟩ := (hQ v).1 e
          · exact loc_eq_zero_of_subsingleton hK hρ lam x y v (hF M R P d φ φ' hM hpos K 1
              (by rw [MonoidHom.ker_one]; exact isOpen_univ) (fun g => ⟨0, by simp⟩) K (tors_field K) _ (Or.inl rfl)
              a v ha).2.1
          · rcases ha with rfl | ha
            · exact absurd ⟨.inl a, by simp, rfl⟩ hv'
            · exact absurd ⟨.inr a, by simp, isConjPl_unique (hPb a) ha⟩ hv'
      change inv _ _ = 0
      rw [this, map_zero]
  rw [h0, Fintype.sum_sum_type, ← Finset.sum_add_distrib] at h1
  rw [map_sum, ← h1]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨e1, e2⟩ := hu a lam x y (hyI' _ _ (over_refl _) _ (N.plOm.2 _))
    (hyI' _ _ (Or.inr (hPb a)) _ (isPlaceOver_moveVal_cc X (hPb a) (N.plOm.2 _)))
  have g1 : γ' a = cConj X (γ a) := AlgEquiv.ext (hγ a).2.2
  have g2 : φ' a = cConj X (φ a) := AlgEquiv.ext (hφ a).2.2
  rw [Sum.elim_inl, Sum.elim_inr, hAb, hAv _ fun ⟨b, e⟩ => hne a b e.symm, Units.val_mk0, lam_natCast_mul]
  simp only [t]
  rw [e1, e2, form, map_sub, g1, g2]
  ring
end GlobalTheory.ResRecip
