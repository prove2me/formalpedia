-- Prove2me | solution 1 for GlobalTheory.HerrClass.herr_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:29:12.226908+00:00
-- url     : https://prove2.me/submissions/55bbbf84-85b5-47ad-8ae0-bceaa95cab79

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_db.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocalLatticeRepresentationSpace
import Theorems.hex_67.hex_58.Thm_GlobalTheory_HerrClass_onto_and_kernel
import Theorems.hex_f1.hex_1a.Thm_GlobalTheory_HerrClass_clK_natural
import Theorems.hex_4b.hex_f0.Thm_GlobalTheory_HerrClass_eq_one_of_pow
import Theorems.hex_95.hex_a2.Thm_GlobalTheory_HerrClass_mem_of_gen
import Theorems.hex_8a.hex_10.Thm_GlobalTheory_HerrClass_GK_le_fix
import Theorems.hex_a5.hex_ea.Thm_GlobalTheory_HerrClass_mem_of_tors_gen
import Theorems.hex_f7.hex_ba.Thm_GlobalTheory_HerrClass_exists_level
import Theorems.hex_ff.hex_37.Thm_GlobalTheory_HerrClass_algebraMap_RW_injective
import Theorems.hex_db.hex_93.Thm_GlobalTheory_HerrClass_gRW_mul
import Theorems.hex_e3.hex_1b.Thm_GlobalTheory_HerrClass_phi_gRW
import Theorems.hex_c4.hex_37.Thm_GlobalTheory_HerrClass_t2Space_localLattice_representationSpace
import Theorems.hex_16.hex_e0.Thm_GlobalTheory_HerrClass_res_pow_eq_one_iff
import Theorems.hex_b7.hex_97.Thm_GlobalTheory_HerrClass_mem_GKs_iff
import Theorems.hex_fb.hex_cd.Thm_GlobalTheory_HerrClass_norm_of_res_gam
import Theorems.hex_43.hex_85.Thm_GlobalTheory_HerrClass_norm_of_res_gamK
import Theorems.hex_90.hex_36.Thm_GlobalTheory_HerrClass_mem_DelF_iff
import Theorems.hex_dd.hex_30.Thm_GlobalTheory_HerrClass_card_torsion
import Theorems.hex_61.hex_e1.Thm_GlobalTheory_HerrClass_ker_le_GKs
import Theorems.hex_46.hex_55.Thm_GlobalTheory_HerrClass_mem_herrCocycles_of_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d5.hex_01.Thm_GlobalTheory_Cyc_cyc_basic
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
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
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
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
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HerrClass
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
set_option maxHeartbeats 1600000
namespace GlobalTheory.HerrClass
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), adm9 D HW F → ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let S := sit D.loc HW l (D.locA l) K s LL h; let E : S.Comparison₂ := ((F l).E K s LL h).tie; HerrAat S ∧ HerrAsat S := by
  intro D HW F h9 l _ K s LL h S E
  obtain ⟨hF, hD⟩ := h9 l K s LL h
  have hl : l.Prime := Fact.out
  let P := D.loc l
  let W := (HW l).W K s LL h
  have hWs : W.s = s := (HW l).W_s K s LL h
  have hχ : IsCyc P.χQ := P.χQ_cyc
  have ha : IsActC (D.locA l).actC := ⟨(D.locA l).actC_ext, (D.locA l).actC_norm⟩
  obtain ⟨-, -, hG⟩ := cyc_basic l P.χQ hχ
  have hmul : ∀ g h x, S.gR (g * h) x = S.gR g (S.gR h x) := fun g h x =>
    gRW_mul (D.locA l) LL _ _ x
  have hφ : ∀ g x, S.φR (S.gR g x) = S.gR g (S.φR x) := fun g x => phi_gRW (D.locA l) LL _ x
  have hinj : Function.Injective (algebraMap S.O S.RW) := algebraMap_RW_injective LL
  have hT : ∀ T : LocLat S.G S.Qp S.LL S.O, T2Space T.V := fun T => t2Space_localLattice_representationSpace LL T
  have hH0 : ∀ x ∈ Hinf K, x ∈ (K0 K).fixingSubgroup := fun x hx y =>
    hx ⟨y.1, (le_sup_left : K0 K ≤ Kinf K) y.2⟩
  have hH : Hinf K ≤ GK K := by
    intro x hx
    have h1 : x ∈ Gj K s := ((hG K x (hH0 x hx)).1 s).2 (by
      rw [(hG K x (hH0 x hx)).2.1 hx, Units.val_one, sub_self, norm_zero]
      positivity)
    exact fun y => h1 ⟨y.1, h.2.2.1 y.2⟩
  refine ⟨fun hi T => ?_, fun T => ?_⟩
  · obtain ⟨j₀, N, hj, hN, hN2, hpow⟩ := exists_level hχ K (fun e => hi ((P.PD_p K).trans e))
    have hN0 : N ≠ 0 := by rintro rfl; exact hN (dvd_zero _)
    have htor : ∀ δ ∈ W.DelF, δ ^ N = 1 := by
      intro δ hδ
      obtain ⟨g, rfl⟩ := W.resΓ_onto δ
      obtain ⟨k, hk, hk'⟩ := (W.DelF_def _).1 hδ
      rw [res_pow_eq_one_iff] at hk' ⊢
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      refine eq_one_of_pow hj (hpow g g.2) hk.ne' ?_
      rw [← pow_mul, mul_comm, pow_mul, ← Units.val_pow_eq_pow_val, hk', Units.val_one, one_pow]
    have h1Δ : (1 : W.Gam) ∈ W.DelF := (mem_DelF_iff W _).2 (one_mem _)
    have hd : ¬ l ∣ W.DelF.card := by
      intro hdv
      haveI : Finite ↥(CommGroup.torsion W.Gam) := Nat.finite_of_card_ne_zero (by
        rw [card_torsion]; exact Finset.card_ne_zero.2 ⟨1, h1Δ⟩)
      rw [← card_torsion] at hdv
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' l hdv
      apply hN
      rw [← hx, orderOf_dvd_iff_pow_eq_one]
      exact Subtype.ext (htor x ((mem_DelF_iff W _).2 x.2))
    have hu : IsUnit (W.DelF.card : ↥(OL LL)) := by
      have h1 : IsUnit (W.DelF.card : ℤ_[l]) := by
        rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
        exact (Nat.Prime.coprime_iff_not_dvd hl).2 hd
      simpa using h1.map (algebraMap ℤ_[l] ↥(OL LL))
    have h2 : S.PD.p = 2 → W.DelF = {1} := by
      intro e
      rw [Finset.eq_singleton_iff_unique_mem]
      refine ⟨h1Δ, fun x hx => ?_⟩
      have := htor x hx
      rwa [hN2 ((P.PD_p K).symm.trans e), pow_one] at this
    have hmemΔ : ∀ g : ↥(GK K), P.χQ g ^ N = 1 → W.resΓ g ∈ W.DelF := fun g hg =>
      (W.DelF_def _).2 ⟨N, Nat.pos_of_ne_zero hN0, (res_pow_eq_one_iff W g N).2 hg⟩
    have hden : ∀ U : Subgroup ↥(GK K), IsClosed (U : Set ↥(GK K)) →
        (∀ g, (W.resΓ g ∈ W.DelF ∨ W.resΓ g = W.gamK) → g ∈ U) → ∀ g, g ∈ U := by
      intro U hU hp g
      obtain ⟨γ, hγ⟩ := W.resΓ_onto W.gamK
      refine mem_of_tors_gen ha hχ K hH hj hN hd hpow (fun x hx hx' => ?_) U hU
        (fun x hx => hp x (Or.inl (hmemΔ x hx))) γ (hp γ (Or.inr hγ))
        (fun x => norm_of_res_gamK W γ x hγ) g
      refine (res_pow_eq_one_iff W ⟨x, hx⟩ _).1 ?_
      have h3 := pow_card_eq_one' (x := (⟨_, (mem_DelF_iff W _).1 (hmemΔ ⟨x, hx⟩ hx')⟩ :
        ↥(CommGroup.torsion W.Gam)))
      rw [card_torsion] at h3
      exact congrArg Subtype.val h3
    haveI := hT T
    obtain ⟨k1, k2⟩ := onto_and_kernel E hmul hφ hinj hF hD T (MonoidHom.id S.G) (Hker S).subtype
      continuous_subtype_val (fun _ => rfl) (fun _ _ e => e) T.ρ (fun _ _ => rfl) T.L rfl
      S.W.DelF h1Δ
      (fun x hx y hy => (mem_DelF_iff W _).2
        (mul_mem ((mem_DelF_iff W _).1 hx) ((mem_DelF_iff W _).1 hy)))
      (fun x hx => (mem_DelF_iff W _).2 (inv_mem ((mem_DelF_iff W _).1 hx)))
      (fun δ _ => S.W.resΓ_onto δ) hu S.W.gamK (S.W.resΓ_onto _) hden (S.W.wachCocyclesDelta T)
      (fun y z h1 h3 => ⟨mem_herrCocycles_of_eq _ _ y z h1, by
        simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker]
        intro δ hδ
        simp [h3 δ hδ]⟩)
      (S.W.clK T) (E.clK_def h2 T)
    refine ⟨k1, k2, fun T' f pr pr' e => ?_⟩
    haveI := hT T'
    exact clK_natural E hinj hF h2 hden T T' f pr pr' e
  · haveI := hT T
    obtain ⟨γ, hγ⟩ := W.resΓ_onto W.gam
    have hγs : γ ∈ W.GKs := (mem_GKs_iff W γ).2 (norm_of_res_gam W γ hγ).le
    have hden : ∀ U : Subgroup ↥W.GKs, IsClosed (U : Set ↥W.GKs) →
        (∀ g : ↥W.GKs, (W.resΓ g ∈ ({1} : Finset W.Gam) ∨ W.resΓ g = W.gam) → g ∈ U) →
        ∀ g, g ∈ U := by
      intro U hU hp g
      refine mem_of_gen (j := W.s) ha hχ K (hWs ▸ ⟨h.1, h.2.1⟩)
        ((GK K).subtype.comp W.GKs.subtype)
        (Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal) U hU
        (fun x hx => ?_) ⟨γ, hγs⟩ (hp _ (Or.inr hγ))
        ⟨((hG K _ (GK_le_fix K γ.2)).1 _).2 (norm_of_res_gam W γ hγ).le, norm_of_res_gam W γ hγ⟩ g
        (((hG K _ (GK_le_fix K g.1.2)).1 _).2 ((mem_GKs_iff W g.1).1 g.2))
      have h1 : W.resΓ ⟨x, hH hx⟩ = 1 := by
        have := (res_pow_eq_one_iff W ⟨x, hH hx⟩ 1).2 (by
          rw [pow_one]; exact (hG K x (hH0 x hx)).2.1 hx)
        rwa [pow_one] at this
      exact ⟨⟨⟨x, hH hx⟩, ker_le_GKs W h1⟩, hp _ (Or.inl (Finset.mem_singleton.2 h1)), rfl⟩
    obtain ⟨k1, k2⟩ := onto_and_kernel E hmul hφ hinj hF hD T S.W.GKs.subtype
      (Subgroup.inclusion (ker_le_GKs W)) (continuous_inclusion (ker_le_GKs W)) (fun _ => rfl)
      Subtype.val_injective (T.ρ.comp S.W.GKs.subtype) (fun _ _ => rfl) (resLat T S.W.GKs) rfl
      {1} (Finset.mem_singleton_self _) (by simp) (by simp)
      (fun δ hδ => ⟨1, by rw [Finset.mem_singleton.1 hδ, map_one, map_one]⟩) (by simp) S.W.gam
      ⟨⟨γ, hγs⟩, hγ⟩ hden (S.W.divisibleCocycles T) (fun y z h1 _ => mem_herrCocycles_of_eq _ _ y z h1) (S.W.cl T)
      (fun pr b hb => by
        obtain ⟨c, hc, hc'⟩ := E.cl_def T pr b hb
        exact ⟨c, hc, fun g t ht =>
          ⟨fun hg => (hc' g t ht).1 (Finset.mem_singleton.1 hg), (hc' g t ht).2⟩⟩)
    refine ⟨k1, fun w => (k2 w).trans ⟨fun ⟨m, _, hm⟩ => ⟨m, hm⟩, fun ⟨m, hm⟩ => ⟨m, ?_, hm⟩⟩⟩
    intro δ hδ
    rw [Finset.mem_singleton.1 hδ, S.W.γD_one]
end GlobalTheory.HerrClass
