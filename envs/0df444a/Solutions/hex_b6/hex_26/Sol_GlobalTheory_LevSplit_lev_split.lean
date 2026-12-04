-- Prove2me | solution 1 for GlobalTheory.LevSplit.lev_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T21:06:16.819075+00:00
-- url     : https://prove2.me/submissions/c0521438-5165-4286-a18c-c35406413216

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Theorems.hex_9f.hex_4a.Thm_GlobalTheory_LevSplit_levFn_finOrd
import Theorems.hex_0d.hex_0d.Thm_GlobalTheory_LevSplit_levFn_eq_one
import Theorems.hex_37.hex_6b.Thm_GlobalTheory_LevSplit_mem_lev_of_red
import Theorems.hex_b7.hex_7a.Thm_GlobalTheory_LevSplit_redFn_eq_one
import Theorems.hex_58.hex_42.Thm_GlobalTheory_LevSplit_mem_St_iff
import Theorems.hex_4f.hex_0f.Thm_GlobalTheory_LevSplit_stab_transfer
import Theorems.hex_cb.hex_da.Thm_GlobalTheory_LevSplit_hatL_smul
import Theorems.hex_21.hex_e4.Thm_GlobalTheory_LevSplit_finE_mem_UA
import Theorems.hex_7d.hex_d6.Thm_GlobalTheory_LevSplit_idem_div_int
import Theorems.hex_ca.hex_43.Thm_GlobalTheory_LevSplit_exists_sep
import Theorems.hex_f7.hex_41.Thm_GlobalTheory_LevSplit_supp_fin
import Theorems.hex_3e.hex_85.Thm_GlobalTheory_LevSplit_ksph_iff
import Theorems.hex_39.hex_ba.Thm_GlobalTheory_LevSplit_comp_gen
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_9a.hex_ab.Thm_Formalism_L2_DIV_lev_le_parLev
import Theorems.hex_b9.hex_75.Thm_Formalism_L2_DIV_resS_oToS
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_5f.hex_71.Thm_GlobalTheory_T_supported_subgroup_split_commute_primeIdempotents
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LevSplit
open Formalism.IndefR.Lev Formalism.L2.DIV
variable {D : D7}
set_option maxHeartbeats 1600000
namespace GlobalTheory.LevSplit
theorem _root_.solution : ∀ {D : D7} (V : HSp D) (β : GL (Fin V.rank) (Formalism.IndefR.Lev.EAf D)) (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (N : ℕ) (L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank), Formalism.IndefR.Lev.IsBaseFrame V β Λ N → (∀ k ∈ Formalism.IndefR.Lev.levG V β L, ∃ n : ℕ, 0 < n ∧ Formalism.IndefR.Lev.levChi V β L k ^ n = 1) ∧ ∀ (P : HeightOneSpectrum (𝓞 D.host.E)) e f, IsPrimeIdem P e f → ((N : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal → (∀ PP, PP ∈ L.Pg ∨ PP ∈ L.Q → PP ≠ P ∧ ¬ Formalism.IndefR.Lev.IsConjPl PP P) → (∀ g, SuppF V f g → (g ∈ Formalism.IndefR.Lev.levG V β L ↔ g ∈ KsphC V ∅)) ∧ (∀ g ∈ Formalism.IndefR.Lev.levG V β L, SuppF V f g → Formalism.IndefR.Lev.levChi V β L g = 1) ∧ ∀ k ∈ Formalism.IndefR.Lev.levG V β L, ∃ k₁ ∈ Formalism.IndefR.Lev.levG V β L, ∃ k₂ ∈ Formalism.IndefR.Lev.levG V β L, SuppF V f k₁ ∧ SuppF V (1 - f) k₂ ∧ k = k₁ * k₂ := by
  intro D V β Λ N L hB
  obtain ⟨hfr, -, -, h01, h10⟩ := hB
  constructor
  · intro k _
    obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 (levFn_finOrd β L (finE V k))
    refine ⟨n, hn, ?_⟩
    unfold levChi
    rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
  intro P e f hP hN hPP
  obtain ⟨T1, -, T3, -⟩ := GlobalTheory.T.supported_subgroup_split_commute_primeIdempotents V
  obtain ⟨hff, hcf, hG, -⟩ := T3 P e f hP
  obtain ⟨⟨Lf, hLf⟩, hsplit, -⟩ := T1 f hff hcf
  obtain ⟨⟨Lf', hLf'⟩, -, -⟩ := T1 (1 - f) (by rw [mul_sub, mul_one, sub_mul, one_mul, hff, sub_self, sub_zero])
    (by rw [RingHom.map_sub, RingHom.map_one, hcf])
  have hinv : ∀ g, SuppF V f g → SuppF V f g⁻¹ := fun g hg => (hLf _).1 (Lf.inv_mem ((hLf _).2 hg))
  have hinv' : ∀ g, SuppF V (1 - f) g → SuppF V (1 - f) g⁻¹ := fun g hg =>
    (hLf' _).1 (Lf'.inv_mem ((hLf' _).2 hg))
  obtain ⟨u, hu⟩ := idem_div_int hP N N (by simp) hN hN
  have hu' : (u : EAf D) * (N : EAf D) = finSw D f := by
    rw [← hu, map_natCast]; rfl
  obtain ⟨φ, hφ⟩ : ∃ φ : Formalism.L2.Herm.intAf D.host.F D.host.E, (φ : EAf D) = finSw D f :=
    ⟨u * oToS D.host.F D.host.E N, hu⟩
  have hres : ∀ PP, PP ∈ L.Pg ∨ PP ∈ L.Q → resS D.host.F PP φ = 0 := by
    intro PP h
    obtain ⟨y, y', hy, hyy, a1, a2⟩ := exists_sep (hPP PP h).1 (hPP PP h).2
    obtain ⟨w, hw⟩ := idem_div_int hP y y' hyy a1 a2
    have : φ = w * oToS D.host.F D.host.E y := Subtype.ext (hφ.trans hw.symm)
    rw [this, RingHom.map_mul, resS_oToS, Ideal.Quotient.eq_zero_iff_mem.2 hy, mul_zero]
  have hred : ∀ g, SuppF V f g → finE V g ∈ St β → ∀ PP, PP ∈ L.Pg ∨ PP ∈ L.Q → redFn β PP (finE V g) = 1 :=
    fun g hg hS PP h => redFn_eq_one β PP _ hS φ (hres PP h) (hφ ▸ supp_fin V hg)
  have hlev : ∀ g, SuppF V f g → finE V g ∈ St β → g ∈ levG V β L := fun g hg hS =>
    ⟨hG g hg, mem_lev_of_red _ _ β L _ (finE_mem_UA V g) hS (hred g hg hS)⟩
  have hSt : ∀ g ∈ levG V β L, finE V g ∈ St β := fun g hg => parLev_St (lev_le_parLev hg.2)
  have a01 := hatL_smul (F := D.host.F) (L0sub V) Λ N h01
  have a10 := hatL_smul (F := D.host.F) Λ (L0sub V) N h10
  refine ⟨fun g hg => ?_, fun g hg hs => ?_, fun k hk => ?_⟩
  · have s1 := supp_fin V hg
    have s2 := supp_fin V (hinv g hg)
    rw [MonoidHom.map_inv] at s2
    rw [← hu'] at s1 s2
    rw [ksph_iff]
    constructor
    · intro h
      have := (mem_St_iff β Λ hfr _).1 (hSt g h)
      exact ⟨hG g hg, stab_transfer _ _ N u a01 a10 _ s1 this.1, stab_transfer _ _ N u a01 a10 _ s2 this.2⟩
    · rintro ⟨-, h1, h2⟩
      exact hlev g hg ((mem_St_iff β Λ hfr _).2
        ⟨stab_transfer _ _ N u a10 a01 _ s1 h1, stab_transfer _ _ N u a10 a01 _ s2 h2⟩)
  · unfold levChi
    rw [levFn_eq_one β L _ (hred g hs (hSt g hg)), Units.val_one]
  · obtain ⟨k₁, k₂, h1, h2, hk12⟩ := hsplit k
    have hφφ : (φ : EAf D) * φ = φ := by rw [hφ, ← RingHom.map_mul, hff]
    have s1 := supp_fin V h1
    have s1' := supp_fin V (hinv _ h1)
    have s2 := supp_fin V h2
    have s2' := supp_fin V (hinv' _ h2)
    rw [MonoidHom.map_inv] at s1' s2'
    rw [RingHom.map_sub, RingHom.map_one] at s2 s2'
    rw [← hφ] at s1 s1' s2 s2'
    have hk' := (mem_St_iff β Λ hfr _).1 (hSt k hk)
    have ek : finE V k = finE V k₁ * finE V k₂ := by rw [hk12, MonoidHom.map_mul]
    have m1 : k₁ ∈ levG V β L := hlev _ h1 ((mem_St_iff β Λ hfr _).2
      ⟨comp_gen _ φ hφφ _ _ _ s1 s2 (Or.inl (by rw [ek, Units.val_mul])) hk'.1,
       comp_gen _ φ hφφ _ _ _ s1' s2' (Or.inr (by rw [ek, mul_inv_rev, Units.val_mul])) hk'.2⟩)
    refine ⟨k₁, m1, k₂, ?_, h1, h2, hk12⟩
    have : k₂ = k₁⁻¹ * k := by rw [hk12, inv_mul_cancel_left]
    rw [this]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ m1) hk
end GlobalTheory.LevSplit
