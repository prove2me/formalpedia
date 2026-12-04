-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Growth.growth_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:38:50.948777+00:00
-- url     : https://prove2.me/submissions/bccf6bc5-37cb-4ef5-a6a9-6d3f997db5e9

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_6d.hex_95.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteProductMultipliable
import Definitions.hex_78.hex_76.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianOneByOneIsScalarStatement
import Definitions.hex_96.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalRankOneDensityUniformizerPowerStatement
import Definitions.hex_37.hex_e7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneLocalDensityAlmostAllStatement
import Definitions.hex_cb.hex_ee.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_LocalMassSeries_HermitianRankOneLocalVolumeStatement
import Definitions.hex_23.hex_56.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneLocalDensitiesProductConverges
import Theorems.hex_f0.hex_90.Thm_GlobalTheory_CompanionTheory_SW_Growth_val_le_one
import Theorems.hex_4f.hex_b8.Thm_GlobalTheory_CompanionTheory_SW_Growth_two_le_norm
import Theorems.hex_f4.hex_e4.Thm_GlobalTheory_CompanionTheory_SW_Growth_exists_exponents
import Theorems.hex_1f.hex_bc.Thm_GlobalTheory_CompanionTheory_SW_Growth_exists_den
import Theorems.hex_4e.hex_86.Thm_GlobalTheory_CompanionTheory_SW_Growth_dilSet_mono
import Theorems.hex_6c.hex_a9.Thm_GlobalTheory_CompanionTheory_SW_Growth_dilSet_unit
import Theorems.hex_12.hex_87.Thm_GlobalTheory_CompanionTheory_SW_Growth_exists_pos_mass
import Theorems.hex_93.hex_b4.Thm_GlobalTheory_CompanionTheory_SW_Growth_eventually_half
import Theorems.hex_11.hex_c7.Thm_GlobalTheory_CompanionTheory_SW_Growth_scal_fin
import Theorems.hex_c2.hex_a2.Thm_GlobalTheory_CompanionTheory_SW_Growth_dil_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_e9.Thm_GlobalTheory_CompanionTheory_SW_AbsTprod_abs_tprod
import Theorems.hex_85.hex_f3.Thm_GlobalTheory_CompanionTheory_SW_RingDiag_bd_succ_succ
import Theorems.hex_5b.hex_cd.Thm_GlobalTheory_CompanionTheory_SW_RingDiag_bd_succ_zero
import Theorems.hex_8a.hex_f6.Thm_GlobalTheory_CompanionTheory_SW_RingDiag_bd_zero_succ
import Theorems.hex_f5.hex_2c.Thm_GlobalTheory_CompanionTheory_SW_RingDiag_bd_zero_zero
import Theorems.hex_ad.hex_d0.Thm_GlobalTheory_CompanionTheory_SW_RingDiag_uni_succ_succ
import Theorems.hex_0d.hex_d9.Thm_GlobalTheory_CompanionTheory_SW_RingDiag_uni_succ_zero
import Theorems.hex_08.hex_63.Thm_GlobalTheory_CompanionTheory_SW_RingDiag_uni_zero_succ
import Theorems.hex_df.hex_cb.Thm_GlobalTheory_CompanionTheory_SW_RingDiag_uni_zero_zero
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_24.hex_a2.Thm_ReciprocityTheory_Gal_exists_den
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CompanionTheory.SW.RingDiag.bd_succ_succ
attribute [local simp] GlobalTheory.CompanionTheory.SW.RingDiag.bd_succ_zero
attribute [local simp] GlobalTheory.CompanionTheory.SW.RingDiag.bd_zero_succ
attribute [local simp] GlobalTheory.CompanionTheory.SW.RingDiag.bd_zero_zero
attribute [local simp] GlobalTheory.CompanionTheory.SW.RingDiag.uni_succ_succ
attribute [local simp] GlobalTheory.CompanionTheory.SW.RingDiag.uni_succ_zero
attribute [local simp] GlobalTheory.CompanionTheory.SW.RingDiag.uni_zero_succ
attribute [local simp] GlobalTheory.CompanionTheory.SW.RingDiag.uni_zero_zero
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Growth
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E} {d : ℕ} {b : Module.Basis (Fin d) F E}
  {lam : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fv F v)}
  {m : ∀ v : HeightOneSpectrum (𝓞 F), HermR (Fv F v) σ 1 → Measure (Fin 1 → Fin M → Fv F v ⊗[F] E)}
namespace GlobalTheory.CompanionTheory.SW.Growth
theorem _root_.solution (hσ : IsCMExt F E σ) (hJ : IsHermND σ J) (hM : 3 ≤ M) (hlam : ∀ v, IsStdV v (lam v))
    (hm : ∀ v, IsGramFib (Fv F v) σ J 1 (coordW (Fv F v) b (lam v) 1 M) (coordHerm (Fv F v) σ b (lam v) 1) (m v))
    (β : F) (hβ : β ≠ 0) (hne : ∀ v, m v (hermScal (Fv F v) σ (algebraMap F _ β)) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, ∃ a : ℕ, k < a ∧ c * (a : ℝ) ^ (Module.finrank ℚ F * (2 * M - 2)) ≤
      ∏' v, (m v (hermScal (Fv F v) σ (algebraMap F _ β)) (dilSet b v a)).toReal := by
  classical
  have hgood := eventually_half (b := b) hσ hJ hM hlam hm
  have hB := Filter.eventually_cofinite.1 hgood
  set B := hB.toFinset with hBdef
  have hBg : ∀ v, v ∉ B → ∀ s : Fv F v, s ∈ v.adicCompletionIntegers F → s ≠ 0 →
      1 / 2 ≤ (m v (hermScal (Fv F v) σ s) (latV b v)).toReal := by
    intro v hv
    simpa [B] using hv
  choose nv hnv0 hnv using fun v => exists_pos_mass b v _ (hne v)
  obtain ⟨D₀, hD₀, x, hx⟩ := exists_den β
  set N := D₀ * ∏ v ∈ B, nv v with hNdef
  have hN : 0 < N := Nat.mul_pos hD₀ (Finset.prod_pos fun v _ => hnv0 v)
  set Q := ∏ v ∈ B, Ideal.absNorm v.asIdeal with hQdef
  have hQ : 0 < Q := Finset.prod_pos fun v _ => by have := two_le_norm v; omega
  set p := Q + 1 with hpdef
  have hp2 : 2 ≤ p := by omega
  have hpB : ∀ v ∈ B, (p : 𝓞 F) ∉ v.asIdeal := by
    intro v hv hmem
    have hQm : (Q : 𝓞 F) ∈ v.asIdeal := by
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun v : HeightOneSpectrum (𝓞 F) => Ideal.absNorm v.asIdeal) hv
      rw [hQdef, hc]; push_cast
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
    have h1 : (1 : 𝓞 F) ∈ v.asIdeal := by
      have := v.asIdeal.sub_mem hmem hQm
      simpa [hpdef] using this
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have hp0 : (p : 𝓞 F) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hP : {v : HeightOneSpectrum (𝓞 F) | (p : 𝓞 F) ∈ v.asIdeal}.Finite := by
    refine (Ideal.finite_factors (I := Ideal.span {(p : 𝓞 F)}) ?_).subset ?_
    · simpa using hp0
    · intro v hv
      exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hv)
  set P := hP.toFinset with hPdef
  have hPmem : ∀ v, v ∈ P ↔ (p : 𝓞 F) ∈ v.asIdeal := by intro v; simp [P]
  have hβF : ∀ n : ℕ, 0 < n → (n : F) ^ 2 * β ≠ 0 := fun n hn =>
    mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hn.ne')) hβ
  have hint : ∀ n : ℕ, D₀ ∣ n → ∀ v, algebraMap F (Fv F v) ((n : F) ^ 2 * β) ∈ v.adicCompletionIntegers F := by
    rintro n ⟨c, rfl⟩ v
    have e : (((D₀ * c : ℕ) : F)) ^ 2 * β = algebraMap (𝓞 F) F (((D₀ * c ^ 2 : ℕ) : 𝓞 F) * x) := by
      rw [map_mul, ← hx, map_natCast]; push_cast; ring
    rw [e, HeightOneSpectrum.mem_adicCompletionIntegers]
    exact val_le_one v _
  have hfin := fun n (hn : 0 < n) => scal_fin (b := b) hσ hJ hM hlam hm (hβF n hn)
  have hhalf : ∀ n : ℕ, 0 < n → D₀ ∣ n → ∀ v, v ∉ B → 1 / 2 ≤ (mL σ b m ((n : F) ^ 2 * β) v).toReal := by
    intro n hn hd v hv
    exact hBg v hv _ (hint n hd v) ((map_ne_zero _).2 (hβF n hn))
  have hDN : D₀ ∣ N := Dvd.intro _ rfl
  have hupos : ∀ v, 0 < (mL σ b m ((N : F) ^ 2 * β) v).toReal := by
    intro v
    by_cases hv : v ∈ B
    · obtain ⟨e, he, -, -⟩ := exists_exponents (F := F) N hN
      have h := dil_eq (b := b) hσ hJ hM hlam hm v β N (e v) hN (he v).1 (he v).2
      have hnz : m v (hermScal (Fv F v) σ (algebraMap F _ β)) (dilSet b v N) ≠ 0 := by
        obtain ⟨c, hc⟩ : nv v ∣ N := (Finset.dvd_prod_of_mem nv hv).mul_left _
        intro h0
        refine hnv v (measure_mono_null ?_ h0)
        rw [hc]; exact dilSet_mono b v _ _
      have hz : mL σ b m ((N : F) ^ 2 * β) v ≠ 0 := by
        intro h0
        rw [h, h0, mul_zero] at hnz
        exact hnz rfl
      exact ENNReal.toReal_pos hz ((hfin N hN).1 v).ne
    · have := hhalf N hN hDN v hv
      linarith
  have hcop : ∀ v, (p : 𝓞 F) ∉ v.asIdeal → ∀ k : ℕ,
      mL σ b m (((N * p ^ k : ℕ) : F) ^ 2 * β) v = mL σ b m ((N : F) ^ 2 * β) v := by
    intro v hv k
    have hpk : ((p ^ k : ℕ) : 𝓞 F) ∉ v.asIdeal := by
      push_cast
      exact fun h => hv (v.isPrime.mem_of_pow_mem _ h)
    have h := dil_eq (b := b) hσ hJ hM hlam hm v ((N : F) ^ 2 * β) (p ^ k) 0 (by positivity) (by simp)
      (by simpa using fun h' => hpk ((Ideal.span_singleton_le_iff_mem _).1 h'))
    rw [dilSet_unit b v hpk] at h
    simp only [zero_mul, pow_zero, one_mul] at h
    have e : (((N * p ^ k : ℕ) : F)) ^ 2 * β = ((p ^ k : ℕ) : F) ^ 2 * ((N : F) ^ 2 * β) := by
      push_cast; ring
    rw [e]
    exact h.symm
  have hsub : Summable fun v : {v // v ∉ P} => |(mL σ b m ((N : F) ^ 2 * β) v.1).toReal - 1| :=
    (hfin N hN).2.comp_injective Subtype.val_injective
  have hC := (GlobalTheory.CompanionTheory.SW.AbsTprod.abs_tprod {v // v ∉ P} (fun v => (mL σ b m ((N : F) ^ 2 * β) v.1).toReal) hsub).2.2.1
    fun v => hupos v.1
  set C := ∏' v : {v // v ∉ P}, (mL σ b m ((N : F) ^ 2 * β) v.1).toReal with hCdef
  refine ⟨(1 / 2) ^ P.card * C, by positivity, fun k => ⟨N * p ^ k, ?_, ?_⟩⟩
  · calc k < 2 ^ k := Nat.lt_two_pow_self
      _ ≤ p ^ k := Nat.pow_le_pow_left hp2 k
      _ ≤ N * p ^ k := Nat.le_mul_of_pos_left _ hN
  set a := N * p ^ k with hadef
  have ha : 0 < a := by positivity
  have hDa : D₀ ∣ a := hDN.mul_right _
  have hw := GlobalTheory.CompanionTheory.SW.AbsTprod.abs_tprod _ (fun v => (mL σ b m ((a : F) ^ 2 * β) v).toReal) (hfin a ha).2
  obtain ⟨e, he, hfs, hprod⟩ := exists_exponents (F := F) a ha
  have hid : ∀ v, (m v (hermScal (Fv F v) σ (algebraMap F _ β)) (dilSet b v a)).toReal =
      (((Ideal.absNorm v.asIdeal : ℝ)) ^ e v) ^ (2 * M - 2) * (mL σ b m ((a : F) ^ 2 * β) v).toReal := by
    intro v
    rw [dil_eq (b := b) hσ hJ hM hlam hm v β a (e v) ha (he v).1 (he v).2, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_natCast, pow_mul]
  have hf2 : Function.HasFiniteMulSupport
      (fun v : HeightOneSpectrum (𝓞 F) => (((Ideal.absNorm v.asIdeal : ℝ)) ^ e v) ^ (2 * M - 2)) :=
    hfs.fun_comp (g := fun y : ℝ => y ^ (2 * M - 2)) (one_pow _)
  have hmul : Multipliable
      (fun v : HeightOneSpectrum (𝓞 F) => (((Ideal.absNorm v.asIdeal : ℝ)) ^ e v) ^ (2 * M - 2)) :=
    (hasProd_prod_of_ne_finset_one (s := Set.Finite.toFinset hf2) (fun v hv =>
      by_contra fun h => hv ((Set.Finite.mem_toFinset hf2).2 h))).multipliable
  rw [tprod_congr hid, hmul.tprod_mul hw.1, tprod_eq_finprod hf2, ← finprod_pow hfs, hprod, ← pow_mul]
  have hlow : (1 / 2 : ℝ) ^ P.card * C ≤ ∏' v, (mL σ b m ((a : F) ^ 2 * β) v).toReal := by
    rw [(hw.2.1 P).2]
    have e2 : ∏' v : {v // v ∉ P}, (mL σ b m ((a : F) ^ 2 * β) v.1).toReal = C :=
      tprod_congr fun v => by rw [hadef, hcop v.1 (fun h => v.2 ((hPmem _).2 h)) k]
    rw [e2]
    refine mul_le_mul_of_nonneg_right ?_ hC.le
    calc (1 / 2 : ℝ) ^ P.card = ∏ _v ∈ P, (1 / 2 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => by norm_num) fun v hv =>
        hhalf a ha hDa v fun hvB => hpB v hvB ((hPmem v).1 hv)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hlow (by positivity)
end GlobalTheory.CompanionTheory.SW.Growth
