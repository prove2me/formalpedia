-- Prove2me | solution 1 for GlobalTheory.TateChiQ.full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:43:51.757653+00:00
-- url     : https://prove2.me/submissions/54559a69-d828-479a-bfa1-e78e6abdfe63

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_2c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDeRhamFilGradedSymbolToTateTwist
import Definitions.hex_07.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyThetaDeRhamFilZeroConcretePeriod
import Definitions.hex_9e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfTateTwistInvariantFiniteExtension
import Definitions.hex_b7.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_NormOfVOne
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_29.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateNoTwistedInvariantsComplexPadic
import Theorems.hex_ca.hex_fe.Thm_GlobalTheory_TateChiQ_Fz_mono
import Theorems.hex_9e.hex_6d.Thm_GlobalTheory_TateChiQ_chi_eq_one
import Theorems.hex_ce.hex_15.Thm_GlobalTheory_TateChiQ_exists_gamma
import Theorems.hex_c4.hex_e8.Thm_GlobalTheory_TateChiQ_estimate
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5f.hex_ad.Thm_GlobalTheory_MemLoc_TateTwist_Fz_mono
import Theorems.hex_55.hex_47.Thm_GlobalTheory_MemLoc_TateTwist_Vz_stable
import Theorems.hex_5a.hex_b9.Thm_GlobalTheory_MemLoc_TateTwist_bound
import Theorems.hex_4c.hex_49.Thm_GlobalTheory_MemLoc_TateTwist_chi_eq_one
import Theorems.hex_fe.hex_03.Thm_GlobalTheory_MemLoc_TateTwist_decomp
import Theorems.hex_50.hex_9c.Thm_GlobalTheory_MemLoc_TateTwist_estimate
import Theorems.hex_cc.hex_18.Thm_GlobalTheory_MemLoc_TateTwist_exists_gamma
import Theorems.hex_b3.hex_1d.Thm_GlobalTheory_MemLoc_TateTwist_le_natDegree
import Theorems.hex_f2.hex_bc.Thm_GlobalTheory_MemLoc_TateTwist_pow_mem_Fz
import Theorems.hex_22.hex_e9.Thm_GlobalTheory_MemLoc_ax_sen_tate
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_9a.hex_57.Thm_P2M_FrobeniusComplexCoe_Bridge_RingBasics__C_coe_e56a5bd41671
import Theorems.hex_c3.hex_1d.Thm_P2M_GlobalTheory_MemLoc_TateTwist__C_algebraMap_2466d7673880
import Theorems.hex_1d.hex_69.Thm_P2M_GlobalTheory_RingBasics__C_coe_8a27c7944a94
import Theorems.hex_b0.hex_70.Thm_P2M_GlobalTheory_RingBasics_norm__C_167436d6efcb
import Theorems.hex_b2.hex_45.Thm_P2M_NormGaloisComplex_Bridge_RingBasics_norm__C_83b385740da8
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
import Theorems.hex_97.hex_48.Thm_UnitOfRootAlt_Bridge_CrisLoc_unitOfRootSeries_bound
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
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.TateChiQ
open GlobalTheory.MemLoc
open GlobalTheory.MemLoc.TateTwist (Fz Vz bound decomp Vz_stable le_natDegree pow_mem_Fz σC_algebraMap)
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.TateChiQ
theorem _root_.solution (ζ : ℕ → Om l) (χ : GQ l →* ℤ_[l]ˣ) (cZ0 : ζ 0 = 1) (cZs : ∀ m, ζ (m + 1) ^ l = ζ m) (cZ1 : ζ 1 ≠ 1)
    (cχ : ∀ (g : GQ l) (m : ℕ) (x : Om l), x ^ (l ^ m) = 1 → g x = x ^ (PadicInt.toZModPow m (χ g : ℤ_[l])).val) (i : ℤ) (x : ℂ_[l]) (hi : i ≠ 0)
    (hx : ∀ g : GQ l, Per.σC g x * (algebraMap ℚ_[l] ℂ_[l] ((χ g : ℤ_[l]) : ℚ_[l])) ^ i = x) : x = 0 := by
  have hcl := GlobalTheory.MemLoc.ax_sen_tate l (⨆ k, Fz (ζ k)).fixingSubgroup x fun g hg => by
    simpa [chi_eq_one ζ χ cZ0 cZs cZ1 cχ g hg] using hx g
  have happ : ∀ ε > 0, ∃ y ∈ ⨆ k, Fz (ζ k), ‖x - (y : ℂ_[l])‖ < ε := by
    intro ε hε
    obtain ⟨_, ⟨y, hy, rfl⟩, h⟩ := Metric.mem_closure_iff.1 hcl ε hε
    refine ⟨y, ?_, by rwa [dist_eq_norm] at h⟩
    rw [← InfiniteGalois.fixedField_fixingSubgroup (⨆ k, Fz (ζ k))]
    exact (IntermediateField.mem_fixedField_iff _ _).2 hy
  have hl : 0 < ‖(l : Om l)‖ := norm_pos_iff.2 (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
  set L := ‖(l : Om l)‖
  have key : ∀ ε > 0, L * ‖x‖ ≤ (L + 3) * ε := by
    intro ε hε
    obtain ⟨y₀, hy₀, hxy₀⟩ := happ ε hε
    have hy' : y₀ ∈ ((⨆ k, Fz (ζ k) : IntermediateField _ _) : Set (Om l)) := hy₀
    rw [IntermediateField.coe_iSup_of_directed (Fz_mono ζ χ cZ0 cZs cZ1 cχ).directed_le, Set.mem_iUnion] at hy'
    obtain ⟨m, hm⟩ := hy'
    have hm' : y₀ ∈ Fz (ζ (m + 1)) := Fz_mono ζ χ cZ0 cZs cZ1 cχ (Nat.le_succ m) hm
    obtain ⟨g, hg, hgc⟩ := exists_gamma ζ χ cZ0 cZs cZ1 cχ (m + 1) (Nat.le_add_left 1 m) i.natAbs (Int.natAbs_ne_zero.2 hi)
    set c : ℚ_[l] := ((χ g : ℤ_[l]) : ℚ_[l]) ^ i with hc
    have hc1 : c ≠ 1 := by
      intro h
      apply hgc
      apply Subtype.ext
      have : ((χ g : ℤ_[l]) : ℚ_[l]) ^ i.natAbs = 1 := by
        rw [← zpow_natCast]
        rcases Int.natAbs_eq_iff.1 (rfl : i.natAbs = _) with h' | h'
        · rw [← h', ← hc, h]
        · rw [← neg_eq_iff_eq_neg] at h'
          rw [← h', zpow_neg, ← hc, h, inv_one]
      simpa using this
    have hcn : ‖c‖ = 1 := by
      rw [hc, norm_zpow, PadicInt.padic_norm_e_of_padicInt, PadicInt.norm_units, one_zpow]
    have hd : 0 < ‖c - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hc1)
    obtain ⟨y, hy, hxy⟩ := happ (min ε (‖c - 1‖ * ε / 2)) (lt_min hε (by positivity))
    obtain ⟨b, hb1, hb2⟩ := estimate ζ χ cZ0 cZs cZ1 cχ (m + 1) (Nat.le_add_left 1 m) g hg c y₀ y hm' hy
    have hca : ((algebraMap ℚ_[l] (Om l) c : Om l) : ℂ_[l]) = algebraMap ℚ_[l] ℂ_[l] c := rfl
    have hcC : ‖algebraMap ℚ_[l] ℂ_[l] c‖ = 1 := by
      rw [← hca, PadicComplex.norm_extends, norm_algebraMap', hcn]
    have e1 : ‖y - y₀‖ ≤ 2 * ε := by
      rw [← PadicComplex.norm_extends, UniformSpace.Completion.coe_sub]
      have := norm_sub_le (x - (y₀ : ℂ_[l])) (x - (y : ℂ_[l]))
      rw [sub_sub_sub_cancel_left] at this
      linarith [min_le_left ε (‖c - 1‖ * ε / 2)]
    have e2 : ‖g y * algebraMap _ _ c - y‖ ≤ ‖c - 1‖ * ε := by
      rw [← PadicComplex.norm_extends, UniformSpace.Completion.coe_sub, UniformSpace.Completion.coe_mul,
        hca, ← GlobalTheory.RingBasics.σC_coe]
      have hxg := hx g
      rw [← map_zpow₀, ← hc] at hxg
      have := norm_sub_le (x - (y : ℂ_[l])) (Per.σC g (x - (y : ℂ_[l])) * algebraMap ℚ_[l] ℂ_[l] c)
      rw [norm_mul, GlobalTheory.RingBasics.norm_σC, hcC, map_sub, sub_mul, hxg, sub_sub_sub_cancel_left] at this
      linarith [min_le_right ε (‖c - 1‖ * ε / 2)]
    have e3 : L * ‖b‖ ≤ ε := by
      have : ‖c - 1‖ * (L * ‖b‖) ≤ ‖c - 1‖ * ε := by linarith
      exact le_of_mul_le_mul_left this hd
    have e4 : ‖y₀‖ ≤ ‖b‖ + ‖b - y₀‖ := by
      have := norm_sub_le b (b - y₀)
      rwa [sub_sub_cancel] at this
    have e5 : ‖x‖ ≤ ε + ‖y₀‖ := by
      have := norm_add_le (x - (y₀ : ℂ_[l])) (y₀ : ℂ_[l])
      rw [sub_add_cancel, PadicComplex.norm_extends] at this
      linarith
    nlinarith [mul_le_mul_of_nonneg_left e4 hl.le, mul_le_mul_of_nonneg_left e5 hl.le]
  have : L * ‖x‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := key (ε / (L + 3)) (by positivity)
    rwa [mul_div_cancel₀ _ (by positivity), ← zero_add ε] at this
  exact norm_le_zero_iff.1 (by by_contra h; nlinarith [mul_pos hl (not_le.1 h)])
end GlobalTheory.TateChiQ
