-- Prove2me | solution 1 for GlobalTheory.UnramifiedCrys.norm_sub_lt_one_of_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:04:12.597033+00:00
-- url     : https://prove2.me/submissions/a3a57122-b77a-47e7-bad7-5fa5abe8f984

import Mathlib
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_8c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMemWpNormSubLtOne
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_f5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSubLtOneOfFix
import Theorems.hex_43.hex_e6.Thm_GlobalTheory_UnramifiedCrys_mem_OC
import Theorems.hex_10.hex_05.Thm_GlobalTheory_UnramifiedCrys_norm_lt_one_of_mk_eq
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ed.hex_f8.Thm_GlobalTheory_ResidueRoot_exists_pow_alg
import Theorems.hex_81.hex_e1.Thm_GlobalTheory_ResidueRoot_exists_root
import Theorems.hex_d3.hex_8a.Thm_GlobalTheory_ResidueRoot_norm_add_lt_one
import Theorems.hex_70.hex_1f.Thm_GlobalTheory_ResidueRoot_sub_one_lt_of_pow_p_pow
import Theorems.hex_07.hex_81.Thm_GlobalTheory_RingBasics_mem_OC
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_12.hex_3b.Thm_IntegralComplexMem_Bridge_RingBasics_mem_OC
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.UnramifiedCrys
variable {l : ℕ} [hl : Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)
namespace GlobalTheory.UnramifiedCrys
theorem _root_.solution (g : GQ l)
    (hg : ∀ m, 0 < m → ∀ y : OCb l, y ^ l ^ m = y → AI.actT g y = y) (x : Om l) (hx : ‖x‖ ≤ 1) :
    ‖g x - x‖ < 1 := by
  have hgx : ‖g x‖ = ‖x‖ := by
    rw [← PadicComplex.norm_extends, ← AI.actC_ext, AI.actC_norm, PadicComplex.norm_extends]
  rcases hx.lt_or_eq with h | h
  · rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hgx ▸ h) (by rwa [norm_neg]))
  obtain ⟨n, hn, hyn⟩ := GlobalTheory.ResidueRoot.exists_pow_alg x h
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' l hl.out.ne_one
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hm (dvd_zero l))
  have h3 : ‖((x : ℂ_[l]) ^ m) ^ l ^ k - 1‖ < 1 := by
    rw [← PadicComplex.norm_extends, PadicComplex.coe_eq, map_sub, map_pow, map_one,
      ← PadicComplex.coe_eq] at hyn
    rwa [← pow_mul, mul_comm]
  have h4 := GlobalTheory.ResidueRoot.sub_one_lt_of_pow_p_pow k
    (by rw [norm_pow, PadicComplex.norm_extends, h, one_pow]) h3
  obtain ⟨ζ, hζ, h5⟩ := GlobalTheory.ResidueRoot.exists_root hm0 h4
  have hζ1 : ‖ζ‖ ≤ 1 := by
    have := congrArg norm hζ
    rw [norm_pow, norm_one] at this
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hm0.ne').1 this).le
  let Z : OC l := ⟨ζ, mem_OC.2 hζ1⟩
  have hZm : Z ^ m = 1 := Subtype.ext hζ
  have hZ : Z ^ l ^ m.totient = Z := by
    have h6 := Nat.ModEq.pow_totient ((Nat.Prime.coprime_iff_not_dvd hl.out).2 hm)
    rw [pow_eq_pow_mod _ hZm, h6, ← pow_eq_pow_mod _ hZm, pow_one]
  obtain ⟨r, hr⟩ : ∃ r, m.totient = r + 1 := ⟨m.totient - 1, by
    have := Nat.totient_pos.2 hm0
    omega⟩
  rw [hr] at hZ
  let y : OCb l := ⟨fun j => Ideal.Quotient.mk (Ideal.span {((l : ℕ) : OC l)}) (Z ^ l ^ (r * j)),
    fun j => by
      show (Ideal.Quotient.mk (Ideal.span {((l : ℕ) : OC l)}) (Z ^ l ^ (r * (j + 1)))) ^ l = _
      rw [← map_pow, ← pow_mul, ← pow_succ, show r * (j + 1) + 1 = (r + 1) + r * j by ring,
        pow_add, pow_mul, hZ]⟩
  have hyc : ∀ j, PreTilt.coeff j y =
      Ideal.Quotient.mk (Ideal.span {((l : ℕ) : OC l)}) (Z ^ l ^ (r * j)) := fun j => rfl
  have hy : y ^ l ^ (r + 1) = y := by
    refine Perfection.ext (R := ModP (OC l) l) fun j => ?_
    rw [← PreTilt.coeff_def, ← PreTilt.coeff_def, map_pow, hyc]
    show (Ideal.Quotient.mk (Ideal.span {((l : ℕ) : OC l)}) (Z ^ l ^ (r * j))) ^ l ^ (r + 1) = _
    rw [← map_pow, ← pow_mul, mul_comm, pow_mul, hZ]
  have hy0 : PreTilt.coeff 0 y = Ideal.Quotient.mk (Ideal.span {((l : ℕ) : OC l)}) Z := by
    rw [hyc]; simp
  obtain ⟨y', h1, h2⟩ := AI.actT_coeff g y 0 _ hy0
  rw [hg _ (Nat.succ_pos r) y hy, hy0] at h2
  have h7 := norm_lt_one_of_mk_eq h2
  rw [h1] at h7
  have h8 : ‖AI.actC g ((x : ℂ_[l]) - ζ)‖ < 1 := by rwa [AI.actC_norm]
  rw [← PadicComplex.norm_extends, PadicComplex.coe_eq, map_sub, ← PadicComplex.coe_eq,
    ← PadicComplex.coe_eq, ← AI.actC_ext]
  have h9 := GlobalTheory.ResidueRoot.norm_add_lt_one h8
    (GlobalTheory.ResidueRoot.norm_add_lt_one (by rw [norm_neg]; exact h7 : ‖-(ζ - AI.actC g ζ)‖ < 1)
      (by rw [norm_neg]; exact h5 : ‖-((x : ℂ_[l]) - ζ)‖ < 1))
  convert h9 using 2
  rw [map_sub]
  ring
end GlobalTheory.UnramifiedCrys
