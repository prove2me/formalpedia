-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.pick_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T15:18:59.341021+00:00
-- url     : https://prove2.me/submissions/d1bbd4a7-23f2-4d06-b960-601d4e158f3b

import Definitions.hex_a0.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickVal
import Definitions.hex_37.hex_55.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickCore
import Theorems.hex_50.hex_64.Thm_Formalism_MainNotions_Proposition5Numerics_gram_exponent_arithmetic
import Theorems.hex_6c.hex_cb.Thm_Formalism_MainNotions_Proposition5Numerics_fact_arith
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_9d.hex_1b.Thm_Formalism_GM_FrozenVariableComponents_comb_castSucc
import Theorems.hex_6e.hex_62.Thm_Formalism_GM_FrozenVariableComponents_comb_last
import Theorems.hex_10.hex_3f.Thm_Formalism_GM_FrozenVariableComponents_etaPart_apply
import Theorems.hex_68.hex_34.Thm_Formalism_GM_FrozenVariableComponents_etaPart_comb
import Theorems.hex_9d.hex_6b.Thm_Formalism_GM_FrozenVariableComponents_llPart_apply
import Theorems.hex_dc.hex_c6.Thm_Formalism_GM_FrozenVariableComponents_llPart_comb
import Theorems.hex_3b.hex_cb.Thm_Formalism_GM_M_FB_evVal_castSucc
import Theorems.hex_b5.hex_f9.Thm_Formalism_GM_M_FB_evVal_last
import Theorems.hex_7a.hex_72.Thm_Formalism_GM_M_FB_ext_castSucc
import Theorems.hex_27.hex_4e.Thm_Formalism_GM_M_FB_ext_last
import Theorems.hex_12.hex_5c.Thm_Formalism_GM_M_FB_res_apply
import Theorems.hex_f0.hex_3f.Thm_Formalism_GM_M_FB_res_ext
import Theorems.hex_21.hex_b4.Thm_Formalism_GM_M_FB_snoc_deg_castSucc
import Theorems.hex_65.hex_e6.Thm_Formalism_GM_M_FB_snoc_deg_last
import Theorems.hex_47.hex_68.Thm_Formalism_GM_M_FB_snoc_vec_castSucc
import Theorems.hex_0d.hex_48.Thm_Formalism_GM_M_FB_snoc_vec_last
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_5a.hex_00.Thm_Formalism_MainNotions_G_GLWeightTheory_dvr_fraction_field_char_zero
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_2d.hex_8c.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_mul_alt
import Theorems.hex_11.hex_77.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_natCast_padicVal
import Theorems.hex_e6.hex_9d.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_zero_alt
import Theorems.hex_e5.hex_e5.Thm_Formalism_MainNotions_G_Joints_fock_add_right
import Theorems.hex_76.hex_3a.Thm_Formalism_MainNotions_Pf14_asm
import Theorems.hex_41.hex_a0.Thm_Formalism_MainNotions_Pf14_mulV_coe
import Theorems.hex_ba.hex_47.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_monomial
import Theorems.hex_0f.hex_ef.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_mul
import Theorems.hex_a2.hex_0e.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_prod
import Theorems.hex_38.hex_57.Thm_Formalism_MainNotions_Proposition5Numerics_asm_add_right
import Theorems.hex_fe.hex_34.Thm_Formalism_MainNotions_Proposition5Numerics_coeff_oneT
import Theorems.hex_a4.hex_db.Thm_Formalism_MainNotions_Proposition5Numerics_coeff_planeCoeff
import Theorems.hex_8f.hex_d8.Thm_Formalism_MainNotions_Proposition5Numerics_fock_add_right
import Theorems.hex_67.hex_61.Thm_Formalism_MainNotions_Proposition5Numerics_fock_smul_left
import Theorems.hex_da.hex_0f.Thm_Formalism_MainNotions_Proposition5Numerics_geQ_fock
import Theorems.hex_e1.hex_f6.Thm_Formalism_MainNotions_Proposition5Numerics_leQ_mono
import Theorems.hex_b4.hex_9e.Thm_Formalism_MainNotions_Proposition5Numerics_leQ_mul
import Theorems.hex_bb.hex_12.Thm_Formalism_MainNotions_Proposition5Numerics_padicVal_expFact_le
import Theorems.hex_ee.hex_80.Thm_Formalism_MainNotions_Proposition5Numerics_vBB_attained
import Theorems.hex_a5.hex_ff.Thm_Formalism_MainNotions_Proposition5Numerics_vBB_le_coeff
import Theorems.hex_77.hex_2e.Thm_Formalism_MainNotions_Proposition5Numerics_vBB_smul
import Theorems.hex_4d.hex_93.Thm_Formalism_MainNotions_Proposition5Numerics_vK_inv
import Theorems.hex_49.hex_f7.Thm_Formalism_MainNotions_Proposition5Numerics_vK_w_pow
import Theorems.hex_10.hex_9b.Thm_Formalism_MainNotions_Proposition5Numerics_value_exact
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5b.hex_5a.Thm_P2M_Formalism_MainNotions_Proposition5Numerics_asm_coefGe__d0712997bbb3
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
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_castSucc
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_last
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_comb
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_comb
attribute [local simp] Formalism.GM.M.FB.evVal_castSucc
attribute [local simp] Formalism.GM.M.FB.evVal_last
attribute [local simp] Formalism.GM.M.FB.ext_castSucc
attribute [local simp] Formalism.GM.M.FB.ext_last
attribute [local simp] Formalism.GM.M.FB.res_apply
attribute [local simp] Formalism.GM.M.FB.res_ext
attribute [local simp] Formalism.GM.M.FB.snoc_deg_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_deg_last
attribute [local simp] Formalism.GM.M.FB.snoc_vec_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_vec_last
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
attribute [local simp] Formalism.MainNotions.Pf14.mulV_coe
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
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (p : ℕ) [hpF : Fact p.Prime] {n' r K m : ℕ} [NeZero n'] [NeZero r] [NeZero K] (O : Type) [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] (S : UniformizedDVR p O) (w : O) (hw2 : w ^ 2 = (p : O))
    (hk : m + 1 = r + K) (Fr : Frames n' r) (deg : Fin n' → ℕ) (Y : ℝ) (N₁ G' cP : ℕ)
    (d : Fin n' → ℕ) (Dn : ℝ) {J : ℕ} [NeZero J] (Dt : SignedChainData p O r J) (dPl dNo : TL J Dt.nL r → ℕ)
    (ka : ZMod J → ℕ → Fin K → ℤ) (rho : TL J Dt.nL r × Fin (r + K) → ℕ)
    (hTP : SignedChainDegreeCondition p O Fr deg Y N₁ G' cP Dt dPl ka) (hBlk : BlockOK Fr p Dt.nL d rho dPl dNo)
    (hDig : DigFacts Fr p O hk Dt.nL d)
    (hgnU : ∀ bn : TL J Dt.nL r × Fin K →₀ ℕ, gamNo Fr p Dt.nL rho bn ≠ 0 ∧ padicValRat p (gamNo Fr p Dt.nL rho bn) = 0)
    (hgpU : ∀ bp : TL J Dt.nL r × Fin r →₀ ℕ, gamPl Fr p Dt.nL rho bp ≠ 0 ∧ padicValRat p (gamPl Fr p Dt.nL rho bp) = 0)
    (hgaeq : ∀ al, algebraMap O (KK O) (Dt.ga al) = ((gamPl Fr p Dt.nL rho al : ℚ) : KK O))
    (e : Module.End (KK O) (MvPolynomial (TL J Dt.nL r × Fin K) (KK O))) (hJPOK : JPOK p O Dt dNo ka e)
    (hNo : NoAt (K := K) p O Fr cP Dt) (hSz : SizeAt (K := K) p Fr Dt.nL d Dn)
    (G : MvPolynomial (TV n' (m + 1)) (KK O)) (hdeg : HasMultideg G d) (hGint : CoefGe p G 0)
    (hMem : MemAt p O hk Fr deg Y N₁ G' cP G)
    (mo0 : TV n' (m + 1) →₀ ℕ) (hmo0 : vK p (G.coeff mo0) = 0) (hmo0d : ∀ s, multideg mo0 s = d s)
    (bp0 : TL J Dt.nL r × Fin r →₀ ℕ) (bn0 : TL J Dt.nL r × Fin K →₀ ℕ)
    (hcoef : ((levImg Fr p hk Dt.nL rho dPl dNo G).coeff bp0).coeff bn0 = G.coeff mo0)
    (hdp : ∀ x, multideg bp0 x = dPl x) (hdn : ∀ x, multideg bn0 x = dNo x)
    (hfact : ((expFact mo0 : ℕ) : ℚ) = ((cstOf Fr p Dt.nL rho dPl dNo : ℕ) : ℚ) *
        ((expFact bp0 : ℕ) : ℚ) * ((expFact bn0 : ℕ) : ℚ) * gamPl Fr p Dt.nL rho bp0 * gamNo Fr p Dt.nL rho bn0)
    (hvle : vBB (O := O) p (e ((levImg Fr p hk Dt.nL rho dPl dNo G).coeff bp0)) ≤
      vBB (O := O) p ((levImg Fr p hk Dt.nL rho dPl dNo G).coeff bp0)) :
    PickAt p O hk Fr deg Y N₁ G' cP d (kapFl p (m + 1) d) Dn G := by
  have hp := hpF.out
  have : CharZero (KK O) := dvr_fraction_field_char_zero hp S
  have hy : (levImg Fr p hk Dt.nL rho dPl dNo G).coeff bp0 ∈ Pol (KK O) K dNo := (hDig G hdeg).2.1 rho dPl dNo bp0

  have hy1 : vBB (O := O) p ((levImg Fr p hk Dt.nL rho dPl dNo G).coeff bp0) ≤ (((padicValNat p (expFact bn0) : ℚ) / 2 : ℚ) : WithTop ℚ) := by
    have := vBB_le_coeff (p := p) ((levImg Fr p hk Dt.nL rho dPl dNo G).coeff bp0) bn0
    rwa [hcoef, hmo0, zero_add] at this
  obtain ⟨q1, hq1, hq1le⟩ := WithTop.le_coe_iff.1 (le_trans hvle hy1)
  obtain ⟨nu, hnus, hnu⟩ := vBB_attained (p := p) (e ((levImg Fr p hk Dt.nL rho dPl dNo G).coeff bp0)) (by rw [hq1]; exact WithTop.coe_ne_top)
  rw [hq1] at hnu
  obtain ⟨q2, c2, hq2, hc2, hq2c⟩ := WithTop.add_eq_coe.1 hnu.symm
  have hc2' : c2 = (padicValNat p (expFact nu) : ℚ) / 2 := by exact_mod_cast hc2
  obtain ⟨Pc, hPc⟩ : ∃ Pc, Pc = planeCoeff nu (oneT e (levImg Fr p hk Dt.nL rho dPl dNo G)) := ⟨_, rfl⟩
  have hPc0 : Pc.coeff bp0 = (e ((levImg Fr p hk Dt.nL rho dPl dNo G).coeff bp0)).coeff nu := by rw [hPc, coeff_planeCoeff, coeff_oneT]
  have hPc1 : vBB (O := O) p Pc ≤ ((q2 + (padicValNat p (expFact bp0) : ℚ) / 2 : ℚ) : WithTop ℚ) := by
    have := vBB_le_coeff (p := p) Pc bp0
    rwa [hPc0, ← hq2, ← WithTop.coe_add] at this
  obtain ⟨q3, hq3, hq3le⟩ := WithTop.le_coe_iff.1 hPc1
  obtain ⟨m3, hm3s, hm3⟩ := vBB_attained (p := p) Pc (by rw [hq3]; exact WithTop.coe_ne_top)
  obtain ⟨z, hzdef⟩ : ∃ z, z = Pc.coeff m3 * (algebraMap O (KK O) w) ^ (padicValNat p (expFact m3)) := ⟨_, rfl⟩
  have hz : vK p z = (q3 : WithTop ℚ) := by
    rw [hzdef, valuation_mul_alt, vK_w_pow hp S w hw2, ← hm3, hq3]
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [valuation_zero_alt] at hz
    exact WithTop.top_ne_coe hz
  have hvF2 : vBB (O := O) p (z⁻¹ • Pc) = 0 := by
    rw [vBB_smul _ (inv_ne_zero hz0), vK_inv z q3 hz, hq3, ← WithTop.coe_add]
    simp
  have hey : e ((levImg Fr p hk Dt.nL rho dPl dNo G).coeff bp0) ∈ Pol (KK O) K dNo := (hJPOK.2.2.1 _ hy).1
  have hnud : ∀ x, multideg nu x = dNo x := ((mem_restrictSupport_iff (KK O)).1 hey) hnus
  have hmonpol : (monomial nu (1 : KK O)) ∈ Pol (KK O) K dNo := by
    rw [Pol, mem_restrictSupport_iff]
    intro mo hmo
    have : mo = nu := by
      rw [Finset.mem_coe, mem_support_iff, coeff_monomial] at hmo
      by_contra h
      exact hmo (if_neg fun h' => h h'.symm)
    rw [this]
    exact hnud
  obtain ⟨N0, cY, hNT, hcY, hNerr⟩ := hNo dNo ka rho e nu hBlk.1 hJPOK hnud
  have hXX : Dt.XX (z⁻¹ • Pc) := by
    rw [hPc]
    exact XX_smul _ z⁻¹ (hMem J Dt dPl dNo ka hTP.1 rho e hJPOK.1 nu)
  refine ⟨J, inferInstance, Dt, dPl, dNo, ka, rho, z⁻¹ • Pc, N0,
    ((cstOf Fr p Dt.nL rho dPl dNo : ℕ) : KK O) * cY * ((expFact nu : ℕ) : KK O) * z, hTP, hBlk, hXX, hvF2, hNT, ?_, ?_⟩
  · have hE : ∀ {τ : Type} (al : τ →₀ ℕ), expFact al ≠ 0 := by
      intro τ al
      unfold expFact Finsupp.prod
      exact Finset.prod_ne_zero_iff.2 fun _ _ => Nat.factorial_ne_zero _
    have hcst0 : cstOf Fr p Dt.nL rho dPl dNo ≠ 0 := by
      unfold cstOf
      exact Nat.mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => Nat.factorial_ne_zero _)
        (Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ (Nat.factorial_ne_zero _))
    have l1 : leQ (vK p ((cstOf Fr p Dt.nL rho dPl dNo : ℕ) : KK O)) (padicValNat p (cstOf Fr p Dt.nL rho dPl dNo) : ℝ) :=
      ⟨_, valuation_natCast_padicVal hp S _ hcst0, by push_cast; exact le_rfl⟩
    have l3 : leQ (vK p ((expFact nu : ℕ) : KK O)) (padicValNat p (expFact nu) : ℝ) :=
      ⟨_, valuation_natCast_padicVal hp S _ (hE nu), by push_cast; exact le_rfl⟩
    have l4 : leQ (vK p z) (q3 : ℝ) := ⟨q3, hz, le_rfl⟩
    refine leQ_mono ?_ (leQ_mul _ _ (leQ_mul _ _ (leQ_mul _ _ l1 hcY) l3) l4)
    have hfactV : (padicValNat p (expFact mo0) : ℤ) = (padicValNat p (cstOf Fr p Dt.nL rho dPl dNo) : ℤ) +
        padicValNat p (expFact bp0) + padicValNat p (expFact bn0) := by
      have ha : ((cstOf Fr p Dt.nL rho dPl dNo : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hcst0
      have hb : ((expFact bp0 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hE bp0
      have hc : ((expFact bn0 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hE bn0
      have h := congrArg (padicValRat p) hfact
      rw [padicValRat.mul (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) (hgpU bp0).1) (hgnU bn0).1,
        padicValRat.mul (mul_ne_zero (mul_ne_zero ha hb) hc) (hgpU bp0).1,
        padicValRat.mul (mul_ne_zero ha hb) hc, padicValRat.mul ha hb, (hgnU bn0).2, (hgpU bp0).2,
        padicValRat.of_nat, padicValRat.of_nat, padicValRat.of_nat, padicValRat.of_nat] at h
      exact fact_arith _ _ _ _ h
    have hfactR : (padicValNat p (expFact mo0) : ℝ) = (padicValNat p (cstOf Fr p Dt.nL rho dPl dNo) : ℝ) +
        padicValNat p (expFact bp0) + padicValNat p (expFact bn0) := by exact_mod_cast hfactV
    have hM0 : (padicValNat p (expFact mo0) : ℝ) ≤ twiceValuationFactorialProduct p d := by
      unfold twiceValuationFactorialProduct
      exact_mod_cast padicVal_expFact_le p d mo0 hmo0d
    have hS := hSz rho dPl dNo hBlk bp0 bn0 hdp hdn
    have hn0 : Dt.n0 = (padicValNat p (∏ x, (dPl x).factorial) : ℝ) / 2 := by
      unfold SignedChainData.n0
      rw [hTP.1.2.2.2.1]
    have r1 : (q3 : ℝ) ≤ (q2 : ℝ) + (padicValNat p (expFact bp0) : ℝ) / 2 := by
      have h : ((q3 : ℚ) : ℝ) ≤ ((q2 + (padicValNat p (expFact bp0) : ℚ) / 2 : ℚ) : ℝ) := Rat.cast_le.2 hq3le
      push_cast at h
      exact h
    have r2 : (q2 : ℝ) + (c2 : ℝ) = (q1 : ℝ) := by exact_mod_cast hq2c
    have r3 : (c2 : ℝ) = (padicValNat p (expFact nu) : ℝ) / 2 := by rw [hc2']; push_cast; ring
    have r4 : (q1 : ℝ) ≤ (padicValNat p (expFact bn0) : ℝ) / 2 := by
      have h : ((q1 : ℚ) : ℝ) ≤ (((padicValNat p (expFact bn0) : ℚ) / 2 : ℚ) : ℝ) := Rat.cast_le.2 hq1le
      push_cast at h
      exact h
    rw [hn0]
    exact gram_exponent_arithmetic _ _ _ _ _ _ _ _ _ _ _ _ _ _ r1 r2 r3 r4 hfactR hM0 hS
  · intro A hA hAint
    have hex := value_exact Fr p O hk Dt.nL d hDig G hdeg rho dPl dNo hBlk.1
      (fun bn => by exact_mod_cast (hgnU bn).1) e hJPOK.2.1 nu cY (hJPOK.2.2.1 _ hmonpol).1 A hA
    have hBf : Dt.Bform (z⁻¹ • Pc) A =
        z⁻¹ * fock Pc (diagK (fun bp => ((gamPl Fr p Dt.nL rho bp : ℚ) : KK O)) A) := by
      have h1 : (fun bp => ((gamPl Fr p Dt.nL rho bp : ℚ) : KK O)) = fun bp => algebraMap O (KK O) (Dt.ga bp) :=
        funext fun bp => (hgaeq bp).symm
      rw [h1, ← fock_smul_left]
      rfl
    obtain ⟨Nex, hNex⟩ : ∃ Nex, Nex = diagK (fun bn => ((gamNo Fr p Dt.nL rho bn : ℚ) : KK O)⁻¹)
      (cY • e (monomial nu 1)) := ⟨_, rfl⟩
    rw [← hNex] at hex
    have hNerr' : CoefGe p (N0 - Nex) cP := by rw [hNex]; exact hNerr
    have hsub : fock G (asm Fr p O hk Dt.nL rho A N0) -
        ((cstOf Fr p Dt.nL rho dPl dNo : ℕ) : KK O) * cY * ((expFact nu : ℕ) : KK O) * z *
          Dt.Bform (z⁻¹ • Pc) A = fock G (asm Fr p O hk Dt.nL rho A (N0 - Nex)) := by
      have h2 : asm Fr p O hk Dt.nL rho A N0 =
          asm Fr p O hk Dt.nL rho A Nex + asm Fr p O hk Dt.nL rho A (N0 - Nex) := by
        rw [← asm_add_right]
        congr 1
        ring
      have h3 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
      rw [h2, fock_add_right, hex, hBf, ← hPc]
      linear_combination (-(((cstOf Fr p Dt.nL rho dPl dNo : ℕ) : KK O) * cY * ((expFact nu : ℕ) : KK O) *
        fock Pc (diagK (fun bp => ((gamPl Fr p Dt.nL rho bp : ℚ) : KK O)) A))) * h3
    have hfin := geQ_fock S d G _ hdeg hGint (asm_coefGe' Fr p O hk Dt.nL rho hAint hNerr')
    rw [← hsub] at hfin
    exact hfin
end Formalism.MainNotions.Proposition5Numerics
