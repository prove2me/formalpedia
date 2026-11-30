-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.L2_decay_pointwise_estimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:42:26.4487+00:00
-- url     : https://prove2.me/submissions/daee0415-6a82-4c2e-80ec-845eb2bd5899

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_3e.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_AbsPointwiseMonoConstant
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Theorems.hex_3a.hex_15.Thm_Formalism_MainNotions_BridgeLemma_list_map_prod_le
import Theorems.hex_14.hex_79.Thm_Formalism_MainNotions_BridgeLemma_loss_factor_le_rpow
import Theorems.hex_0f.hex_90.Thm_Formalism_MainNotions_BridgeLemma_cell_weight_lemma
import Theorems.hex_7d.hex_40.Thm_Formalism_MainNotions_BridgeLemma_degree_ratio_iteration
import Theorems.hex_e7.hex_8a.Thm_Formalism_FourierDecayAlt_P_SettingConstruction_sectionExists
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c0.hex_f3.Thm_Formalism_MainNotions_BesselShellMomentBounds_hsNormSq_nonneg
import Theorems.hex_98.hex_2a.Thm_Formalism_MainNotions_BridgeLemma_cell_G_pos
import Theorems.hex_91.hex_37.Thm_Formalism_MainNotions_BridgeLemma_hsNormSq_nonneg
import Theorems.hex_6e.hex_da.Thm_Formalism_MainNotions_BridgeLemma_hsNormSq_real_smul
import Theorems.hex_72.hex_d2.Thm_Formalism_MainNotions_BridgeLemma_hsVec_norm_sq
import Theorems.hex_c7.hex_93.Thm_Formalism_MainNotions_BridgeLemma_jhUnit_le
import Theorems.hex_6f.hex_f1.Thm_Formalism_MainNotions_BridgeLemma_one_le_b
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt MeasureTheory
open scoped ENNReal
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 Cn C1 CPT CDl Cc C : ℝ)
    (hPT : 0 ≤ CPT) (hCc : 0 ≤ Cc) (hC : CPT + Cc + 6 ≤ C)
    (hA1 : VanishingOnXAndXPlusBranching.adm1 D large₂ C' Cl Cg cb Cu cT CT C0 Cn C1 CPT)
    (hA2 : VanishingOnXAndXPlusBranching.adm2 D large₂ C' Cl Cg cb Cu cT CT C0 Cn C1 CDl)
    (hP1 : VanishingOnXAndXPlusBranching.Conclusion1 D large₂ C' Cl Cg cb Cu cT CT C0 C1 Cc) (hH0 : Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0)
    (τ : D.what₂.Tau) (w w' : D.what₂.Word) (hTT : HypTT D w w') (θ : ℝ) (hθ : normWin D large₂ C1 θ)
    (W : LocW D.R.k D.R.rS) (hGW : GoodW D τ w w' θ W) (S : LocS W) (hGS : GoodS D (lamD D τ) S)
    (hdeg : S.deg = D.dsig τ) (γ : MatKR D.R.k D.R.rS) (p : Point ℂ (D.R.rS + 1)) (hRel : RelPt D W.z W.z' γ p) (θ' : ℝ)
    (hθ' : normWin D large₂ C1 θ') (νR : Measure (Mt D.R.k D.R.rS)) (hν : RMeas D W γ θ' νR)
    (l : ℕ) (hl : l ≤ D.R.rS + 1) (q : ℕ) (hq : (q : ℝ) * l ≤ Cn * D.R.k * (D.R.m : ℝ) ^ 3) :
    normalizedLocalScale D w * Gf D.R.k D.R.rS W.z W.z' γ ^ D.R.k * hsNormSq (S.J νR γ) * ‖DminN W.z W.z' γ l‖ ^ (2 * q) ≤
      lossV large₂.sc.b C D.R.m W.z W.z' γ p * (tvPr D τ w' ^ D.R.k)⁻¹ * (Module.finrank ℂ W.Wp : ℝ) *
        (large₂.sc.b ^ (CDl * (D.R.m : ℝ) ^ 2)) ^ (2 * q) := by
  have hGW2 := hGW
  obtain ⟨_, _, hz, hz', hTz, hTz', _⟩ := hGW2
  have hT : 0 < Tr D w := by
    unfold Tr; exact_mod_cast hTT.1.pos
  have hT' : 0 < Tr D w' := by
    unfold Tr; exact_mod_cast hTT.2.1.pos
  have hk1 : 1 ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
  have hm1 : 2 ≤ D.R.m := D.R.two_le_m
  obtain ⟨μsec, hμ⟩ := Formalism.FourierDecayAlt.P.SettingConstruction.sectionExists D.R.k D.R.rS W.z W.z' hk1 hz hz' (by rw [hTz]; exact hT)
    (by rw [hTz']; exact hT')
  have hl00 : l1dist (lamD D τ) (lamD D τ) = 0 := by
    unfold l1dist; simp
  have hCn0 : 0 ≤ Cn * D.R.k * (D.R.m : ℝ) ^ 3 := le_trans (by positivity) hq
  have h1 := hA1 hH0 τ w w' hTT θ hθ W hGW (lamD D τ) (by rw [hl00]; exact hCn0) S hGS μsec hμ γ p hRel θ' hθ' νR hν
  have h2 := hP1 hH0 τ w w' hTT θ hθ W hGW S hGS hdeg μsec hμ
  have hG : 0 < Gf D.R.k D.R.rS W.z W.z' γ :=
    cell_G_pos D hRel hz hz' (by rw [hTz]; exact hT) (by rw [hTz']; exact hT')
  obtain ⟨hw0, hw1⟩ := cell_weight_lemma D W.z W.z' γ p hz hz' (by rw [hTz]; exact hT) (by rw [hTz']; exact hT') hRel
  rw [hTz, hTz'] at hw0 hw1
  set G := Gf D.R.k D.R.rS W.z W.z' γ with hGd
  set X := hsNormSq (S.J νR γ) with hX
  set wt := ptWeight D.R.k D.R.rS (Tr D w) (Tr D w') p with hwt
  set n0 := normalizedLocalScale D w with hn0
  set dim : ℝ := (Module.finrank ℂ W.Wp : ℝ) with hdim
  set ti := (tvPr D τ w' ^ D.R.k)⁻¹ with hti
  set B1 := large₂.sc.b ^ (CPT * (D.R.m : ℝ) ^ 4) * (max 1 G⁻¹) ^ (CPT * (D.R.m : ℝ) ^ 2) with hB1
  set Mx := max G G⁻¹ * ((ptBlockEnds p).map fun l => (max ‖DminN W.z W.z' γ l‖ ‖DminN W.z W.z' γ l‖⁻¹) ^ (2 * (D.R.m + 4))).prod
    with hMx
  set B := large₂.sc.b ^ (CDl * (D.R.m : ℝ) ^ 2) with hB
  set P := ‖DminN W.z W.z' γ l‖ ^ (2 * q) with hP
  set R := dim * ti * large₂.sc.b ^ (Cc * (D.R.m : ℝ) ^ 2) with hR
  have hb := one_le_b large₂
  have hX0 : 0 ≤ X := hsNormSq_nonneg _
  have hn00 : 0 ≤ n0 := by rw [hn0]; unfold normalizedLocalScale; exact D.R.k_even.pow_nonneg _
  have hti0 : 0 ≤ ti := inv_nonneg.2 (D.R.k_even.pow_nonneg _)
  have hdim0 : 0 ≤ dim := Nat.cast_nonneg _
  have hB10 : 0 ≤ B1 := mul_nonneg (Real.rpow_nonneg (by linarith) _)
    (Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
  have hbc0 : 0 ≤ large₂.sc.b ^ (Cc * (D.R.m : ℝ) ^ 2) := Real.rpow_nonneg (by linarith) _
  have hR0 : 0 ≤ R := mul_nonneg (mul_nonneg hdim0 hti0) hbc0
  have hB0 : 0 ≤ B := Real.rpow_nonneg (by linarith) _
  have hP0 : 0 ≤ P := by positivity
  have hMx0 : 0 ≤ Mx := by
    apply mul_nonneg (le_trans hG.le (le_max_left _ _))
    exact (list_map_prod_le _ _ (fun l => ⟨by positivity, le_rfl⟩) _).1

  have hK : ∀ (lam'' : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (A : LocS W),
      l1dist lam'' (lamD D τ) ≤ Cn * D.R.k * (D.R.m : ℝ) ^ 3 → GoodS D lam'' A →
      ‖hsVec (jhUnit D w w' A μsec νR γ)‖ ≤ Real.sqrt (B1 / wt) := by
    intro lam'' A hr hA
    have h3 := jhUnit_le D w w' A μsec νR γ wt B1 hB10
      (hA1 hH0 τ w w' hTT θ hθ W hGW lam'' hr A hA μsec hμ γ p hRel θ' hθ' νR hν)
    refine Real.le_sqrt_of_sq_le ?_
    rw [hsVec_norm_sq, le_div_iff₀ hw0, mul_comm]
    exact h3
  have hit := degree_ratio_iteration D large₂ hA2 hH0 τ w w' hTT θ hθ W hGW l hl μsec hμ γ p hRel θ' hθ' νR hν
    (Real.sqrt (B1 / wt)) (Real.sqrt_nonneg _) hK q (lamD D τ) S hGS (by rw [hl00, zero_add]; exact hq)
  have hjh : wt * hsNormSq (jhUnit D w w' S μsec νR γ) * P ≤ B1 * B ^ (2 * q) := by
    have h4 := pow_le_pow_left₀ (by positivity) hit 2
    rw [mul_pow, mul_pow, hsVec_norm_sq, Real.sq_sqrt (div_nonneg hB10 hw0.le), ← pow_mul, ← pow_mul,
      mul_comm q 2] at h4
    calc wt * hsNormSq (jhUnit D w w' S μsec νR γ) * P
        = wt * (P * hsNormSq (jhUnit D w w' S μsec νR γ)) := by ring
      _ ≤ wt * (B ^ (2 * q) * (B1 / wt)) := mul_le_mul_of_nonneg_left h4 hw0.le
      _ = B1 * B ^ (2 * q) := by field_simp
  have key : n0 * (wt * X) * P ≤ B1 * R * B ^ (2 * q) := by
    have hrhs : 0 ≤ B1 * R * B ^ (2 * q) := by positivity
    by_cases hM : (MMv D w w' S μsec).toReal = 0
    · rcases (ENNReal.toReal_eq_zero_iff _).1 hM with h0 | h0
      · rw [h0, mul_zero] at h1
        have h5 : wt * X ≤ 0 := ENNReal.ofReal_eq_zero.1 (le_antisymm h1 bot_le)
        have h6 : wt * X = 0 := le_antisymm h5 (mul_nonneg hw0.le hX0)
        rw [h6]; simpa using hrhs
      · rw [h0] at h2
        have h5 : ENNReal.ofReal n0 = 0 := by
          by_contra hne
          rw [ENNReal.mul_top hne] at h2
          exact absurd (lt_of_le_of_lt h2 ENNReal.ofReal_lt_top) (lt_irrefl _)
        have h6 : n0 = 0 := le_antisymm (ENNReal.ofReal_eq_zero.1 h5) hn00
        rw [h6]; simpa using hrhs
    · have hpos : 0 < (MMv D w w' S μsec).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hM)
      have htop : MMv D w w' S μsec ≠ ⊤ := fun e => hM (by rw [e]; rfl)
      rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul hn00] at h2
      have h7 : n0 * (MMv D w w' S μsec).toReal ≤ R := (ENNReal.ofReal_le_ofReal_iff hR0).1 h2
      have h3 : ((MMv D w w' S μsec).toReal ^ (-(1 / 2 : ℝ))) ^ 2 = ((MMv D w w' S μsec).toReal)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le, ← Real.rpow_neg_one]
        norm_num
      have h8 : hsNormSq (jhUnit D w w' S μsec νR γ) = ((MMv D w w' S μsec).toReal)⁻¹ * X := by
        unfold jhUnit
        rw [hsNormSq_real_smul, h3]
      have h9 : X = (MMv D w w' S μsec).toReal * hsNormSq (jhUnit D w w' S μsec νR γ) := by
        rw [h8]; field_simp
      calc n0 * (wt * X) * P
          = (n0 * (MMv D w w' S μsec).toReal) * (wt * hsNormSq (jhUnit D w w' S μsec νR γ) * P) := by
            rw [h9]; ring
        _ ≤ R * (B1 * B ^ (2 * q)) :=
            mul_le_mul h7 hjh (mul_nonneg (mul_nonneg hw0.le (hsNormSq_nonneg _)) hP0) hR0
        _ = B1 * R * B ^ (2 * q) := by ring
  have hloss := loss_factor_le_rpow large₂.sc.b CPT Cc C D.R.m W.z W.z' γ p hb hm1 hPT hCc hC hG
  have hBq : 0 ≤ B ^ (2 * q) := by positivity
  calc n0 * G ^ D.R.k * X * P ≤ n0 * (wt * Mx) * X * P := by gcongr
    _ = n0 * (wt * X) * P * Mx := by ring
    _ ≤ B1 * R * B ^ (2 * q) * Mx := by gcongr
    _ = (B1 * Mx * large₂.sc.b ^ (Cc * (D.R.m : ℝ) ^ 2)) * ti * dim * B ^ (2 * q) := by rw [hR]; ring
    _ ≤ lossV large₂.sc.b C D.R.m W.z W.z' γ p * ti * dim * B ^ (2 * q) := by gcongr
end Formalism.MainNotions.BridgeLemma
