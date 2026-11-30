-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.heightStatement_of_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:55:20.676332+00:00
-- url     : https://prove2.me/submissions/82c5d45f-153f-4052-9568-d71f0347dcd7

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
import Theorems.hex_70.hex_67.Thm_Formalism_MainNotions_BridgeLemma_one_le_finset_prod
import Theorems.hex_79.hex_04.Thm_Formalism_MainNotions_BridgeLemma_loss_abs_product_bound
import Theorems.hex_11.hex_1f.Thm_Formalism_MainNotions_BridgeLemma_log_scale_nonneg
import Theorems.hex_46.hex_02.Thm_Formalism_MainNotions_BridgeLemma_scale_base_rpow_eq_exp
import Theorems.hex_2c.hex_6e.Thm_Formalism_MainNotions_BridgeLemma_block_ends_length_le
import Theorems.hex_7a.hex_a3.Thm_Formalism_MainNotions_BridgeLemma_rank_parameters_le
import Theorems.hex_10.hex_91.Thm_Formalism_MainNotions_BridgeLemma_one_le_size_volume
import Theorems.hex_d5.hex_fe.Thm_Formalism_MainNotions_BridgeLemma_prod_minor_max_le_height_size
import Theorems.hex_cf.hex_1f.Thm_Formalism_MainNotions_BridgeLemma_term_points_setup
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Finset
variable (D : D7) (large₂ : SizeData₂ D)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (C' Cl Cg cb Cu cT CT C0 A C C2 Ch : ℝ) (hC : 0 ≤ C) (hCh : 0 ≤ Ch) (h62 : 6 * C ≤ C2)
    (hm : C + 6 * C * Ch ≤ large₂.CGam * D.R.m) : VanishingOnXAndXPlusBranching.TowerRallisLemma D large₂ C' Cl Cg cb Cu cT CT C0 A C C2 Ch := by
  intro w w' zs zs' γs ps hT _ P
  have hL := log_scale_nonneg D large₂
  obtain ⟨hr1, hr2, hm1⟩ := rank_parameters_le D
  have hm0 : (0 : ℝ) ≤ D.R.m := le_trans zero_le_one hm1
  have hf0 : (0 : ℝ) ≤ D.R.f := Nat.cast_nonneg _
  have hH : 1 ≤ scalePowQuadraticExponent D large₂ Ch := by
    unfold scalePowQuadraticExponent
    rw [scale_base_rpow_eq_exp]
    exact Real.one_le_exp (by positivity)
  set S : ℝ := ∏ τ, sizeV (scalePowQuadraticExponent D large₂ Ch) (zs τ) (zs' τ) (γs τ) with hS
  have hS1 : 1 ≤ S := one_le_finset_prod _ _ (fun τ _ => one_le_size_volume _ _ _ _)
  have hS0 : 0 < S := lt_of_lt_of_le one_pos hS1
  have hs0 : 0 ≤ Real.log S := Real.log_nonneg hS1
  have hSe : S = Real.exp (Real.log S) := (Real.exp_log hS0).symm
  have hR1 : 1 ≤ GamS D large₂ * S ^ (C2 * (D.R.m : ℝ) ^ 2) := by
    have g1 : 1 ≤ GamS D large₂ := by
      unfold GamS
      exact Real.one_le_exp (by have := large₂.CGam_pos.le; positivity)
    have g2 : 1 ≤ S ^ (C2 * (D.R.m : ℝ) ^ 2) :=
      Real.one_le_rpow hS1 (mul_nonneg (by linarith) (by positivity))
    exact one_le_mul_of_one_le_of_one_le g1 g2
  rcases P.eq_empty_or_nonempty with rfl | ⟨τ₀, _⟩
  · simpa using hR1
  obtain ⟨s1, s2, s3, s4⟩ := term_points_setup (scalePowQuadraticExponent D large₂ Ch) hH hT τ₀
  have hX1 : 1 ≤ scalePowQuadraticExponent D large₂ Ch ^ D.R.f * S := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hH) hS1
  have hB : 1 ≤ large₂.sc.b ^ (C * (D.R.m : ℝ) ^ 4) := by
    rw [scale_base_rpow_eq_exp]
    exact Real.one_le_exp (by positivity)
  have key := loss_abs_product_bound P (ptBlockEnds (ps τ₀)) (fun τ => Gf D.R.k D.R.rS (zs τ) (zs' τ) (γs τ))
    (fun τ l => ‖DminN (zs τ) (zs' τ) (γs τ) l‖) (scalePowQuadraticExponent D large₂ Ch ^ D.R.f * S) (large₂.sc.b ^ (C * (D.R.m : ℝ) ^ 4))
    (C * (D.R.m : ℝ) ^ 2) (C * (D.R.m : ℝ)) hB hX1 (by positivity) (by positivity) s1 hT.2.2.1 s2 s3 s4
    (fun l _ => prod_minor_max_le_height_size _ hH zs zs' γs l)
  have e0 : ∏ τ ∈ P, lossV large₂.sc.b C D.R.m (zs τ) (zs' τ) (γs τ) (ps τ) =
      ∏ τ ∈ P, (large₂.sc.b ^ (C * (D.R.m : ℝ) ^ 4) *
        (max (Gf D.R.k D.R.rS (zs τ) (zs' τ) (γs τ)) (Gf D.R.k D.R.rS (zs τ) (zs' τ) (γs τ))⁻¹) ^
          (C * (D.R.m : ℝ) ^ 2) *
        ((ptBlockEnds (ps τ₀)).map (fun l => (max ‖DminN (zs τ) (zs' τ) (γs τ) l‖
          ‖DminN (zs τ) (zs' τ) (γs τ) l‖⁻¹) ^ (C * (D.R.m : ℝ)))).prod) := by
    refine Finset.prod_congr rfl (fun τ _ => ?_)
    unfold lossV
    rw [hT.2.1 τ τ₀]
  rw [e0]
  refine le_trans key ?_
  rw [D.what₂.card_Tau]
  set len : ℕ := (ptBlockEnds (ps τ₀)).length with hlen
  have hlen' : (len : ℝ) ≤ D.R.m := le_trans (by exact_mod_cast block_ends_length_le (ps τ₀)) hr2
  set ξ : ℝ := (D.R.f : ℝ) * (large₂.sc.L * (Ch * (D.R.m : ℝ) ^ 2)) + Real.log S with hξ
  have hξ0 : 0 ≤ ξ := by positivity
  have hXe : scalePowQuadraticExponent D large₂ Ch ^ D.R.f * S = Real.exp ξ := by
    unfold scalePowQuadraticExponent
    rw [scale_base_rpow_eq_exp, ← Real.exp_nat_mul, hξ, Real.exp_add, ← hSe]
  rw [hXe, scale_base_rpow_eq_exp, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_mul, ← Real.exp_mul,
    ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  unfold GamS
  conv_rhs => rw [hSe, ← Real.exp_mul, ← Real.exp_add]
  apply Real.exp_le_exp.2
  push_cast
  have a1 : (len : ℝ) * (2 * ξ * (C * (D.R.m : ℝ))) ≤ (D.R.m : ℝ) * (2 * ξ * (C * (D.R.m : ℝ))) :=
    mul_le_mul_of_nonneg_right hlen' (by positivity)
  have a2 : (D.R.m : ℝ) ^ 4 * D.R.f * large₂.sc.L * (C + 6 * C * Ch) ≤
      (D.R.m : ℝ) ^ 4 * D.R.f * large₂.sc.L * (large₂.CGam * D.R.m) := mul_le_mul_of_nonneg_left hm (by positivity)
  have a3 : (D.R.m : ℝ) ^ 2 * Real.log S * (6 * C) ≤ (D.R.m : ℝ) ^ 2 * Real.log S * C2 :=
    mul_le_mul_of_nonneg_left h62 (by positivity)
  have a4 : (D.R.f : ℝ) * (large₂.sc.L * (C * (D.R.m : ℝ) ^ 4)) + 4 * ξ * (C * (D.R.m : ℝ) ^ 2) +
      (D.R.m : ℝ) * (2 * ξ * (C * (D.R.m : ℝ))) =
      (D.R.m : ℝ) ^ 4 * D.R.f * large₂.sc.L * (C + 6 * C * Ch) + (D.R.m : ℝ) ^ 2 * Real.log S * (6 * C) := by
    rw [hξ]; ring
  have a5 : large₂.CGam * (D.R.m : ℝ) ^ 5 * D.R.f * large₂.sc.L + Real.log S * (C2 * (D.R.m : ℝ) ^ 2) =
      (D.R.m : ℝ) ^ 4 * D.R.f * large₂.sc.L * (large₂.CGam * D.R.m) + (D.R.m : ℝ) ^ 2 * Real.log S * C2 := by ring
  linarith
end Formalism.MainNotions.BridgeLemma
