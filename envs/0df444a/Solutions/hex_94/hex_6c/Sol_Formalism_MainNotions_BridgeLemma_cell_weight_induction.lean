-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.cell_weight_induction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:12:19.570959+00:00
-- url     : https://prove2.me/submissions/f5c46446-f808-40f0-9254-cb6c07338288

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
import Theorems.hex_ad.hex_5c.Thm_Formalism_MainNotions_BridgeLemma_one_le_max_self_inv
import Theorems.hex_9a.hex_39.Thm_Formalism_MainNotions_BridgeLemma_one_le_pow_mul_max_inv_pow
import Theorems.hex_c3.hex_14.Thm_Formalism_MainNotions_BridgeLemma_power_change_of_scale_bound
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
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
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.Cnt MeasureTheory
open scoped ENNReal
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (k r : ℕ) (T T' : ℝ) (δ : ℕ → ℝ) (K : ℕ) (hk : 1 ≤ k) (hK : 2 * (r + 1) + 4 ≤ K)
    (hTT : 0 ≤ T * T') (G : ℝ) (hG : 0 < G) (hGd : G = δ (r + 1) ^ 2 - T * T' * δ r ^ 2) :
    ∀ (bs : List (ℂ × ℕ)) (a : ℕ), (∀ b ∈ bs, b.1 ≠ 0 ∧ 1 ≤ b.2) → a + (bs.map Prod.snd).sum = r + 1 →
      MinorModuliChain δ a bs → 0 < δ a →
      0 < ptWeightFrom k r T T' a bs ∧
      G ^ k ≤ ptWeightFrom k r T T' a bs * δ a ^ (2 * (2 * (r + 1 - a) + k)) * max G G⁻¹ *
        (max (δ a) (δ a)⁻¹) ^ K * ((blockEndsFrom a bs).map fun l => (max (δ l) (δ l)⁻¹) ^ (2 * K)).prod := by
  have hy : 1 ≤ max G G⁻¹ := one_le_max_self_inv hG
  intro bs
  induction bs with
  | nil =>
    intro a _ hsum _ hda
    have ha : a = r + 1 := by simpa using hsum
    subst ha
    refine ⟨by simp [ptWeightFrom], ?_⟩
    have h1 : G ≤ δ (r + 1) ^ 2 := by
      rw [hGd]; nlinarith [mul_nonneg hTT (sq_nonneg (δ r))]
    have h2 : G ^ k ≤ δ (r + 1) ^ (2 * k) := by
      rw [pow_mul]; exact pow_le_pow_left₀ hG.le h1 k
    have h3 : 1 ≤ (max (δ (r + 1)) (δ (r + 1))⁻¹) ^ K := one_le_pow₀ (one_le_max_self_inv hda)
    simp only [ptWeightFrom, blockEndsFrom, List.map_nil, List.prod_nil, Nat.sub_self, mul_zero, zero_add, one_mul, mul_one]
    have n0 : 0 ≤ δ (r + 1) ^ (2 * k) := by positivity
    calc G ^ k ≤ δ (r + 1) ^ (2 * k) := h2
      _ = δ (r + 1) ^ (2 * k) * 1 * 1 := by ring
      _ ≤ δ (r + 1) ^ (2 * k) * max G G⁻¹ * (max (δ (r + 1)) (δ (r + 1))⁻¹) ^ K := by gcongr
  | cons b bs ih =>
    intro a hb hsum hch hda
    obtain ⟨t, s⟩ := b
    have ht : t ≠ 0 := (hb (t, s) (List.mem_cons_self)).1
    have hs : 1 ≤ s := (hb (t, s) (List.mem_cons_self)).2
    have hb' : ∀ b ∈ bs, b.1 ≠ 0 ∧ 1 ≤ b.2 := fun b h => hb b (List.mem_cons_of_mem _ h)
    have hsum' : a + s + (bs.map Prod.snd).sum = r + 1 := by
      simp only [List.map_cons, List.sum_cons] at hsum; omega
    obtain ⟨hc1, hc2⟩ := hch
    have hτ : 0 < ‖t‖ ^ s := pow_pos (norm_pos_iff.2 ht) s
    have hd' : 0 < δ (a + s) := by rw [hc1]; positivity
    obtain ⟨ihp, ihl⟩ := ih (a + s) hb' hsum' hc2 hd'
    have hP0 : 0 ≤ ((blockEndsFrom (a + s) bs).map fun l => (max (δ l) (δ l)⁻¹) ^ (2 * K)).prod :=
      (list_map_prod_le _ _ (fun l => ⟨(even_two_mul K).pow_nonneg _, le_rfl⟩) _).1
    have hmu' := one_le_max_self_inv hd'
    have hmu := one_le_max_self_inv hda
    by_cases hsp : s = 1 ∧ a + 1 = r + 1
    · obtain ⟨hs1, ha⟩ := hsp
      have har : a = r := by omega
      subst hs1
      subst har
      have hnil : bs = [] := by
        cases bs with
        | nil => rfl
        | cons c bs' =>
          have := (hb' c (List.mem_cons_self)).2
          simp only [List.map_cons, List.sum_cons] at hsum'
          omega
      subst hnil
      have hQ : G = δ a ^ 2 * (Complex.normSq t - T * T') := by
        rw [hGd, hc1, Complex.normSq_eq_norm_sq]; ring
      have hd2 : 0 < δ a ^ 2 := by positivity
      have hQ0 : 0 < Complex.normSq t - T * T' := (mul_pos_iff_of_pos_left hd2).1 (hQ ▸ hG)
      have hw : ptWeightFrom k a T T' a [(t, 1)] = (Complex.normSq t - T * T') ^ (k - 1) := by
        simp [ptWeightFrom]
      rw [hw]
      refine ⟨pow_pos hQ0 _, ?_⟩
      have e : 2 * (2 * (a + 1 - a) + k) = 2 * (k - 1) + 6 := by omega
      have e3 : (Complex.normSq t - T * T') ^ (k - 1) * δ a ^ (2 * (k - 1)) = G ^ (k - 1) := by
        rw [hQ, mul_pow, ← pow_mul]; ring
      have e4 : G ^ k = G ^ (k - 1) * G := by
        rw [← pow_succ]; congr 1; omega
      have h6 : 1 ≤ δ a ^ 6 * (max (δ a) (δ a)⁻¹) ^ K := one_le_pow_mul_max_inv_pow hda (by omega)
      have h7 : 1 ≤ (max (δ (a + 1)) (δ (a + 1))⁻¹) ^ (2 * K) := one_le_pow₀ hmu'
      simp only [blockEndsFrom, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [e, pow_add, e4]
      have n1 : 0 ≤ G ^ (k - 1) := by positivity
      calc G ^ (k - 1) * G ≤ G ^ (k - 1) * max G G⁻¹ := by gcongr; exact le_max_left _ _
        _ = G ^ (k - 1) * max G G⁻¹ * 1 * 1 := by ring
        _ ≤ G ^ (k - 1) * max G G⁻¹ * (δ a ^ 6 * (max (δ a) (δ a)⁻¹) ^ K) *
            (max (δ (a + 1)) (δ (a + 1))⁻¹) ^ (2 * K) := by gcongr
        _ = _ := by rw [← e3]; ring
    · simp only [ptWeightFrom, if_neg hsp, blockEndsFrom, List.map_cons, List.prod_cons]
      have hpow : ‖t‖ ^ (2 * s * (Ml k r (a + s) + s - 3)) = (‖t‖ ^ s) ^ (2 * (Ml k r (a + s) + s - 3)) := by
        rw [← pow_mul]; congr 1; ring
      rw [hpow]
      refine ⟨mul_pos (pow_pos hτ _) ihp, ?_⟩
      have hstep := power_change_of_scale_bound (δ a) (δ (a + s)) (‖t‖ ^ s) (ptWeightFrom k r T T' (a + s) bs)
        (2 * (2 * (r + 1 - a) + k)) (2 * (2 * (r + 1 - (a + s)) + k)) (Ml k r (a + s) + s - 3) s K hda hτ hc1 ihp.le
        (by unfold Ml; omega) (by unfold Ml; omega) (by omega)
      have ny : 0 ≤ max G G⁻¹ := by linarith
      calc G ^ k ≤ ptWeightFrom k r T T' (a + s) bs * δ (a + s) ^ (2 * (2 * (r + 1 - (a + s)) + k)) * max G G⁻¹ *
            (max (δ (a + s)) (δ (a + s))⁻¹) ^ K *
            ((blockEndsFrom (a + s) bs).map fun l => (max (δ l) (δ l)⁻¹) ^ (2 * K)).prod := ihl
        _ ≤ ((‖t‖ ^ s) ^ (2 * (Ml k r (a + s) + s - 3)) * ptWeightFrom k r T T' (a + s) bs *
              δ a ^ (2 * (2 * (r + 1 - a) + k)) * (max (δ (a + s)) (δ (a + s))⁻¹) ^ K *
              (max (δ a) (δ a)⁻¹) ^ K) * max G G⁻¹ *
            (max (δ (a + s)) (δ (a + s))⁻¹) ^ K *
            ((blockEndsFrom (a + s) bs).map fun l => (max (δ l) (δ l)⁻¹) ^ (2 * K)).prod := by gcongr
        _ = _ := by rw [two_mul K, pow_add]; ring
end Formalism.MainNotions.BridgeLemma
