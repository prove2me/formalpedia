-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.DivPassage2.transfer_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:49:43.200598+00:00
-- url     : https://prove2.me/submissions/44047394-7606-4530-82b0-d45873aa9566

import Definitions.hex_57.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_PassageAtBaseSymmetricLevels
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels
import Theorems.hex_7a.hex_06.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_opNormAt_eq
import Theorems.hex_26.hex_60.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_tmat_mul
import Theorems.hex_a2.hex_6f.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_tmat_adj
import Theorems.hex_b5.hex_07.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_contr_mul
import Theorems.hex_bf.hex_53.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_contr_proj
import Theorems.hex_5b.hex_03.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_opN_le_one
import Theorems.hex_11.hex_42.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_mem_range_idem
import Theorems.hex_6c.hex_98.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_mem_range_mul
import Theorems.hex_06.hex_1b.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_range_mul_le
import Theorems.hex_5d.hex_49.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_parts_orth
import Theorems.hex_4d.hex_c8.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_parts_sand
import Theorems.hex_fc.hex_29.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_rk_partLat
import Theorems.hex_68.hex_35.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_rkK_bot
import Theorems.hex_a2.hex_fe.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_degD_rk_zero
import Theorems.hex_84.hex_79.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_xs_inj_gen
import Theorems.hex_d5.hex_d0.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_rkK_bot
import Theorems.hex_ec.hex_ee.Thm_Formalism_BranchingDeterminantCap_orthSandwich
import Theorems.hex_45.hex_74.Thm_Formalism_BranchingDeterminantCap_transferMuMax
import Theorems.hex_b7.hex_00.Thm_Formalism_BranchingDeterminantCap_transferPart
import Theorems.hex_c3.hex_bf.Thm_Formalism_ExtensionFiltration_HermitianIdempotentFrameLemmas_rkK_bot
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_fc.hex_8c.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage_LevelAmb_partLat_fg
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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
set_option linter.style.haveILetI false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.DivPassage2
open Formalism.L2.Indef Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K] {D0 D1 : ℕ} (A : LevelAmb K D0 D1)
namespace Formalism.L2.GlobalTheoryTheory.DivPassage2
theorem _root_.solution [IsTotallyComplex K] (u u' : ∀ s : A.S, Fin (A.nS s) → Matrix (Fin A.Dg) (Fin A.Dg) K)
    (hF : A.FramesG) (hL : A.LatG) (hRows : A.RowsG) (hGp : 0 < A.G)
    (i0 : A.ep0 * A.ep0 = A.ep0) (i1 : A.ep1 * A.ep1 = A.ep1)
    (c0 : ∀ s, A.es s * A.ep0 = A.ep0 * A.es s) (c1 : ∀ s, A.es s * A.ep1 = A.ep1 * A.es s)
    (n0 : ∀ x ∈ A.Rg, ((A.G : ℕ) : 𝓞 K) • (A.ep0 *ᵥ x) ∈ A.Rg)
    (n1 : ∀ x ∈ A.Rg, ((A.G : ℕ) : 𝓞 K) • (A.ep1 *ᵥ x) ∈ A.Rg)
    (a0 : ∀ v (x y : Fin A.Dg → K), majAt (Pi.basisFun K (Fin A.Dg)) A.Xg v (A.ep0 *ᵥ x) y =
      majAt (Pi.basisFun K (Fin A.Dg)) A.Xg v x (A.ep0 *ᵥ y))
    (a1 : ∀ v (x y : Fin A.Dg → K), majAt (Pi.basisFun K (Fin A.Dg)) A.Xg v (A.ep1 *ᵥ x) y =
      majAt (Pi.basisFun K (Fin A.Dg)) A.Xg v x (A.ep1 *ᵥ y))
    (hO1 : ∀ s, A.es s * A.es s = A.es s) (hO2 : ∀ s t, s ≠ t → A.es s * A.es t = 0)
    (hE : ∑ s, A.es s = 1) (hI : ∀ s, ∀ x ∈ A.Rg, ((A.G : ℕ) : 𝓞 K) • (A.es s *ᵥ x) ∈ A.Rg)
    (hA : ∀ s v (x y : Fin A.Dg → K), majAt (Pi.basisFun K (Fin A.Dg)) A.Xg v (A.es s *ᵥ x) y =
      majAt (Pi.basisFun K (Fin A.Dg)) A.Xg v x (A.es s *ᵥ y))
    (hu : ∀ s i, ∀ x ∈ A.Rg, u s i *ᵥ x ∈ A.Rg) (hu' : ∀ s i, ∀ x ∈ A.Rg, u' s i *ᵥ x ∈ A.Rg)
    (huc : ∀ s i v, Contr (tmat A.Xg v (u s i))) (hu'c : ∀ s i v, Contr (tmat A.Xg v (u' s i)))
    (hadj : ∀ s i v (x y : Fin A.Dg → K), majAt (Pi.basisFun K (Fin A.Dg)) A.Xg v (u s i *ᵥ x) y =
      majAt (Pi.basisFun K (Fin A.Dg)) A.Xg v x (u' s i *ᵥ y))
    (hcu' : ∀ s i, A.es s * u' s i = u' s i * A.es s)
    (hDM : ∀ s, finrank K (LinearMap.range (A.ep1 * A.es s).mulVecLin) =
      A.nS s * finrank K (LinearMap.range (A.ep0 * A.es s).mulVecLin))
    (hXI : ∀ s (a : Fin (A.nS s) → Fin A.Dg → K), (∀ i, a i ∈ LinearMap.range (A.ep0 * A.es s).mulVecLin) →
      ∑ i, (A.ep1 * A.es s * u s i * A.ep0) *ᵥ a i = 0 → a = 0)
    (hNS : ∀ s, A.nS s ^ 2 ≤ A.G) :
    A.Ranks ∧ A.Deg0 ∧ A.Deg1 ∧ A.MaxT := by
  have hGr : (1 : ℝ) ≤ (A.G : ℝ) := by exact_mod_cast hGp
  have hlogG : 0 ≤ Real.log (A.G : ℝ) := Real.log_nonneg hGr
  have le0 : ∀ s, A.partLat (A.ep0 * A.es s) ≤ A.partLat A.ep0 := fun s y hy => ⟨hy.1, range_mul_le _ _ hy.2⟩
  have le1 : ∀ s, A.partLat (A.ep1 * A.es s) ≤ A.partLat A.ep1 := fun s y hy => ⟨hy.1, range_mul_le _ _ hy.2⟩
  have OS0 := Formalism.BranchingDeterminantCap.orthSandwich K (Fin A.Dg → K) (Fin A.Dg) (Pi.basisFun K (Fin A.Dg)) A.Xg hF A.S
    (fun s => A.partLat (A.ep0 * A.es s)) (A.partLat A.ep0) A.G (A.partLat_fg hL _) hGp
    (parts_orth A hA hO1 hO2 _ c0) le0 (parts_sand A hE hI hO1 _ i0 c0)
  have OS1 := Formalism.BranchingDeterminantCap.orthSandwich K (Fin A.Dg → K) (Fin A.Dg) (Pi.basisFun K (Fin A.Dg)) A.Xg hF A.S
    (fun s => A.partLat (A.ep1 * A.es s)) (A.partLat A.ep1) A.G (A.partLat_fg hL _) hGp
    (parts_orth A hA hO1 hO2 _ c1) le1 (parts_sand A hE hI hO1 _ i1 c1)
  have hrkB : ∀ s, Formalism.HN.rkK (A.partLat (A.ep1 * A.es s)) = A.nS s * Formalism.HN.rkK (A.partLat (A.ep0 * A.es s)) := by
    intro s
    rw [rk_partLat A hL, rk_partLat A hL]
    exact hDM s

  have hcP : ∀ P : Matrix (Fin A.Dg) (Fin A.Dg) K, P * P = P →
      (∀ v (x y : Fin A.Dg → K), majAt (Pi.basisFun K (Fin A.Dg)) A.Xg v (P *ᵥ x) y =
        majAt (Pi.basisFun K (Fin A.Dg)) A.Xg v x (P *ᵥ y)) → ∀ v, Contr (tmat A.Xg v P) := by
    intro P hPP hPa v
    apply contr_proj
    · exact tmat_adj A.Xg hF v P P (hPa v)
    · rw [← tmat_mul A.Xg hF, hPP]
  have hnx : ∀ s i v, Formalism.HN.opNormAt (Pi.basisFun K (Fin A.Dg)) A.Xg (Pi.basisFun K (Fin A.Dg)) A.Xg v
      (A.ep1 * A.es s * u s i * A.ep0).mulVecLin ≤ 1 := by
    intro s i v
    rw [opNormAt_eq]
    apply opN_le_one
    rw [tmat_mul A.Xg hF, tmat_mul A.Xg hF, tmat_mul A.Xg hF]
    exact contr_mul (contr_mul (contr_mul (hcP _ i1 a1 v) (hcP _ (hO1 s) (hA s) v)) (huc s i v)) (hcP _ i0 a0 v)
  have hnxs : ∀ s i v, Formalism.HN.opNormAt (Pi.basisFun K (Fin A.Dg)) A.Xg (Pi.basisFun K (Fin A.Dg)) A.Xg v
      (A.ep0 * u' s i * A.es s * A.ep1).mulVecLin ≤ 1 := by
    intro s i v
    rw [opNormAt_eq]
    apply opN_le_one
    rw [tmat_mul A.Xg hF, tmat_mul A.Xg hF, tmat_mul A.Xg hF]
    exact contr_mul (contr_mul (contr_mul (hcP _ i0 a0 v) (hu'c s i v)) (hcP _ (hO1 s) (hA s) v)) (hcP _ i1 a1 v)

  have hx3 : ∀ s i, ∀ a ∈ A.partLat (A.ep0 * A.es s),
      ((A.G : 𝓞 K) ^ 3) • (A.ep1 * A.es s * u s i * A.ep0).mulVecLin a ∈ A.partLat (A.ep1 * A.es s) := by
    intro s i a ha
    have ha0 : A.ep0 *ᵥ a = a := (mem_range_idem i0).1 (range_mul_le _ _ ha.2)
    have hxa : (A.ep1 * A.es s * u s i * A.ep0).mulVecLin a = A.ep1 *ᵥ (A.es s *ᵥ (u s i *ᵥ a)) := by
      rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, ha0, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    refine ⟨?_, ?_⟩
    · rw [hxa]
      have h3 := n1 _ (hI s _ (hu s i a ha.1))
      have e : ((A.G : 𝓞 K) ^ 3) • (A.ep1 *ᵥ (A.es s *ᵥ (u s i *ᵥ a))) =
          (A.G : 𝓞 K) • ((A.G : 𝓞 K) • (A.ep1 *ᵥ ((A.G : 𝓞 K) • (A.es s *ᵥ (u s i *ᵥ a))))) := by
        rw [Matrix.mulVec_smul, smul_smul, smul_smul]
        congr 1
        ring
      rw [e]
      exact A.Rg.smul_mem _ h3
    · have hm : (A.ep1 * A.es s * u s i * A.ep0).mulVecLin a ∈ LinearMap.range (A.ep1 * A.es s).mulVecLin := by
        rw [Matrix.mulVecLin_apply, Matrix.mul_assoc]
        exact mem_range_mul _ _ _
      exact ((LinearMap.range (A.ep1 * A.es s).mulVecLin).restrictScalars (𝓞 K)).smul_mem _ hm
  have hxs3 : ∀ s i, ∀ c ∈ A.partLat (A.ep1 * A.es s),
      ((A.G : 𝓞 K) ^ 3) • (A.ep0 * u' s i * A.es s * A.ep1).mulVecLin c ∈ A.partLat (A.ep0 * A.es s) := by
    intro s i c hc
    have hc1 : A.ep1 *ᵥ c = c := (mem_range_idem i1).1 (range_mul_le _ _ hc.2)
    have hxc : (A.ep0 * u' s i * A.es s * A.ep1).mulVecLin c = A.ep0 *ᵥ (u' s i *ᵥ (A.es s *ᵥ c)) := by
      rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, hc1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    refine ⟨?_, ?_⟩
    · rw [hxc]
      have h4 := n0 _ (hu' s i _ (hI s c hc.1))
      have e : ((A.G : 𝓞 K) ^ 3) • (A.ep0 *ᵥ (u' s i *ᵥ (A.es s *ᵥ c))) =
          (A.G : 𝓞 K) • ((A.G : 𝓞 K) • (A.ep0 *ᵥ (u' s i *ᵥ ((A.G : 𝓞 K) • (A.es s *ᵥ c))))) := by
        rw [Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul, smul_smul]
        congr 1
        ring
      rw [e]
      exact A.Rg.smul_mem _ h4
    · have hmat : A.ep0 * u' s i * A.es s * A.ep1 = (A.ep0 * A.es s) * (u' s i * A.ep1) := by
        rw [Matrix.mul_assoc (A.ep0 * u' s i), Matrix.mul_assoc A.ep0, ← Matrix.mul_assoc (u' s i), ← hcu' s i,
          Matrix.mul_assoc (A.es s), ← Matrix.mul_assoc A.ep0]
      have hm : (A.ep0 * u' s i * A.es s * A.ep1).mulVecLin c ∈ LinearMap.range (A.ep0 * A.es s).mulVecLin := by
        rw [Matrix.mulVecLin_apply, hmat]
        exact mem_range_mul _ _ _
      exact ((LinearMap.range (A.ep0 * A.es s).mulVecLin).restrictScalars (𝓞 K)).smul_mem _ hm
  have hxsinj : ∀ s, ∀ c ∈ A.partLat (A.ep1 * A.es s),
      (∀ i, (A.ep0 * u' s i * A.es s * A.ep1).mulVecLin c = 0) → c = 0 :=
    fun s c hc h => xs_inj_gen A u u' hF a0 a1 hA hadj hDM hXI s c hc.2 h

  have hdeg : ∀ s, (A.nS s : ℝ) * Formalism.BranchingDeterminantCap.degD (Pi.basisFun K (Fin A.Dg)) A.Xg (A.partLat (A.ep0 * A.es s)) -
      13 / 2 * Real.log A.G * ((A.nS s : ℝ) * Formalism.HN.rkK (A.partLat (A.ep0 * A.es s))) ≤
      Formalism.BranchingDeterminantCap.degD (Pi.basisFun K (Fin A.Dg)) A.Xg (A.partLat (A.ep1 * A.es s)) := by
    intro s
    by_cases hz : A.nS s = 0 ∨ A.partLat (A.ep0 * A.es s) = ⊥
    · have hr0 : (A.nS s : ℝ) * (Formalism.HN.rkK (A.partLat (A.ep0 * A.es s)) : ℝ) = 0 := by
        rcases hz with h | h
        · rw [h]; simp
        · rw [h, rkK_bot]; simp
      have hB0 : Formalism.HN.rkK (A.partLat (A.ep1 * A.es s)) = 0 := by
        rw [hrkB]
        rcases hz with h | h
        · rw [h, zero_mul]
        · rw [h, rkK_bot, mul_zero]
      have hA0 : (A.nS s : ℝ) * Formalism.BranchingDeterminantCap.degD (Pi.basisFun K (Fin A.Dg)) A.Xg (A.partLat (A.ep0 * A.es s)) = 0 := by
        rcases hz with h | h
        · rw [h]; simp
        · rw [degD_rk_zero _ _ (by rw [h]; exact rkK_bot), mul_zero]
      rw [degD_rk_zero _ _ hB0, hA0, hr0]
      simp
    · rw [not_or] at hz
      obtain ⟨hn, hne⟩ := hz
      have hnpos : 0 < A.nS s := Nat.pos_of_ne_zero hn
      have T := Formalism.BranchingDeterminantCap.transferPart K (Fin A.Dg → K) (Fin A.Dg) (Pi.basisFun K (Fin A.Dg)) A.Xg hF
        (A.partLat (A.ep0 * A.es s)) (A.partLat (A.ep1 * A.es s)) (A.nS s) A.G
        (fun i => (A.ep1 * A.es s * u s i * A.ep0).mulVecLin) (fun i => (A.ep0 * u' s i * A.es s * A.ep1).mulVecLin)
        (A.partLat_fg hL _) (A.partLat_fg hL _) hne hnpos hGp (hx3 s) (hxs3 s) (hnx s) (hnxs s)
        (fun a ha h => hXI s a (fun i => (ha i).2) h) (hxsinj s) (hrkB s)
      have hlogn : Real.log (A.nS s : ℝ) ≤ 1 / 2 * Real.log A.G := by
        have h1 : ((A.nS s : ℝ)) ^ 2 ≤ (A.G : ℝ) := by exact_mod_cast hNS s
        have hp : (0 : ℝ) < (A.nS s : ℝ) ^ 2 := by positivity
        have h2 : Real.log (((A.nS s : ℝ)) ^ 2) ≤ Real.log A.G := Real.log_le_log hp h1
        rw [Real.log_pow] at h2
        push_cast at h2
        linarith
      have hrk0 : (0 : ℝ) ≤ (A.nS s : ℝ) * (Formalism.HN.rkK (A.partLat (A.ep0 * A.es s)) : ℝ) := by positivity
      have t1 := (abs_le.mp T).1
      have t2 := mul_le_mul_of_nonneg_right hlogn hrk0
      nlinarith
  unfold LevelAmb.Ranks LevelAmb.Deg0 LevelAmb.Deg1 LevelAmb.MaxT LevelAmb.latticeAtBaseLevel LevelAmb.latticeAtSharpLevel LevelAmb.Rs
  refine ⟨⟨OS0.1, ?_⟩, OS0.2.2, ?_, ?_⟩
  · rw [OS1.1]
    exact Finset.sum_congr rfl fun s _ => hrkB s
  · have hs := Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) => hdeg s)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
    have hr : (Formalism.HN.rkK (A.partLat A.ep1) : ℝ) =
        ∑ s, (A.nS s : ℝ) * (Formalism.HN.rkK (A.partLat (A.ep0 * A.es s)) : ℝ) := by
      rw [OS1.1]
      push_cast
      exact Finset.sum_congr rfl fun s _ => by rw [hrkB s]; push_cast; ring
    have hpos : 0 ≤ Real.log (A.G : ℝ) * (Formalism.HN.rkK (A.partLat A.ep1) : ℝ) :=
      mul_nonneg hlogG (Nat.cast_nonneg _)
    have h3 := OS1.2.1
    rw [hr] at hpos ⊢
    nlinarith
  · exact Formalism.BranchingDeterminantCap.transferMuMax K (Fin A.Dg → K) (Fin A.Dg) (Pi.basisFun K (Fin A.Dg)) A.Xg hF A.S
      (fun s => A.partLat (A.ep0 * A.es s)) (fun s => A.partLat (A.ep1 * A.es s)) (A.partLat A.ep1)
      (A.partLat A.ep0) A.G A.nS (fun s i => (A.ep0 * u' s i * A.es s * A.ep1).mulVecLin)
      (A.partLat_fg hL _) (A.partLat_fg hL _) hRows.2 hGp hNS
      (parts_orth A hA hO1 hO2 _ c1) le1 (parts_sand A hE hI hO1 _ i1 c1) le0 (fun s i c hc => hxs3 s i c hc)
      hnxs hxsinj
end Formalism.L2.GlobalTheoryTheory.DivPassage2
