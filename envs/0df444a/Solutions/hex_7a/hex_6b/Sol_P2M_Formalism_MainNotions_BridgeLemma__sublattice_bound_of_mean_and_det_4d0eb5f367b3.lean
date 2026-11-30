-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__sublattice_bound_of_mean_and_det_4d0eb5f367b3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:37:31.362135+00:00
-- url     : https://prove2.me/submissions/be818068-9489-4ee9-af05-9840f9ce1eec

import Definitions.hex_ef.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PrimitiveMeanOverWords
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_3c.hex_e5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_IdxRules
import Definitions.hex_3a.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenusMassPosOfMassLowerBound
import Theorems.hex_68.hex_46.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3sub_encard_cover_ca715a538c91
import Theorems.hex_2e.hex_06.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3sub_Qn_le_e95da167a4c1
import Theorems.hex_ce.hex_8d.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3sub_cover_32f88253ec3d
import Theorems.hex_ef.hex_21.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3sub_num_0e6da849029f
import Theorems.hex_96.hex_f1.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3sub_f_pos_2bac3eb18589
import Theorems.hex_76.hex_d4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3sub_NT_ge_677c515f0def
import Theorems.hex_3e.hex_2e.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3sub_Xi_nonneg_03085a68ec0d
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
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
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {C' Cl Cg cb Cu cT CT C0 A A1 : ℝ} (hA : 0 ≤ A1)
    (h1 : PrimitiveMeanOverWords D large₂ u u' C' Cl Cg cb Cu cT CT C0 A A1) (hdet : GramDeterminantIsNatural D u) (hproj : SublatticeFGProjectiveRankLe D u) :
    QuadrupleMeanBound D large₂ u u' C' Cl Cg cb Cu cT CT C0 A A1 := by
  classical
  unfold QuadrupleMeanBound
  intro hH F0 hF0e hF0z what₂ hrows s hs hsk De hDe HH hHH
  have hC := h1
  unfold PrimitiveMeanOverWords at hC
  have hC' := hC hH F0 hF0e hF0z what₂ hrows s hs hsk
  unfold MeanLe at hC' ⊢
  have hf := c3sub_f_pos D
  have hNT := c3sub_NT_ge D u
  have hDe0 : 0 ≤ De := by linarith
  have hb0 : 0 ≤ large₂.sc.b := by
    unfold Scale.b
    first
      | positivity
      | exact le_of_lt (lt_trans zero_lt_one large₂.sc.one_lt_alt)
      | exact Real.rpow_nonneg (le_of_lt (lt_trans zero_lt_one large₂.sc.one_lt_alt)) _
  have hHH0 : 0 ≤ HH := le_trans (by unfold Hb; exact Real.rpow_nonneg hb0 _) hHH
  have hXi : 0 ≤ XiS D u HH A1 s := c3sub_Xi_nonneg D u HH A1 hA hHH0 s
  have hIS : ∀ n ∈ indexBox De, n ∈ Fintype.piFinset (fun _ : Fin 4 => Finset.Icc 1 ⌊De⌋₊) := by
    intro n hn
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    refine ⟨hn.1 i, ?_⟩
    apply Nat.le_floor
    have hle : n i ≤ ∏ j, n j := Finset.single_le_prod' (fun j _ => hn.1 j) (Finset.mem_univ i)
    have hle' : ((n i : ℕ) : ℝ) ≤ ((∏ j, n j : ℕ) : ℝ) := by exact_mod_cast hle
    linarith [hn.2]
  have hfin : (indexBox De).Finite :=
    (Fintype.piFinset (fun _ : Fin 4 => Finset.Icc 1 ⌊De⌋₊)).finite_toSet.subset (fun n hn => hIS n hn)
  have hcard : (hfin.toFinset.card : ℝ) ≤ De ^ 4 := by
    have h1' : hfin.toFinset.card ≤ ⌊De⌋₊ ^ 4 := by
      calc hfin.toFinset.card ≤ (Fintype.piFinset (fun _ : Fin 4 => Finset.Icc 1 ⌊De⌋₊)).card := by
            apply Finset.card_le_card
            intro n hn
            exact hIS n (hfin.mem_toFinset.mp hn)
        _ = ⌊De⌋₊ ^ 4 := by simp [Fintype.card_piFinset]
    have h2' : (⌊De⌋₊ : ℝ) ≤ De := Nat.floor_le hDe0
    calc (hfin.toFinset.card : ℝ) ≤ ((⌊De⌋₊ ^ 4 : ℕ) : ℝ) := by exact_mod_cast h1'
      _ = (⌊De⌋₊ : ℝ) ^ 4 := by push_cast; ring
      _ ≤ De ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2' 4
  have hΛ : ∀ Λ ∈ what₂, (((sublatticeQuadruples D (L0X D Λ (lf D F0)) s De).encard : ℕ∞) : ℝ≥0∞) ≤
      ∑ n ∈ hfin.toFinset, ((cntPrim (D.sp.X 0).hT (L0X D Λ (lf D F0)) (D.R.k - s) (n 0) : ℕ∞) : ℝ≥0∞) *
        (levelWeight D (n 1) * (levelWeight D (n 2) * levelWeight D (n 3))) := by
    intro Λ hΛr
    have hrl : IsRowLat D F0 Λ := hrows.1 Λ hΛr
    have hP := hproj F0 hF0e hF0z Λ hrl
    have hd := hdet F0 hF0e hF0z Λ hrl
    calc (((sublatticeQuadruples D (L0X D Λ (lf D F0)) s De).encard : ℕ∞) : ℝ≥0∞)
        ≤ ∑ n ∈ hfin.toFinset, (((latticeQuadruples D (L0X D Λ (lf D F0)) s n).encard : ℕ∞) : ℝ≥0∞) :=
          c3sub_encard_cover hfin.toFinset _ _ (c3sub_cover D _ hd s De hfin)
      _ ≤ ∑ n ∈ hfin.toFinset, ((cntPrim (D.sp.X 0).hT (L0X D Λ (lf D F0)) (D.R.k - s) (n 0) : ℕ∞) : ℝ≥0∞) *
            (levelWeight D (n 1) * (levelWeight D (n 2) * levelWeight D (n 3))) := by
          apply Finset.sum_le_sum
          intro n hn
          exact c3sub_Qn_le D _ hP s n (hfin.mem_toFinset.mp hn).1
  have hmain : ∑ Λ ∈ what₂, ENNReal.ofReal (wRow D F0 Λ) *
        (((sublatticeQuadruples D (L0X D Λ (lf D F0)) s De).encard : ℕ∞) : ℝ≥0∞)
      ≤ ∑ n ∈ hfin.toFinset, (levelWeight D (n 1) * (levelWeight D (n 2) * levelWeight D (n 3))) *
          ∑ Λ ∈ what₂, ENNReal.ofReal (wRow D F0 Λ) *
            ((cntPrim (D.sp.X 0).hT (L0X D Λ (lf D F0)) (D.R.k - s) (n 0) : ℕ∞) : ℝ≥0∞) := by
    calc ∑ Λ ∈ what₂, ENNReal.ofReal (wRow D F0 Λ) *
          (((sublatticeQuadruples D (L0X D Λ (lf D F0)) s De).encard : ℕ∞) : ℝ≥0∞)
        ≤ ∑ Λ ∈ what₂, ENNReal.ofReal (wRow D F0 Λ) *
            ∑ n ∈ hfin.toFinset, ((cntPrim (D.sp.X 0).hT (L0X D Λ (lf D F0)) (D.R.k - s) (n 0) : ℕ∞) : ℝ≥0∞) *
              (levelWeight D (n 1) * (levelWeight D (n 2) * levelWeight D (n 3))) := by
          apply Finset.sum_le_sum
          intro Λ hΛr
          exact mul_le_mul_of_nonneg_left (hΛ Λ hΛr) zero_le
      _ = ∑ n ∈ hfin.toFinset, (levelWeight D (n 1) * (levelWeight D (n 2) * levelWeight D (n 3))) *
            ∑ Λ ∈ what₂, ENNReal.ofReal (wRow D F0 Λ) *
              ((cntPrim (D.sp.X 0).hT (L0X D Λ (lf D F0)) (D.R.k - s) (n 0) : ℕ∞) : ℝ≥0∞) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro n _
          apply Finset.sum_congr rfl
          intro Λ _
          ring
  have hR0 : 0 ≤ (De / NT D u) ^ D.R.k * (De * NT D u) ^ (A1 * ((s : ℝ) + cF D.R.f)) * De ^ (cF D.R.f) *
      XiS D u HH A1 s :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg hDe0 (by linarith)) _)
      (Real.rpow_nonneg (mul_nonneg hDe0 (by linarith)) _)) (Real.rpow_nonneg hDe0 _)) hXi
  have hstep : ∀ n ∈ hfin.toFinset, (levelWeight D (n 1) * (levelWeight D (n 2) * levelWeight D (n 3))) *
        ∑ Λ ∈ what₂, ENNReal.ofReal (wRow D F0 Λ) *
          ((cntPrim (D.sp.X 0).hT (L0X D Λ (lf D F0)) (D.R.k - s) (n 0) : ℕ∞) : ℝ≥0∞)
      ≤ (∑ Λ ∈ what₂, ENNReal.ofReal (wRow D F0 Λ)) * ENNReal.ofReal
          ((De / NT D u) ^ D.R.k * (De * NT D u) ^ (A1 * ((s : ℝ) + cF D.R.f)) * De ^ (cF D.R.f) *
            XiS D u HH A1 s) := by
    intro n hn
    have hnI := hfin.mem_toFinset.mp hn
    have hc := hC' (n 0) (hnI.1 0) HH hHH
    have hP0 : (0:ℝ) ≤ (n 1 : ℝ) ^ ((D.R.k : ℝ) + lg2f D.R.f) *
        ((n 2 : ℝ) ^ ((D.R.k : ℝ) + lg2f D.R.f) * (n 3 : ℝ) ^ ((D.R.k : ℝ) + lg2f D.R.f)) :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have hB : levelWeight D (n 1) * (levelWeight D (n 2) * levelWeight D (n 3)) =
        ENNReal.ofReal ((n 1 : ℝ) ^ ((D.R.k : ℝ) + lg2f D.R.f) *
          ((n 2 : ℝ) ^ ((D.R.k : ℝ) + lg2f D.R.f) * (n 3 : ℝ) ^ ((D.R.k : ℝ) + lg2f D.R.f))) := by
      unfold levelWeight
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _),
        ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    calc (levelWeight D (n 1) * (levelWeight D (n 2) * levelWeight D (n 3))) *
          ∑ Λ ∈ what₂, ENNReal.ofReal (wRow D F0 Λ) *
            ((cntPrim (D.sp.X 0).hT (L0X D Λ (lf D F0)) (D.R.k - s) (n 0) : ℕ∞) : ℝ≥0∞)
        ≤ (levelWeight D (n 1) * (levelWeight D (n 2) * levelWeight D (n 3))) *
            ((∑ Λ ∈ what₂, ENNReal.ofReal (wRow D F0 Λ)) * ENNReal.ofReal
              (((n 0 : ℝ) / NT D u) ^ D.R.k * ((n 0 : ℝ) * NT D u) ^ (A1 * ↑s + A1 * Real.log ↑D.R.f) *
                XiS D u HH A1 s)) :=
          mul_le_mul_of_nonneg_left hc zero_le
      _ = (∑ Λ ∈ what₂, ENNReal.ofReal (wRow D F0 Λ)) *
            (ENNReal.ofReal ((n 1 : ℝ) ^ ((D.R.k : ℝ) + lg2f D.R.f) *
              ((n 2 : ℝ) ^ ((D.R.k : ℝ) + lg2f D.R.f) * (n 3 : ℝ) ^ ((D.R.k : ℝ) + lg2f D.R.f))) *
            ENNReal.ofReal
              (((n 0 : ℝ) / NT D u) ^ D.R.k * ((n 0 : ℝ) * NT D u) ^ (A1 * ↑s + A1 * Real.log ↑D.R.f) *
                XiS D u HH A1 s)) := by
          rw [hB]
          ring
      _ ≤ (∑ Λ ∈ what₂, ENNReal.ofReal (wRow D F0 Λ)) * ENNReal.ofReal
            ((De / NT D u) ^ D.R.k * (De * NT D u) ^ (A1 * ((s : ℝ) + cF D.R.f)) * De ^ (cF D.R.f) *
              XiS D u HH A1 s) := by
          apply mul_le_mul_of_nonneg_left _ zero_le
          rw [← ENNReal.ofReal_mul hP0]
          exact ENNReal.ofReal_le_ofReal
            (c3sub_num D.R.k D.R.f s A1 De (NT D u) (XiS D u HH A1 s) n hnI.1 hnI.2 hf hA hNT hXi)
  have hDe4 : De ^ (cF D.R.f + 4) = De ^ (cF D.R.f) * De ^ 4 := by
    rw [Real.rpow_add (by linarith : (0:ℝ) < De)]
    congr 1
    exact_mod_cast Real.rpow_natCast De 4
  have hcardE : (hfin.toFinset.card : ℝ≥0∞) ≤ ENNReal.ofReal (De ^ 4) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hcard
  refine le_trans hmain (le_trans (Finset.sum_le_sum hstep) ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  calc (hfin.toFinset.card : ℝ≥0∞) * ((∑ Λ ∈ what₂, ENNReal.ofReal (wRow D F0 Λ)) * ENNReal.ofReal
          ((De / NT D u) ^ D.R.k * (De * NT D u) ^ (A1 * ((s : ℝ) + cF D.R.f)) * De ^ (cF D.R.f) *
            XiS D u HH A1 s))
      ≤ ENNReal.ofReal (De ^ 4) * ((∑ Λ ∈ what₂, ENNReal.ofReal (wRow D F0 Λ)) * ENNReal.ofReal
          ((De / NT D u) ^ D.R.k * (De * NT D u) ^ (A1 * ((s : ℝ) + cF D.R.f)) * De ^ (cF D.R.f) *
            XiS D u HH A1 s)) := mul_le_mul_of_nonneg_right hcardE zero_le
    _ = (∑ Λ ∈ what₂, ENNReal.ofReal (wRow D F0 Λ)) * ENNReal.ofReal
          ((De / NT D u) ^ D.R.k * (De * NT D u) ^ (A1 * ((s : ℝ) + cF D.R.f)) * De ^ (cF D.R.f + 4) *
            XiS D u HH A1 s) := by
        rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ De ^ 4), hDe4]
        congr 2
        ring
end Formalism.MainNotions.BridgeLemma₂
