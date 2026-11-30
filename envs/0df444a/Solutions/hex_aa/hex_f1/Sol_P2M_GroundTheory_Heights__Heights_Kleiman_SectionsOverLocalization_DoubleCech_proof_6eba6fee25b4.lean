-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_proof_6eba6fee25b4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:19:08.485333+00:00
-- url     : https://prove2.me/submissions/95100c2f-4121-48a0-8382-b7f6046f6559

import Mathlib
import Definitions.hex_ae.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreMore
import Definitions.hex_fd.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KerAltSucc
import Definitions.hex_db.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisFurther
import Definitions.hex_5f.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCechDSq
import Definitions.hex_03.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_UpdateEraseSubset
import Theorems.hex_4a.hex_56.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_comm_e731d412f01c
import Theorems.hex_df.hex_de.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_aug_chain_a3a05143ca19
import Theorems.hex_53.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_col_chain_b184569646f5
import Theorems.hex_30.hex_22.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_aug_inj_a2d8c4be6f91
import Theorems.hex_e2.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_row_zero_b3f3c3cd0466
import Theorems.hex_f0.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_row_succ_d11e887ddc36
import Theorems.hex_35.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_col_inj_b6b95193b054
import Theorems.hex_80.hex_86.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_col_zero_a132c70a4a95
import Theorems.hex_1a.hex_34.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_col_succ_288bac8ef5e1
import Theorems.hex_c7.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_B_mono_e3dad82560ee
import Theorems.hex_36.hex_18.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_T_equiv_daffc15bf1ca
import Theorems.hex_0a.hex_68.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_B_equiv_ea4f0035aa44
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
noncomputable section
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace DoubleCech
theorem _root_.solution (hS : Staircase.Statement) (hSq : CellDSq.Statement) : DoubleCech.Statement := by
  intro F _ K _ _ ι _ _ Ω _ _ y N x T B M hy hx hB hM hMJ hMI hcol hrow n
  classical
  obtain ⟨j, hj⟩ := hx
  let J₀ : Kleiman.Cech.Idx (Kleiman.support x) 0 :=
    ⟨⟨{j}, Finset.singleton_nonempty j, Finset.singleton_subset_iff.2 ((Kleiman.mem_support x).2 hj)⟩,
      Finset.card_singleton j⟩
  choose i hi using hy
  let c₀ : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.Cell K ι 0 := ⟨fun k => {i k}, fun k => Finset.singleton_nonempty _, by simp⟩
  have hc₀ : CellMeets y c₀.1 := fun k i' hi' => by
    rw [Finset.mem_singleton.1 hi']
    exact hi k
  have hcol0 : ∀ I : ∀ k, Finset (ι k), (∀ k, (I k).Nonempty) → CellMeets y I → ∀ J, B I ≤ M J I :=
    fun I hI hm => (hcol I hI hm).1
  have hBm := DoubleCech.B_mono hMI hcol J₀
  obtain ⟨e⟩ := hS F (fun p q => ↥(DoubleCech.dsub M q p)) (fun p q => DoubleCech.vD M hMJ q p)
    (fun p q => DoubleCech.hD y M hMI q p) (fun p => Kleiman.Cech.Cochain (fun J => ↥(T.sub J)) p)
    (fun p => Kleiman.Cech.d (fun J => ↥(T.sub J)) T.res p) (fun p => DoubleCech.aug y T M hrow p)
    (fun q => ↥(cellCOf F B q)) (fun q => DoubleCech.dC y B hBm q) (fun q => DoubleCech.colAug y B M hB hcol0 q)
    (DoubleCech.comm hMJ hMI) (DoubleCech.aug_chain hMJ T hrow) (DoubleCech.col_chain hMJ hMI hB hcol0 hBm)
    (DoubleCech.aug_inj T hrow c₀ hc₀) (DoubleCech.row_zero hMI hM T hrow) (DoubleCech.row_succ hSq hMI T hrow)
    (DoubleCech.col_inj hB hcol0 J₀) (DoubleCech.col_zero hMJ hM hB hcol) (DoubleCech.col_succ hMJ hM hcol) n
  obtain ⟨eT⟩ := DoubleCech.T_equiv T n
  obtain ⟨eB⟩ := DoubleCech.B_equiv hBm n
  exact ⟨eT.trans (e.trans eB)⟩
end DoubleCech
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
