-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.ge_older
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:32:08.828448+00:00
-- url     : https://prove2.me/submissions/7140eac5-7d72-4def-ba96-488feba4bb54

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_27.hex_41.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeOldest
import Theorems.hex_b6.hex_ff.Thm_Formalism_MainNotions_G_symbolGeneratorData_ge_N_lt
import Theorems.hex_43.hex_e7.Thm_Formalism_MainNotions_G_symbolGeneratorData_ge_N_inj
import Theorems.hex_41.hex_ca.Thm_Formalism_MainNotions_G_symbolGeneratorData_ge_Arow
import Theorems.hex_5f.hex_58.Thm_Formalism_MainNotions_G_symbolGeneratorData_ge_oldest
import Theorems.hex_69.hex_0a.Thm_Formalism_MainNotions_G_symbolGeneratorData_ge_frame
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_a1.hex_c8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_window_holds_even_tops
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
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r)
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (L₁ N₁ : ℕ) (hV : F.Valid L₁ N₁) (hn : Even n') (hr : 1 ≤ r) (j x : ℤ) (hx : x ∈ F.letters j)
    (hW : ¬ F.IsW j x) (y : ℤ) (hy : y ∈ F.letters j) (hE : Even y) (hyx : y < x)
    (hA : ∀ l < r, y ≠ Arow F x l) : y < F.oldest j x ∧ (F.IsW j y ∨ y ∈ F.LLset j) := by
  have hy' := hy
  have hx' := hx
  unfold Frames.letters at hy' hx'
  rw [Finset.mem_filter, Finset.mem_Icc] at hy' hx'
  have hN : r ≤ geN F x y := by
    by_contra h
    have hl : geN F x y < r := by omega
    have hOK := window_holds_even_tops n' r F L₁ N₁ hV hn hr x _ hl
    exact hA _ hl (ge_N_inj F hyx hOK.2.2 hy'.2 hE hOK.2.1 hOK.1 (ge_Arow F L₁ N₁ hV hn hr x _ hl).symm)
  obtain ⟨⟨ho1, ho2, ho3⟩, ho4⟩ := ge_oldest F L₁ N₁ hV hr j x hx hW
  refine ⟨?_, ?_⟩
  · by_contra h
    rcases eq_or_lt_of_le (not_lt.1 h) with h' | h'
    · rw [← h'] at hN; omega
    · have := ge_N_lt F h' hyx hy'.2 hE; omega
  · by_cases h0 : y < F.fr j 0
    · by_cases h1 : y ≤ F.fr (j - 1) (r - 1)
      · exact Or.inl h1
      · right
        unfold Frames.LLset
        rw [Finset.mem_filter, Finset.mem_Ioo]
        exact ⟨⟨by omega, h0⟩, hy'.2⟩
    · exfalso
      have hsub : ((Finset.Ioo y x).filter fun t => posOf n' t ∈ F.TT ∧ Even t) ⊆
          (Finset.range (r - 1)).image (fun i => F.fr j i) := by
        intro t ht
        simp only [mem_filter, mem_Ioo] at ht
        obtain ⟨i', hi', rfl⟩ := ge_frame F L₁ N₁ hV j t ht.2.1 (by omega) (r - 1) (by omega) (by omega)
        rw [Finset.mem_image]
        refine ⟨i', ?_, rfl⟩
        rw [Finset.mem_range]
        by_contra hc
        have : i' = r - 1 := by omega
        rw [this] at ht
        omega
      have h2 := Finset.card_le_card hsub
      have h3 := Finset.card_image_le (s := Finset.range (r - 1)) (f := fun i => F.fr j i)
      rw [Finset.card_range] at h3
      unfold geN at hN
      omega
end Formalism.MainNotions.G.symbolGeneratorData
