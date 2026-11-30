-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.generator_pair_conditions_of_admitted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:34:25.038381+00:00
-- url     : https://prove2.me/submissions/0fc05c63-dfc6-4047-bda7-191e03393130

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_c0.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_CoeUntopDLeAlt
import Theorems.hex_80.hex_84.Thm_Formalism_MainNotions_G_symbolGeneratorData_coe_untopD_le_alt
import Theorems.hex_3c.hex_94.Thm_Formalism_MainNotions_G_symbolGeneratorData_le_untopD_of_coe_le
import Theorems.hex_19.hex_b5.Thm_P2M_Formalism_MainNotions_G_symbolGeneratorData_le_coe_unbotD__7928e1bc829e
import Theorems.hex_8c.hex_8a.Thm_Formalism_MainNotions_G_symbolGeneratorData_unbotD_le_of_le_coe
import Theorems.hex_ac.hex_c9.Thm_Formalism_MainNotions_G_symbolGeneratorData_lattice_path_nonneg_prefix
import Theorems.hex_6d.hex_6e.Thm_Formalism_MainNotions_G_symbolGeneratorData_lattice_path_zero_prefix
import Theorems.hex_79.hex_73.Thm_Formalism_MainNotions_G_symbolGeneratorData_even_of_lower_letter
import Theorems.hex_5f.hex_f0.Thm_Formalism_MainNotions_G_symbolGeneratorData_letter_enum_mono
import Theorems.hex_8c.hex_28.Thm_Formalism_MainNotions_G_symbolGeneratorData_letter_enum_mem
import Theorems.hex_cd.hex_a8.Thm_Formalism_MainNotions_G_symbolGeneratorData_first_letter_is_lower
import Theorems.hex_28.hex_6e.Thm_Formalism_MainNotions_G_symbolGeneratorData_span_mul_image_mem_span
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hA3 : Formalism.MainNotions.SourceCleaning.StandardMonomialSpanBis D) (hB1 : Formalism.MainNotions.SourceCleaning.PathPairCorrespondence D) : GeneratorSpanInclusion := by
  intro p n' r K _ _ _ _ O _ _ _ _ X j P hP
  obtain ⟨d', d'', A, G, Mx, hA, hG, hW, hC, rfl⟩ := hP
  have hr : 1 ≤ r := by have := X.hH.2.1; omega
  have hMK : Mj X.Fr j + r ≤ K := by
    have h1 : Mj X.Fr j ≤ X.N₁ := X.hV.2.2.2.2.2.2.2.1 j
    have h2 := X.hK
    omega
  let nxt : Fin (Mj X.Fr j) → Fin (Mj X.Fr j) := fun i => if h : i.val + 1 < Mj X.Fr j then ⟨i.val + 1, h⟩ else i
  let thA : Fin (Mj X.Fr j) → ℤ := fun i =>
    (valS (LLs X.Fr j).toLetters {y | y ≤ i} A).untopD (max (Mx i) (Mx (nxt i)))
  let MA : Fin (Mj X.Fr j) → ℤ := fun i => (lam1S (LLs X.Fr j).toLetters {y | y ≤ i} A).unbotD 0
  let thG : Fin (Mj X.Fr j) → ℤ := fun i => (valS (LLs X.Fr j).toLetters {y | y ≤ i} G).untopD 0
  let MG : Fin (Mj X.Fr j) → ℤ := fun i =>
    (lam1S (LLs X.Fr j).toLetters {y | y ≤ i} G).unbotD (min (Mx i) (Mx (nxt i)))
  have hAs := (hA3 p O X.S (Mj X.Fr j) r (LLs X.Fr j).toLetters d' thA MA).1
  have hGs := (hA3 p O X.S (Mj X.Fr j) K (LLs X.Fr j).toLetters d'' thG MG).1
  unfold A3at at hAs hGs
  have hA' := (Set.ext_iff.1 hAs A).1 ⟨hA, fun i => ⟨coe_untopD_le_alt _ _, le_coe_unbotD' _ _⟩⟩
  have hG' := (Set.ext_iff.1 hGs G).1 ⟨hG, fun i => ⟨coe_untopD_le_alt _ _, le_coe_unbotD' _ _⟩⟩
  refine span_mul_image_mem_span (rename (plVar (K := K))) (rename (tanVar (r := r))) (plnm X.Fr j O K) _ _ _ ?_ hA' hG'
  rintro _ ⟨P1, I', hI', h1, rfl⟩ _ ⟨P2, I'', hI'', h2, rfl⟩
  apply Submodule.subset_span

  have hpred : ∀ i : Fin (Mj X.Fr j), ¬ X.Fr.IsW j (eL X.Fr j i) →
      ∃ i' : Fin (Mj X.Fr j), i'.succ = i.castSucc ∧ nxt i' = i ∧
        ({y | y < i} : Set (Fin (Mj X.Fr j))) = {y | y ≤ i'} := by
    intro i hi
    have h0 : i.val ≠ 0 := fun h => hi (first_letter_is_lower X.Fr X.hV hr j i h)
    refine ⟨⟨i.val - 1, by omega⟩, ?_, ?_, ?_⟩
    · ext; simp; omega
    · have h3 : i.val - 1 + 1 < Mj X.Fr j := by have := i.2; omega
      show (if h : i.val - 1 + 1 < Mj X.Fr j then (⟨i.val - 1 + 1, h⟩ : Fin (Mj X.Fr j)) else _) = i
      rw [dif_pos h3]
      ext; simp; omega
    · ext y
      show y < i ↔ y ≤ (⟨i.val - 1, by omega⟩ : Fin (Mj X.Fr j))
      rw [Fin.lt_def, Fin.le_def]
      show y.val < i.val ↔ y.val ≤ i.val - 1
      omega
  have hCond : ∀ i, CondC (LLs X.Fr j).toLetters P1.mu P2.mu i := by
    intro i
    unfold CondC
    by_cases hiW : X.Fr.IsW j (eL X.Fr j i)
    ·
      have hWle : ∀ i' : Fin (Mj X.Fr j), i'.val < i.val + 1 → X.Fr.IsW j (eL X.Fr j i') := by
        intro i' hi'
        have := letter_enum_mono X.Fr j (show i' ≤ i by rw [Fin.le_def]; omega)
        unfold Frames.IsW at hiW ⊢
        omega
      have hvec : ∀ i' : Fin (Mj X.Fr j), i'.val < i.val + 1 → (LLs X.Fr j).toLetters.vec i' = true := by
        intro i' hi'
        show decide (Even (eL X.Fr j i')) = true
        exact decide_eq_true (even_of_lower_letter X.Fr X.hV hr j _ (letter_enum_mem X.Fr j i') (hWle i' hi'))
      rw [if_pos (hvec i (by omega))]
      have hz : P2.mu i.succ = 0 :=
        lattice_path_zero_prefix P2 (i.val + 1) (by have := i.2; omega) (fun i' hi' => ⟨hvec i' hi', hW i' (hWle i' hi')⟩)
      have hn : 0 ≤ P1.mu i.castSucc (lastIdx r) :=
        lattice_path_nonneg_prefix P1 i.val (by have := i.2; omega) (fun i' hi' => hvec i' (by omega)) _
      rw [hz]
      exact hn
    · obtain ⟨i', e1, e2, e3⟩ := hpred i hiW
      obtain ⟨c1, c2⟩ := hC i hiW
      by_cases hE : Even (eL X.Fr j i)
      · have hv : (LLs X.Fr j).toLetters.vec i = true := decide_eq_true hE
        rw [if_pos hv]
        obtain ⟨g1, g2⟩ := c1 hE
        rw [add_zero, e3] at g2
        have k1 : P2.mu i.succ 0 ≤ Mx i := le_trans (h2 i).2 (unbotD_le_of_le_coe g1 (min_le_left _ _))
        have k2 : Mx i ≤ P1.mu i'.succ (lastIdx r) :=
          le_trans (le_untopD_of_coe_le g2 (by rw [e2]; exact le_max_right _ _)) (h1 i').1
        rw [← e1]
        exact le_trans k1 k2
      · have hv : ¬ (LLs X.Fr j).toLetters.vec i = true := by
          intro h; exact hE (of_decide_eq_true h)
        rw [if_neg hv]
        obtain ⟨g1, g2⟩ := c2 hE
        rw [add_zero] at g2
        rw [e3] at g1
        have k1 : P2.mu i'.succ 0 ≤ Mx i :=
          le_trans (h2 i').2 (unbotD_le_of_le_coe g1 (by rw [e2]; exact min_le_right _ _))
        have k2 : Mx i ≤ P1.mu i.succ (lastIdx r) := le_trans (le_untopD_of_coe_le g2 (le_max_left _ _)) (h1 i).1
        rw [← e1]
        exact le_trans k1 k2
  obtain ⟨Pth, hPth⟩ := (hB1 (Mj X.Fr j) r K (LLs X.Fr j).toLetters (fun i => d' i + d'' i) hMK P1.mu P2.mu).2
    ⟨d', d'', fun _ => rfl, ⟨P1, rfl⟩, ⟨P2, rfl⟩, hCond⟩
  exact ⟨_, Pth, P1.mu, P2.mu, I', I'', hPth, hI', hI'', rfl⟩
end Formalism.MainNotions.G.symbolGeneratorData
