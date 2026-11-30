-- Prove2me | solution 1 for GlobalTheory.GaugeAlg.cob_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T00:44:50.594281+00:00
-- url     : https://prove2.me/submissions/c2658425-5173-4e55-9a0d-82fbd6e46576

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_56.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoboundaryOfInvariantUnitaryStepConstants
import Theorems.hex_e0.hex_96.Thm_GlobalTheory_GaugeAlg_hn_blk
import Theorems.hex_15.hex_a6.Thm_GlobalTheory_GaugeAlg_Cong_refl
import Theorems.hex_d2.hex_5b.Thm_GlobalTheory_GaugeAlg_Cong_trans
import Theorems.hex_3e.hex_69.Thm_GlobalTheory_GaugeAlg_Cong_hn
import Theorems.hex_dc.hex_1f.Thm_GlobalTheory_GaugeAlg_Bin_cong
import Theorems.hex_0d.hex_06.Thm_GlobalTheory_GaugeAlg_bin_swap
import Theorems.hex_f2.hex_84.Thm_GlobalTheory_GaugeAlg_cob_all
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open GlobalTheory GlobalTheory.GaugeAlg
open Matrix Formalism.UG
variable {E : Type} [Field E] {s : E →+* E} {Γ : Type} [CommGroup Γ]
namespace GlobalTheory.GaugeAlg
theorem _root_.solution [CharZero E] (hs : ∀ x, s (s x) = x) (C : ∀ n : ℕ, E → Matrix (Fin n) (Fin n) E → Γ)
    (h1 : ∀ n a J K, 2 ≤ n → HN s (blk a J) → Cong s J K → C n a J = C n a K)
    (h2 : ∀ n a b a' b' J, 2 ≤ n → HN s (blk a (blk b J)) → HN s (blk a' (blk b' J)) → Bin s a b a' b' →
      C (n + 1) a (blk b J) * C n b J = C (n + 1) a' (blk b' J) * C n b' J) :
    ∃ A : ∀ n : ℕ, Matrix (Fin n) (Fin n) E → Γ, (∀ n J K, HN s J → Cong s J K → A n J = A n K) ∧
      ∀ n J a J', 2 ≤ n → HN s J → Cong s J (blk a J') → A (n + 1) J = C n a J' * A n J' := by
  have ho : ∀ {n : ℕ} {K : Matrix (Fin n) (Fin n) E}, HN s K → HN s (blk 1 K) := fun hK =>
    (hn_blk s _ _).2 ⟨map_one s, one_ne_zero, hK⟩
  have sw : ∀ {n : ℕ} {a : E} {K : Matrix (Fin n) (Fin n) E}, HN s (blk a K) →
      Cong s (blk 1 (blk a K)) (blk a (blk 1 K)) := fun hK =>
    (bin_swap 1 _).cong ((hn_blk s _ _).1 hK).2.1 one_ne_zero ((hn_blk s _ _).1 hK).2.2.2
  have hs1 : ∀ {n : ℕ} {a : E} {K : Matrix (Fin n) (Fin n) E}, HN s (blk a K) →
      HN s (blk a (blk 1 K)) := fun hK => (sw hK).hn hs (ho hK)
  obtain ⟨A, hA1, hA2⟩ := cob_all hs (fun n a J => C (n + 1 + 1) a (blk 1 (blk 1 J)))
    (fun n a J K hJ h => h1 _ a _ _ (by omega) (hs1 (hs1 hJ)) ((h.blk 1).blk 1))
    (fun n a b a' b' J g g' hb => by
      have e : ∀ {a b : E}, HN s (blk a (blk b J)) →
          Cong s (blk 1 (blk 1 (blk b J))) (blk b (blk 1 (blk 1 J))) := fun g =>
        ((sw ((hn_blk s _ _).1 g).2.2).blk 1).trans (sw (hs1 ((hn_blk s _ _).1 g).2.2))
      rw [h1 _ a _ _ (by omega) (hs1 (hs1 g)) (e g), h1 _ a' _ _ (by omega) (hs1 (hs1 g')) (e g')]
      exact h2 _ a b a' b' _ (by omega) (((e g).blk a).hn hs (hs1 (hs1 g)))
        (((e g').blk a').hn hs (hs1 (hs1 g'))) hb)
  have inv : ∀ n J K, 2 ≤ n → HN s J → Cong s J K →
      A n J / (C n 1 J * C (n + 1) 1 (blk 1 J)) = A n K / (C n 1 K * C (n + 1) 1 (blk 1 K)) := by
    intro n J K hn hJ h
    rw [hA1 n J K hJ h, h1 n 1 J K hn (ho hJ) h, h1 (n + 1) 1 _ _ (by omega) (ho (ho hJ)) (h.blk 1)]
  refine ⟨fun n J => if 2 ≤ n then A n J / (C n 1 J * C (n + 1) 1 (blk 1 J)) else 1,
    fun n J K hJ h => ?_, fun n J a J' hn hJ h => ?_⟩
  · by_cases hn : 2 ≤ n
    · simp only [hn, if_true]; exact inv n J K hn hJ h
    · simp only [hn, if_false]
  · have hn' : 2 ≤ n + 1 := by omega
    have g := h.hn hs hJ
    simp only [hn, hn', if_true]
    rw [inv _ _ _ hn' hJ h, hA2 n _ a J' g (Cong.refl _), h1 _ 1 _ _ (by omega) (ho (ho g)) (sw g)]
    have q1 := h2 n 1 a a 1 J' hn (ho g) (hs1 g) (bin_swap _ _)
    have q2 := h2 (n + 1) 1 a a 1 (blk 1 J') hn' (ho (hs1 g)) (hs1 (hs1 g)) (bin_swap _ _)
    rw [← eq_mul_inv_iff_mul_eq] at q1 q2
    rw [q1, q2]
    simp only [div_eq_mul_inv, _root_.mul_inv_rev, inv_inv]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
end GlobalTheory.GaugeAlg
