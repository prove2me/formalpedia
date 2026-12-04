-- Prove2me | solution 1 for GlobalTheory.PointStab.stab_blockDiag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:10:10.853358+00:00
-- url     : https://prove2.me/submissions/55cc8a88-5b6b-4d3a-82ae-fe90e76e7a79

import Mathlib
import Definitions.hex_1d.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_Point
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_e9.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularStabilizerPointMatrixBlockDiagonal
import Theorems.hex_4d.hex_45.Thm_GlobalTheory_PointStab_ptEntry_monomial
import Theorems.hex_9c.hex_3b.Thm_GlobalTheory_PointStab_mul_mono
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_68.hex_e5.Thm_Formalism_DoubleCosetMeasures_P_Phase_mul_mono
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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
attribute [local simp] Formalism.L2.S.ptEquiv_apply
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
open GlobalTheory GlobalTheory.PointStab
open Formalism.MainNotions.S
namespace GlobalTheory.PointStab
theorem _root_.solution : ∀ {K : Type} [Field K] (sig : K →+* K), (∀ x, sig (sig x) = x) → ∀ (r : ℕ) (w : Formalism.MainNotions.S.Point K (r + 1)) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) K), Formalism.MainNotions.S.ZhatOM Z = Formalism.MainNotions.S.ptMat w → (∀ s s' : Matrix (Fin (r + 1)) (Fin (r + 1)) K, Formalism.MainNotions.S.IsUpUni s → Formalism.MainNotions.S.IsUpUni s' → (s.map sig).transpose * Z * s' = Z → ∀ a b : Fin (r + 1), Formalism.L2.SG.RealObj.blkOf w.1 a.1 ≠ Formalism.L2.SG.RealObj.blkOf w.1 b.1 → s' a b = 0) ∧ ∀ s' : Matrix (Fin (r + 1)) (Fin (r + 1)) K, Formalism.MainNotions.S.IsUpUni s' → (∀ a b : Fin (r + 1), Formalism.L2.SG.RealObj.blkOf w.1 a.1 ≠ Formalism.L2.SG.RealObj.blkOf w.1 b.1 → s' a b = 0) → ∃ s : Matrix (Fin (r + 1)) (Fin (r + 1)) K, Formalism.MainNotions.S.IsUpUni s ∧ (s.map sig).transpose * Z * s' = Z := by
  intro K _ sig hsig r w Z hZ
  obtain ⟨σ, t, h⟩ := ptEntry_monomial w.1 (fun b hb => (w.2.1 b hb).1)
  rw [w.2.2] at h
  let σ' : Fin (r + 1) → Fin (r + 1) := fun a => ⟨σ a, (h a a.2).1⟩
  let β : Fin (r + 1) → ℕ := fun a => Formalism.L2.SG.RealObj.blkOf w.1 a.1
  let c : Fin (r + 1) → K := fun a => (-1) ^ (r - σ a) * t a
  have hc : ∀ a, c a ≠ 0 := fun a => mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (h a a.2).2.2.2.1
  have hσ : ∀ a, σ' (σ' a) = a := fun a => Fin.ext (h a a.2).2.1
  have hβσ : ∀ a, β (σ' a) = β a := fun a => (h a a.2).2.2.1
  have hlt : ∀ a b, β a < β b → a < b := fun a b hab => by
    by_contra h'
    exact absurd (((h b b.2).2.2.2.2 a a.2).1 (not_lt.1 h')) (not_le.2 hab)
  have hrev : ∀ a b, β a = β b → a < b → σ' b < σ' a := fun a b hab hl => by
    have h1 := ((h a a.2).2.2.2.2 b b.2).2.1 hab
    have h2 : (a : ℕ) < b := hl
    show σ b < σ a
    omega
  have hZ' : ∀ a b, Z a b = if b = σ' a then c a else 0 := by
    intro a b
    have e0 := congrFun (congrFun hZ a) b
    simp only [ZhatOM, ptMat] at e0
    have e : Z a b = (-1) ^ (r - b.val) * ptEntry w.1 a b := by
      rw [← e0, ← mul_assoc, ← mul_pow]; simp
    rw [e, ((h a a.2).2.2.2.2 b b.2).2.2]
    by_cases hb : b = σ' a
    · subst hb; simp [σ', c]
    · have h3 : ¬ (b : ℕ) = σ a := fun h' => hb (Fin.ext h')
      simp [hb, h3]
  have hmm := mul_mono σ' hσ c Z hZ'
  have hLapp : ∀ s : Matrix (Fin (r + 1)) (Fin (r + 1)) K, ∀ i a, (s.map sig).transpose i a = sig (s a i) :=
    fun s i a => rfl
  refine ⟨fun s s' hs hs' hE a b hab => ?_, fun s' hs' hbd => ?_⟩
  · generalize hLdef : (s.map sig).transpose = L at hE
    have hLapp' : ∀ i a, L i a = sig (s a i) := fun i a => by rw [← hLdef]; rfl
    have hLT : L.BlockTriangular OrderDual.toDual := fun i j hij => by
      have hij' : i < j := OrderDual.toDual_lt_toDual.1 hij
      rw [hLapp', (hs j i).1 hij', map_zero]
    have hdet : L.det = 1 := by
      rw [Matrix.det_of_lowerTriangular L hLT]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [hLapp', (hs i i).2 rfl, map_one]
    have hu : IsUnit L.det := by rw [hdet]; exact isUnit_one
    letI : Invertible L := Matrix.invertibleOfIsUnitDet L hu
    have hBT := Matrix.blockTriangular_inv_of_blockTriangular hLT
    have e : L⁻¹ * Z = Z * s' := by
      calc L⁻¹ * Z = L⁻¹ * (L * Z * s') := by rw [hE]
        _ = Z * s' := by
          rw [Matrix.mul_assoc L, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
    rw [hmm] at e
    rcases lt_or_gt_of_ne hab with h1 | h1
    · have h2 : σ' a < σ' b := hlt _ _ (by rw [hβσ, hβσ]; exact h1)
      have h3 := e (σ' a) (σ' b)
      rw [hσ, hσ, hBT (OrderDual.toDual_lt_toDual.2 h2), zero_mul, eq_comm] at h3
      exact (mul_eq_zero.1 h3).resolve_left (hc _)
    · exact (hs' a b).1 (hlt _ _ h1)
  · have hs'T : s'.BlockTriangular id := fun i j hij => (hs' i j).1 hij
    have hdet : s'.det = 1 := by
      rw [Matrix.det_of_upperTriangular hs'T]
      exact Finset.prod_eq_one fun i _ => (hs' i i).2 rfl
    have hu : IsUnit s'.det := by rw [hdet]; exact isUnit_one
    letI : Invertible s' := Matrix.invertibleOfIsUnitDet s' hu
    have hUup := Matrix.blockTriangular_inv_of_blockTriangular hs'T
    have hs'β : s'.BlockTriangular (OrderDual.toDual ∘ β) := fun i j hij =>
      hbd i j (ne_of_lt (OrderDual.toDual_lt_toDual.1 hij))
    have hUβ := Matrix.blockTriangular_inv_of_blockTriangular hs'β
    have hsU : s' * s'⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
    have hUs : s'⁻¹ * s' = 1 := Matrix.nonsing_inv_mul _ hu
    generalize s'⁻¹ = U at hUup hUβ hsU hUs
    have hUdiag : ∀ i, U i i = 1 := by
      intro i
      have h1 : (s' * U) i i = 1 := by rw [hsU]; simp
      rw [Matrix.mul_apply, Finset.sum_eq_single i, (hs' i i).2 rfl, one_mul] at h1
      · exact h1
      · intro k _ hk
        rcases lt_or_gt_of_ne hk with h | h
        · rw [(hs' i k).1 h, zero_mul]
        · rw [hUup (show id i < id k from h), mul_zero]
      · simp
    let s : Matrix (Fin (r + 1)) (Fin (r + 1)) K := fun a i => sig (c i * U (σ' i) (σ' a) / c a)
    have hs : IsUpUni s := by
      intro a i
      refine ⟨fun hia => ?_, fun hai => ?_⟩
      · have h0 : U (σ' i) (σ' a) = 0 := by
          rcases lt_trichotomy (β i) (β a) with h1 | h1 | h1
          · exact hUβ (OrderDual.toDual_lt_toDual.2 (by rw [hβσ, hβσ]; exact h1))
          · exact hUup (show id (σ' a) < id (σ' i) from hrev _ _ h1 hia)
          · exact absurd (hlt _ _ h1) (not_lt.2 hia.le)
        simp [s, h0]
      · subst hai
        simp [s, hUdiag, hc a]
    refine ⟨s, hs, ?_⟩
    have e : (s.map sig).transpose * Z = Z * U := by
      rw [hmm]
      intro i a
      rw [hLapp]
      simp only [s, hsig]
      exact div_mul_cancel₀ _ (hc a)
    rw [e, Matrix.mul_assoc, hUs, Matrix.mul_one]
end GlobalTheory.PointStab
