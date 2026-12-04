-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.RealDecompW.dc_of_zhat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T17:41:47.69476+00:00
-- url     : https://prove2.me/submissions/b14e82a0-c3ef-4e71-b650-a9c9ff8e9513

import Mathlib
import Definitions.hex_de.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HermitianSumFrames
import Definitions.hex_fd.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LeftInverseThreeBlocks
import Definitions.hex_d9.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SpanPreservation
import Definitions.hex_00.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HermitianZZEqNeg
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_99.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealDecomp
import Definitions.hex_b3.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealDecompW
import Theorems.hex_d1.hex_ca.Thm_Formalism_L2_SG_Pf_RowForm_RealDecompW_ker_triv
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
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
import Theorems.hex_71.hex_bc.Thm_Formalism_L2_SG_PoincareInHH_Cut_hJ_conj
import Theorems.hex_cb.hex_e1.Thm_Formalism_L2_SG_RealObj_HermitianBlockSpans_hJ_conj
import Theorems.hex_9b.hex_8d.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_famSc_castSucc
import Theorems.hex_69.hex_8e.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_hJ_conj
import Theorems.hex_c1.hex_e4.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_hJ_famSc
import Theorems.hex_b4.hex_74.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_inS_of_fix
import Theorems.hex_ce.hex_2a.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_isIsom_uMat
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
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
import Theorems.hex_29.hex_d0.Thm_P2M_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_famSc_last__852af07d0f0b
import Theorems.hex_ec.hex_db.Thm_P2M_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_witt_of_gram__3f7a65dddc3f
import Theorems.hex_94.hex_5d.Thm_P2M_Formalism_L2_SG_RealObj_InfCut_uMat_inv_mul__dfadc70623e4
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
open Matrix
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.RealDecompW
open Formalism.L2.SG.RealObj
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
variable {n r : ℕ} (ε : Fin n → Bool)
namespace Formalism.L2.SG.Pf.RowForm.RealDecompW
theorem _root_.solution (sc : ℝ) (hsc : sc ≠ 0) (e : Fin r → Fin n → ℂ) (z z' : Fin n → ℂ) (T T' : ℝ)
    (hee : ∀ a b, hJ ε (e a) (e b) = 0) (hez : ∀ a, hJ ε (e a) z = 0) (hez' : ∀ a, hJ ε (e a) z' = 0)
    (hzz : hJ ε z z = -(T : ℂ)) (hzz' : hJ ε z' z' = -(T' : ℂ)) (g g' : Formalism.REAL.UJ ε)
    (hZ : Zhat ε (famSc sc e z) (famSc sc e z') (Formalism.MainNotions.S.uMat g) =
      Zhat ε (famSc sc e z) (famSc sc e z') (Formalism.MainNotions.S.uMat g'))
    (hG : Gv T T' (Zhat ε (famSc sc e z) (famSc sc e z') (Formalism.MainNotions.S.uMat g)) ≠ 0) :
    ∃ s s' : Formalism.REAL.UJ ε, InS e z (Formalism.MainNotions.S.uMat s) ∧ InS e z' (Formalism.MainNotions.S.uMat s') ∧ g' = s * g * s'⁻¹ := by
  set f := famSc sc e z with hf
  set f' := famSc sc e z' with hf'
  set M := Formalism.MainNotions.S.uMat g with hM
  set M' := Formalism.MainNotions.S.uMat g' with hM'
  set Z := Zhat ε f f' M with hZdef
  have hz1 : ∀ a b, hJ ε (f a) (M *ᵥ f' b) = Z a b := fun a b => rfl
  have hz2 : ∀ a b, hJ ε (f a) (M' *ᵥ f' b) = Z a b := fun a b => (congrFun (congrFun hZ a) b).symm
  have FourierUniquenessMirabolic : ∀ a b, hJ ε (f a) (f b) = if a = Fin.last r ∧ b = Fin.last r then -(T : ℂ) else 0 :=
    hJ_famSc ε sc e z (T : ℂ) hee hez hzz
  have G22 : ∀ a b, hJ ε (M *ᵥ f' a) (M *ᵥ f' b) =
      if a = Fin.last r ∧ b = Fin.last r then -(T' : ℂ) else 0 :=
    fun a b => by rw [isIsom_uMat ε g]; exact hJ_famSc ε sc e z' (T' : ℂ) hee hez' hzz' a b
  have G21 : ∀ a b, hJ ε (M *ᵥ f' a) (f b) = star (Z b a) := fun a b => by
    rw [hJ_conj, hz1]; rfl
  let x : Fin (r + 1) ⊕ Fin (r + 1) → Fin n → ℂ := Sum.elim f (fun b => M *ᵥ f' b)
  let y : Fin (r + 1) ⊕ Fin (r + 1) → Fin n → ℂ := Sum.elim f (fun b => M' *ᵥ f' b)
  have hG' : ∀ i j, hJ ε (x i) (x j) = hJ ε (y i) (y j) := by
    rintro (a | a) (b | b)
    · rfl
    · show hJ ε (f a) (M *ᵥ f' b) = hJ ε (f a) (M' *ᵥ f' b)
      rw [hz1, hz2]
    · show hJ ε (M *ᵥ f' a) (f b) = hJ ε (M' *ᵥ f' a) (f b)
      rw [hJ_conj, hz1, hJ_conj ε (M' *ᵥ f' a), hz2]
    · show hJ ε (M *ᵥ f' a) (M *ᵥ f' b) = hJ ε (M' *ᵥ f' a) (M' *ᵥ f' b)
      rw [isIsom_uMat ε g, isIsom_uMat ε g']
  have hnd : (Matrix.of fun i j => hJ ε (x i) (x j)).det ≠ 0 := by
    intro hdet
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    apply hw0
    have E1 : ∀ a, (if a = Fin.last r then -(T : ℂ) * w (Sum.inl (Fin.last r)) else 0) +
        ∑ b, Z a b * w (Sum.inr b) = 0 := by
      intro a
      have := congrFun hw (Sum.inl a)
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, of_apply, Pi.zero_apply] at this
      change (∑ b, hJ ε (f a) (f b) * w (Sum.inl b)) + (∑ b, hJ ε (f a) (M *ᵥ f' b) * w (Sum.inr b)) = 0 at this
      simp only [FourierUniquenessMirabolic, hz1, ite_mul, zero_mul, ite_and] at this
      by_cases ha : a = Fin.last r
      · subst ha; simpa using this
      · simpa [ha] using this
    have E2 : ∀ a, ∑ b, star (Z b a) * w (Sum.inl b) +
        (if a = Fin.last r then -(T' : ℂ) * w (Sum.inr (Fin.last r)) else 0) = 0 := by
      intro a
      have := congrFun hw (Sum.inr a)
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, of_apply, Pi.zero_apply] at this
      change (∑ b, hJ ε (M *ᵥ f' a) (f b) * w (Sum.inl b)) +
        (∑ b, hJ ε (M *ᵥ f' a) (M *ᵥ f' b) * w (Sum.inr b)) = 0 at this
      simp only [G21, G22, ite_mul, zero_mul, ite_and] at this
      by_cases ha : a = Fin.last r
      · subst ha; simpa using this
      · simpa [ha] using this
    obtain ⟨h0, h0'⟩ := ker_triv Z T T' hG (fun b => w (Sum.inl b)) (fun b => w (Sum.inr b)) E1 E2
    funext i
    rcases i with a | a
    · exact congrFun h0 a
    · exact congrFun h0' a
  obtain ⟨s, hs⟩ := witt_of_gram' ε x y hG' hnd
  have hse : ∀ a, Formalism.MainNotions.S.uMat s *ᵥ f a = f a := fun a => hs (Sum.inl a)
  have hsg : ∀ b, Formalism.MainNotions.S.uMat s *ᵥ (M *ᵥ f' b) = M' *ᵥ f' b := fun b => hs (Sum.inr b)
  have hscale : ∀ a : Fin r, ((sc : ℂ) ^ (r - a.1))⁻¹ ≠ 0 := fun a =>
    inv_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hsc))
  have hfix : ∀ (G : Matrix (Fin n) (Fin n) ℂ) (z0 : Fin n → ℂ),
      (∀ a, G *ᵥ famSc sc e z0 a = famSc sc e z0 a) → InS e z0 G := by
    intro G z0 h
    refine inS_of_fix (fun a => ?_) ?_
    · have h1 := h (Fin.castSucc a)
      rw [famSc_castSucc, mulVec_smul] at h1
      exact smul_right_injective _ (hscale a) h1
    · have h1 := h (Fin.last r)
      rwa [famSc_last'] at h1
  have hinv : Formalism.MainNotions.S.uMat g'⁻¹ * Formalism.MainNotions.S.uMat g' = 1 := Formalism.L2.SG.RealObj.InfCut.uMat_inv_mul' g'
  refine ⟨s, g'⁻¹ * s * g, hfix _ z hse, hfix _ z' (fun b => ?_), by group⟩
  show (Formalism.MainNotions.S.uMat g'⁻¹ * Formalism.MainNotions.S.uMat s * Formalism.MainNotions.S.uMat g) *ᵥ famSc sc e z' b = famSc sc e z' b
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← hM, hsg, mulVec_mulVec, hinv, one_mulVec]
end Formalism.L2.SG.Pf.RowForm.RealDecompW
