-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.Base.exists_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:24:14.877471+00:00
-- url     : https://prove2.me/submissions/613a943d-bfe3-406e-8154-cba203522348

import Definitions.hex_11.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RaisingLoweringNormIdentities
import Definitions.hex_a4.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NChart
import Definitions.hex_d3.hex_11.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_OneParameterSubgroups_ExistsCyclic
import Definitions.hex_fb.hex_d5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_BasePointPsiExpFormula
import Theorems.hex_fc.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_trace_shift
import Theorems.hex_9a.hex_54.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_formJ_emb
import Theorems.hex_99.hex_1c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_formJ_bvec_left
import Theorems.hex_20.hex_d2.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_formJ_bvec_right
import Theorems.hex_52.hex_89.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_emb_lt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b8.hex_73.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_Hpk_apply
import Theorems.hex_6a.hex_4a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_Hpk_herm
import Theorems.hex_d8.hex_47.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_Hpk_sq
import Theorems.hex_04.hex_c6.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_N_formV_symm
import Theorems.hex_f5.hex_7f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_N_frame
import Theorems.hex_95.hex_fe.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_flipB_val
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base
open ReciprocityTheory.ChartRestriction.DS.Lap.Base.N
open Matrix Formalism.QuantumDeterminants Finset
open scoped Matrix.Norms.Operator
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base
theorem _root_.solution (hk : 1 ≤ k) : ∃ P : Mat k r, Formalism.MainNotions.S.IsCayley k r (parEps k r) P ∧
    WCols k r P ∧ ∀ Y ∈ lieN (levF (levB k r)) (adjH (Hpk k r)),
      trace (dMat (dNode k r) * (P * Y * P⁻¹)) =
        ∑ a, (Y (eI k r a) (nxt k r a) - starRingEnd ℂ (Y (eI k r a) (nxt k r a))) := by
  obtain ⟨e, f, z, hee, hff, hfe, hez, hfz, hzz, hx⟩ :=
    frame r (fun s => -((s.val : ℝ) + 1)) (fun a b hab => by
      have : (a.val : ℝ) < b.val := by exact_mod_cast hab
      simp only; linarith)
  let col : Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → ℂ := fun j =>
    if h : j.val < r then emb k (e ⟨j.val, h⟩)
    else if h2 : j.val < r + k then bvec ⟨j.val - r, by omega⟩
    else if h3 : j.val = r + k then emb k z else emb k (f ⟨2 * r + k - j.val, by omega⟩)
  let P : Mat k r := Matrix.of fun i j => col j i
  have hG : Pᴴ * Formalism.REAL.Jm (parEps k r) * P = Hpk k r := by
    ext i j
    have h0 : (Pᴴ * Formalism.REAL.Jm (parEps k r) * P) i j = formJ k r (col i) (col j) := by
      simp [Matrix.mul_apply, Formalism.REAL.Jm, Matrix.diagonal_apply, formJ, P]
    have hi := i.isLt
    have hj := j.isLt
    rw [h0, Hpk_apply]
    simp only [col, Fin.ext_iff, flipB_val, sgnB]
    split_ifs <;>
      first
      | omega
      | (rw [formJ_emb hk]
         simp only [hee, hff, hfe, hez, hfz, hzz, formV_symm (e _) (f _), formV_symm z (e _),
           formV_symm z (f _), Fin.ext_iff]
         first | (push_cast; rfl) | (split_ifs <;> first | omega | simp))
      | (rw [formJ_bvec_left _ (by simp only; omega), emb_lt _ _ (by simp only; omega)])
      | (rw [formJ_bvec_right _ (by simp only; omega), emb_lt _ _ (by simp only; omega), star_zero])
      | (rw [formJ_bvec_left _ (by simp only; omega)]
         simp only [bvec, Pi.single_apply, Fin.ext_iff]
         split_ifs <;> first | omega | rfl)
  have hL : (Hpk k r * Pᴴ * Formalism.REAL.Jm (parEps k r)) * P = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ, hG, Hpk_sq]
  have hdet : IsUnit P.det := Matrix.isUnit_det_of_left_inverse hL
  have hinv : P⁻¹ = Hpk k r * Pᴴ * Formalism.REAL.Jm (parEps k r) := Matrix.inv_eq_left_inv hL
  have hPP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul _ hdet
  refine ⟨P, ⟨(Matrix.isUnit_iff_isUnit_det _).mpr hdet, hG⟩, fun j => ?_, fun Y hY => ?_⟩
  · have := j.isLt
    funext i
    simp only [bvec, Matrix.mulVec_single_one, Matrix.col_apply, P, Matrix.of_apply, col, wI,
      Fin.val_castSucc, show ¬ (r + j.val < r) by omega, show r + j.val < r + k by omega,
      dif_pos, dif_neg, not_false_eq_true, Nat.add_sub_cancel_left]
  · set D := dMat (dNode k r) with hD
    have hDP : ∀ i j, (D * P) i j = (dNode k r i : ℂ) * col j i := fun i j => by
      simp [hD, dMat, Matrix.diagonal_mul, P]
    have hcol : ∀ j j' : Fin (2 * r + k + 1), (∀ i, (D * P) i j = P i j') →
        ∀ i, (P⁻¹ * (D * P)) i j = if i = j' then 1 else 0 := by
      intro j j' h i
      rw [← Matrix.one_apply, ← hPP, Matrix.mul_apply, Matrix.mul_apply]
      simp only [h]
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc D, ← Matrix.mul_assoc]
    refine trace_shift _ Y ?_ (fun a => hcol _ _ fun i => ?_) (fun i j h1 h2 => ?_) hY
    · have hJ : (Formalism.REAL.Jm (parEps k r))ᴴ = Formalism.REAL.Jm (parEps k r) := by
        rw [Formalism.REAL.Jm, Matrix.diagonal_conjTranspose]; congr 1; funext a
        simp only [Pi.star_apply]; split_ifs <;> simp
      have hDh : Dᴴ = D := by
        rw [hD, dMat, Matrix.diagonal_conjTranspose]; congr 1; funext a; simp
      have hDJ : D * Formalism.REAL.Jm (parEps k r) = Formalism.REAL.Jm (parEps k r) * D := by
        rw [hD, dMat, Formalism.REAL.Jm, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1; funext a; ring
      rw [hinv]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Hpk_herm, hJ, hDh, Matrix.mul_assoc,
        Hpk_sq, Matrix.mul_one]
      rw [← Matrix.mul_assoc D, hDJ, Matrix.mul_assoc]
    · have ha := a.isLt
      rw [hDP]
      have e1 : col (eI k r a) = emb k (e a) := by simp [col, eI]
      have e2 : col (nxt k r a) = emb k (fun s => -((s.val : ℝ) + 1) * e a s) := by
        simp only [hx]
        unfold nxt
        split_ifs with h
        · simp [col, h]
        · simp [col]
      rw [e1]
      show _ = col (nxt k r a) i
      rw [e2]
      unfold emb dNode
      split_ifs with h1 h2 h2
      · omega
      · simp
      · have : i.val + 1 - k = (i.val - k) + 1 := by omega
        rw [this]; push_cast; ring
      · simp
    · rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [hDP]
      have : col j = bvec ⟨j.val - r, by omega⟩ := by simp [col, show ¬ j.val < r by omega, h2]
      rw [this]
      by_cases hc : c.val < k
      · simp [dNode, hc]
      · have : c ≠ ⟨j.val - r, by omega⟩ := fun h => hc (by rw [h]; simp only; omega)
        simp [bvec, this]
end ReciprocityTheory.ChartRestriction.DS.Lap.Base
