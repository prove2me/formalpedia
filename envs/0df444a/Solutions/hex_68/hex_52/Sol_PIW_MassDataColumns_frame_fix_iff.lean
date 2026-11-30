-- Prove2me | solution 1 for PIW.MassDataColumns.frame_fix_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:07:15.495904+00:00
-- url     : https://prove2.me/submissions/fd1e69e2-00c5-4e79-b502-27a67c2249c1

import Definitions.hex_f7.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HBlock
import Definitions.hex_d0.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HFrame
import Theorems.hex_d2.hex_9c.Thm_PIW_MassDataColumns_mem_range_hEmbGL_iff
import Theorems.hex_b3.hex_af.Thm_PIW_MassDataColumns_col_unit_iff
import Theorems.hex_e3.hex_a9.Thm_PIW_MassDataColumns_row_unit_iff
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
open PIW PIW.MassDataColumns
open Matrix Formalism.FourierDecayAlt.S3
variable {A : Type} [CommRing A] {r k : ℕ}
variable {K : Type} [Field K] {r k : ℕ}
namespace PIW.MassDataColumns
theorem _root_.solution (g1 Q : GL (Idx r k) K) (g2 J1 : Matrix (Idx r k) (Idx r k) K) (hJ : IsUnit J1.det)
    (hU : g2ᵀ * J1 * (g1 : Matrix (Idx r k) (Idx r k) K) = J1)
    (y1 y2 : Idx r k → Idx r k → K) (dl : Idx r k → Idx r k) (l : Idx r k → K)
    (hl : ∀ s, ¬ IsW s → l s ≠ 0) (hdl : ∀ s, ¬ IsW s → ¬ IsW (dl s))
    (hdls : ∀ s, ¬ IsW s → ∃ s', ¬ IsW s' ∧ dl s' = s)
    (hy1 : ∀ s, ¬ IsW s → ((Q⁻¹ : GL (Idx r k) K) : Matrix (Idx r k) (Idx r k) K) *ᵥ y1 s = Pi.single s 1)
    (hy2 : ∀ s, ¬ IsW s → (Q : Matrix (Idx r k) (Idx r k) K)ᵀ *ᵥ (J1ᵀ *ᵥ y2 s) = l s • Pi.single (dl s) 1) :
    (∀ s, ¬ IsW s → (g1 : Matrix (Idx r k) (Idx r k) K) *ᵥ y1 s = y1 s ∧ g2 *ᵥ y2 s = y2 s) ↔
      Q⁻¹ * g1 * Q ∈ (hEmbGL (A := K) r k).range := by
  set G1 : Matrix (Idx r k) (Idx r k) K := (g1 : Matrix (Idx r k) (Idx r k) K) with hG1
  set G1i : Matrix (Idx r k) (Idx r k) K := ((g1⁻¹ : GL (Idx r k) K) : Matrix (Idx r k) (Idx r k) K) with hG1i
  set Qm : Matrix (Idx r k) (Idx r k) K := (Q : Matrix (Idx r k) (Idx r k) K) with hQm
  set Qi : Matrix (Idx r k) (Idx r k) K := ((Q⁻¹ : GL (Idx r k) K) : Matrix (Idx r k) (Idx r k) K) with hQi
  have e1 : G1 * G1i = 1 := by rw [hG1, hG1i, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have eQ : Qm * Qi = 1 := by rw [hQm, hQi, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have eQ' : Qi * Qm = 1 := by rw [hQm, hQi, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hJt : IsUnit J1ᵀ.det := by rw [Matrix.det_transpose]; exact hJ
  have eJ : J1ᵀ⁻¹ * J1ᵀ = 1 := Matrix.nonsing_inv_mul _ hJt
  have eJ' : J1ᵀ * J1ᵀ⁻¹ = 1 := Matrix.mul_nonsing_inv _ hJt
  have hT : J1ᵀ * g2 * J1ᵀ⁻¹ = G1iᵀ := by
    have hUt : G1ᵀ * J1ᵀ * g2 = J1ᵀ := by
      have := congrArg Matrix.transpose hU
      simpa [Matrix.transpose_mul, Matrix.mul_assoc] using this
    have hit : G1iᵀ * G1ᵀ = 1 := by rw [← Matrix.transpose_mul, e1, Matrix.transpose_one]
    calc J1ᵀ * g2 * J1ᵀ⁻¹ = G1iᵀ * (G1ᵀ * J1ᵀ * g2) * J1ᵀ⁻¹ := by
          rw [← Matrix.mul_assoc G1iᵀ, ← Matrix.mul_assoc G1iᵀ, hit, Matrix.one_mul]
      _ = G1iᵀ := by rw [hUt, Matrix.mul_assoc, eJ', Matrix.mul_one]
  set Mm : Matrix (Idx r k) (Idx r k) K := ((Q⁻¹ * g1 * Q : GL (Idx r k) K) : Matrix (Idx r k) (Idx r k) K) with hMm
  have hM : Mm = Qi * G1 * Qm := by simp [hMm, hQi, hG1, hQm, Units.val_mul]
  have hMi : (((Q⁻¹ * g1 * Q)⁻¹ : GL (Idx r k) K) : Matrix (Idx r k) (Idx r k) K) = Qi * G1i * Qm := by
    have : (Q⁻¹ * g1 * Q)⁻¹ = Q⁻¹ * g1⁻¹ * Q := by group
    rw [this]
    simp [hQi, hG1i, hQm, Units.val_mul]
  have hQQ : ∀ v : Idx r k → K, Qm *ᵥ (Qi *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, eQ, Matrix.one_mulVec]
  have hQQ' : ∀ v : Idx r k → K, Qi *ᵥ (Qm *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, eQ', Matrix.one_mulVec]

  have c1 : ∀ s, ¬ IsW s → (G1 *ᵥ y1 s = y1 s ↔ ∀ t, Mm t s = (1 : Matrix (Idx r k) (Idx r k) K) t s) := by
    intro s hs
    have hyQ : y1 s = Qm *ᵥ Pi.single s 1 := by rw [← hy1 s hs, hQQ]
    rw [← col_unit_iff, hM, hyQ]
    simp only [← Matrix.mulVec_mulVec]
    constructor
    · intro h
      rw [h, hQQ']
    · intro h
      rw [← hQQ (G1 *ᵥ (Qm *ᵥ Pi.single s 1)), h]
  have eQt : Qiᵀ * Qmᵀ = 1 := by rw [← Matrix.transpose_mul, eQ, Matrix.transpose_one]
  have eQt' : Qmᵀ * Qiᵀ = 1 := by rw [← Matrix.transpose_mul, eQ', Matrix.transpose_one]
  have hTT : ∀ v : Idx r k → K, Qmᵀ *ᵥ (Qiᵀ *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, eQt', Matrix.one_mulVec]
  have hTT' : ∀ v : Idx r k → K, Qiᵀ *ᵥ (Qmᵀ *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, eQt, Matrix.one_mulVec]

  have c2 : ∀ s, ¬ IsW s → (g2 *ᵥ y2 s = y2 s ↔
      ∀ t, (Qi * G1i * Qm) (dl s) t = (1 : Matrix (Idx r k) (Idx r k) K) (dl s) t) := by
    intro s hs
    rw [← row_unit_iff]
    have hls := hl s hs
    have step1 : g2 *ᵥ y2 s = y2 s ↔ G1iᵀ *ᵥ (J1ᵀ *ᵥ y2 s) = J1ᵀ *ᵥ y2 s := by
      rw [← hT]
      simp only [← Matrix.mulVec_mulVec]
      have hJJ : ∀ v : Idx r k → K, J1ᵀ⁻¹ *ᵥ (J1ᵀ *ᵥ v) = v := fun v => by
        rw [Matrix.mulVec_mulVec, eJ, Matrix.one_mulVec]
      rw [hJJ]
      constructor
      · intro h; rw [h]
      · intro h
        have := congrArg (fun v => J1ᵀ⁻¹ *ᵥ v) h
        simp only [hJJ] at this
        exact this
    rw [step1]
    set u : Idx r k → K := Pi.single (dl s) 1 with hu
    have hw : J1ᵀ *ᵥ y2 s = Qiᵀ *ᵥ (l s • u) := by rw [← hy2 s hs, hTT']
    have eqT : (Qi * G1i * Qm)ᵀ = Qmᵀ * G1iᵀ * Qiᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [eqT, hw]
    simp only [← Matrix.mulVec_mulVec]
    constructor
    · intro h
      have h2 : Qmᵀ *ᵥ (G1iᵀ *ᵥ (Qiᵀ *ᵥ (l s • u))) = l s • u := by rw [h, hTT]
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul] at h2
      exact smul_right_injective _ hls h2
    · intro h
      calc G1iᵀ *ᵥ (Qiᵀ *ᵥ (l s • u)) = Qiᵀ *ᵥ (Qmᵀ *ᵥ (G1iᵀ *ᵥ (Qiᵀ *ᵥ (l s • u)))) := by rw [hTT']
        _ = Qiᵀ *ᵥ (l s • u) := by
          simp only [Matrix.mulVec_smul, h]
  rw [mem_range_hEmbGL_iff, hMi]
  constructor
  · intro h
    refine ⟨fun s hs => (c1 s hs).1 (h s hs).1, fun s hs => ?_⟩
    obtain ⟨s', hs', rfl⟩ := hdls s hs
    exact (c2 s' hs').1 (h s' hs').2
  · rintro ⟨h1, h2⟩ s hs
    exact ⟨(c1 s hs).2 (h1 s hs), (c2 s hs).2 (h2 (dl s) (hdl s hs))⟩
end PIW.MassDataColumns
