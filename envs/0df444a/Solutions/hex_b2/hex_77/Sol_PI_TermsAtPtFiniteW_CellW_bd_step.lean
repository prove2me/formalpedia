-- Prove2me | solution 1 for PI.TermsAtPtFiniteW.CellW.bd_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:43:38.275335+00:00
-- url     : https://prove2.me/submissions/403e512a-52f5-4533-aa04-d92f1f3b59bb

import Mathlib
import Definitions.hex_c8.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CellBase
import Definitions.hex_0a.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CellBlock
import Theorems.hex_28.hex_fc.Thm_PI_TermsAtPtFiniteW_CellW_revJ_revJ
import Theorems.hex_f1.hex_94.Thm_PI_TermsAtPtFiniteW_CellW_revJ_conj_up
import Theorems.hex_0b.hex_74.Thm_PI_TermsAtPtFiniteW_CellW_intg_revJ
import Theorems.hex_d2.hex_2f.Thm_PI_TermsAtPtFiniteW_CellW_blocks_eq
import Theorems.hex_1d.hex_08.Thm_PI_TermsAtPtFiniteW_CellW_lo_11
import Theorems.hex_7a.hex_5d.Thm_PI_TermsAtPtFiniteW_CellW_lo_22
import Theorems.hex_ca.hex_c7.Thm_PI_TermsAtPtFiniteW_CellW_lo_12
import Theorems.hex_72.hex_89.Thm_PI_TermsAtPtFiniteW_CellW_up_11
import Theorems.hex_79.hex_4a.Thm_PI_TermsAtPtFiniteW_CellW_up_22
import Theorems.hex_a7.hex_5d.Thm_PI_TermsAtPtFiniteW_CellW_up_21
import Theorems.hex_03.hex_70.Thm_PI_TermsAtPtFiniteW_CellW_lo_of_blocks
import Theorems.hex_92.hex_8c.Thm_PI_TermsAtPtFiniteW_CellW_up_of_blocks
import Theorems.hex_b0.hex_fc.Thm_PI_TermsAtPtFiniteW_CellW_lo_one
import Theorems.hex_a3.hex_8a.Thm_PI_TermsAtPtFiniteW_CellW_submatrix_equiv_prod
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_55.hex_b4.Thm_PI_TermsAtPtFiniteW_CellW_exists_den
import Theorems.hex_ab.hex_ed.Thm_PI_TermsAtPtFiniteW_CellW_intg_adj
import Theorems.hex_d8.hex_fb.Thm_PI_TermsAtPtFiniteW_CellW_intg_dvd
import Theorems.hex_0e.hex_b8.Thm_PI_TermsAtPtFiniteW_CellW_intg_fromBlocks
import Theorems.hex_c0.hex_32.Thm_PI_TermsAtPtFiniteW_CellW_intg_mul
import Theorems.hex_1d.hex_03.Thm_PI_TermsAtPtFiniteW_CellW_intg_one
import Theorems.hex_21.hex_60.Thm_PI_TermsAtPtFiniteW_CellW_intg_sub
import Theorems.hex_ee.hex_15.Thm_PI_TermsAtPtFiniteW_CellW_intg_submatrix
import Theorems.hex_b4.hex_01.Thm_PI_TermsAtPtFiniteW_CellW_intg_zero
import Theorems.hex_1a.hex_48.Thm_PI_TermsAtPtFiniteW_CellW_up_adj_mul
import Theorems.hex_5f.hex_9f.Thm_PI_TermsAtPtFiniteW_CellW_up_mul
import Theorems.hex_24.hex_a2.Thm_ReciprocityTheory_Gal_exists_den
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
open scoped Classical
open PI PI.TermsAtPtFiniteW PI.TermsAtPtFiniteW.CellW
open NumberField Formalism.MainNotions.S Matrix
variable {E : Type} [Field E] [NumberField E]
namespace PI.TermsAtPtFiniteW.CellW
theorem _root_.solution {s n : ℕ} (t : E) (ht : t ≠ 0) (W' : Matrix (Fin n) (Fin n) E)
    (W : Matrix (Fin (s + n)) (Fin (s + n)) E)
    (hW : W.submatrix finSumFinEquiv finSumFinEquiv = fromBlocks (t • revJ E s) 0 0 W')
    (ih : BDm W') : BDm W := by
  intro d hd
  obtain ⟨mt, hmt, ot, hot⟩ := exists_den t⁻¹
  have hD1 : mt * d ≠ 0 := mul_ne_zero hmt hd
  have hδ : (mt * d) ^ (s - 1) * mt ≠ 0 := mul_ne_zero (pow_ne_zero _ hD1) hmt
  have hd' : d * ((mt * d) ^ (s - 1) * mt) * d ≠ 0 := mul_ne_zero (mul_ne_zero hd hδ) hd
  obtain ⟨D', hD', hih⟩ := ih _ hd'
  refine ⟨d * ((mt * d) ^ (s - 1) * mt) * (mt * d) * D', mul_ne_zero (mul_ne_zero (mul_ne_zero hd hδ) hD1) hD', ?_⟩
  rintro Z hZ ⟨L0, U0, hL0, hU0, hZe⟩

  set P := Z.submatrix (Fin.castAdd n) (Fin.castAdd n) with hPdef
  set Q := Z.submatrix (Fin.castAdd n) (Fin.natAdd s) with hQdef
  set R := Z.submatrix (Fin.natAdd s) (Fin.castAdd n) with hRdef
  set S := Z.submatrix (Fin.natAdd s) (Fin.natAdd s) with hSdef
  set liftZP_unit := L0.submatrix (Fin.castAdd n) (Fin.castAdd n)
  set lintegral_supP_lt_top₂ := L0.submatrix (Fin.natAdd s) (Fin.castAdd n)
  set lix_inf_of_locP_le := L0.submatrix (Fin.natAdd s) (Fin.natAdd s)
  set U11 := U0.submatrix (Fin.castAdd n) (Fin.castAdd n)
  set U12 := U0.submatrix (Fin.castAdd n) (Fin.natAdd s)
  set U22 := U0.submatrix (Fin.natAdd s) (Fin.natAdd s)
  set W1 := t • revJ E s with hW1
  set W1i := t⁻¹ • revJ E s with hW1i
  have hW1W1i : W1 * W1i = 1 := by
    rw [hW1, hW1i, smul_mul_smul_comm, mul_inv_cancel₀ ht, one_smul, revJ_revJ]
  have hW1iW1 : W1i * W1 = 1 := by
    rw [hW1, hW1i, smul_mul_smul_comm, inv_mul_cancel₀ ht, one_smul, revJ_revJ]
  have key : Z.submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (liftZP_unit * W1 * U11) (liftZP_unit * W1 * U12) (lintegral_supP_lt_top₂ * W1 * U11) (lintegral_supP_lt_top₂ * W1 * U12 + lix_inf_of_locP_le * W' * U22) := by
    rw [hZe, submatrix_equiv_prod, hW, blocks_eq L0, blocks_eq U0, lo_12 hL0, up_21 hU0,
      fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_assoc]
    rfl
  rw [blocks_eq Z, fromBlocks_inj] at key
  obtain ⟨hP0, hQ0, hR0, hS0⟩ := key
  have hP : P = liftZP_unit * W1 * U11 := hP0
  have hQ : Q = liftZP_unit * W1 * U12 := hQ0
  have hR : R = lintegral_supP_lt_top₂ * W1 * U11 := hR0
  have hS : S = lintegral_supP_lt_top₂ * W1 * U12 + lix_inf_of_locP_le * W' * U22 := hS0

  set U1 := W1i * P with hU1def
  have hU1 : IsUpUni U1 := by
    have : U1 = (revJ E s * liftZP_unit * revJ E s) * U11 := by
      rw [hU1def, hP, hW1i, hW1]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ht, mul_inv_cancel₀ ht, one_smul,
        Matrix.mul_assoc]
    rw [this]
    exact up_mul (revJ_conj_up (lo_11 hL0)) (up_11 hU0)
  have hWU1 : W1 * U1 = P := by rw [hU1def, ← Matrix.mul_assoc, hW1W1i, Matrix.one_mul]
  set Pinv := U1.adjugate * W1i with hPinvdef
  have hPinvP : Pinv * P = 1 := by
    rw [hPinvdef, ← hWU1, Matrix.mul_assoc, ← Matrix.mul_assoc W1i, hW1iW1, Matrix.one_mul, up_adj_mul hU1]
  have hPPinv : P * Pinv = 1 := mul_eq_one_comm.mp hPinvP
  have hX : (W1 * U11 * Pinv) * liftZP_unit = 1 := by
    apply mul_eq_one_comm.mp
    rw [show liftZP_unit * (W1 * U11 * Pinv) = P * Pinv by rw [hP]; simp only [Matrix.mul_assoc], hPPinv]
  have hRPQ : R * Pinv * Q = lintegral_supP_lt_top₂ * W1 * U12 := by
    rw [hR, hQ]
    calc lintegral_supP_lt_top₂ * W1 * U11 * Pinv * (liftZP_unit * W1 * U12) = lintegral_supP_lt_top₂ * ((W1 * U11 * Pinv) * liftZP_unit) * W1 * U12 := by
          simp only [Matrix.mul_assoc]
      _ = lintegral_supP_lt_top₂ * W1 * U12 := by rw [hX, Matrix.mul_one]
  have hS' : S - R * Pinv * Q = lix_inf_of_locP_le * W' * U22 := by rw [hRPQ, hS]; abel

  have hPi : Intg d P := intg_submatrix hZ _ _
  have hQi : Intg d Q := intg_submatrix hZ _ _
  have hRi : Intg d R := intg_submatrix hZ _ _
  have hSi : Intg d S := intg_submatrix hZ _ _
  have hW1ii : Intg mt W1i := intg_revJ _ _ _ hot s
  have hU1i : Intg (mt * d) U1 := intg_mul hW1ii hPi
  have hPinvi : Intg ((mt * d) ^ (s - 1) * mt) Pinv := by
    exact intg_mul (intg_adj hU1i) hW1ii
  have hRPi : Intg (d * ((mt * d) ^ (s - 1) * mt)) (R * Pinv) := intg_mul hRi hPinvi
  have hS'i : Intg (d * ((mt * d) ^ (s - 1) * mt) * d) (S - R * Pinv * Q) :=
    intg_sub (intg_dvd hSi ⟨(mt * d) ^ (s - 1) * mt * d, by ring⟩) (intg_mul hRPi hQi)
  obtain ⟨L2, U2, hL2, hU2, hS2, hL2i, hU2i⟩ :=
    hih _ hS'i ⟨lix_inf_of_locP_le, U22, lo_22 hL0, up_22 hU0, hS'⟩

  refine ⟨(fromBlocks 1 0 (R * Pinv) L2).submatrix finSumFinEquiv.symm finSumFinEquiv.symm,
    (fromBlocks U1 (W1i * Q) 0 U2).submatrix finSumFinEquiv.symm finSumFinEquiv.symm,
    lo_of_blocks (lo_one (K := E)) hL2, up_of_blocks hU1 hU2, ?_, ?_, ?_⟩
  · have hZZ : Z = (Z.submatrix finSumFinEquiv finSumFinEquiv).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
      simp
    have hWW : W = (W.submatrix finSumFinEquiv finSumFinEquiv).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
      simp
    rw [hWW, ← submatrix_equiv_prod, hW, fromBlocks_multiply, fromBlocks_multiply, hZZ, blocks_eq Z]
    congr 1
    have hc : ∀ {m : ℕ} (X : Matrix (Fin s) (Fin m) E), W1 * (W1i * X) = X := fun X => by
      rw [← Matrix.mul_assoc, hW1W1i, Matrix.one_mul]
    have h22 := sub_eq_iff_eq_add'.mp hS2
    simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_assoc, hU1def,
      hc] at h22 ⊢
    rw [fromBlocks_inj]
    refine ⟨rfl, rfl, ?_, h22⟩
    rw [hPinvP, Matrix.mul_one]
  · refine intg_submatrix (intg_fromBlocks (intg_one _) (intg_zero _) (intg_dvd hRPi ?_) (intg_dvd hL2i ?_)) _ _
    · exact ⟨(mt * d) * D', by ring⟩
    · exact ⟨d * ((mt * d) ^ (s - 1) * mt) * (mt * d), by ring⟩
  · refine intg_submatrix (intg_fromBlocks (intg_dvd hU1i ?_) (intg_dvd (intg_mul hW1ii hQi) ?_) (intg_zero _)
      (intg_dvd hU2i ?_)) _ _
    · exact ⟨d * ((mt * d) ^ (s - 1) * mt) * D', by ring⟩
    · exact ⟨d * ((mt * d) ^ (s - 1) * mt) * D', by ring⟩
    · exact ⟨d * ((mt * d) ^ (s - 1) * mt) * (mt * d), by ring⟩
end PI.TermsAtPtFiniteW.CellW
