-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLC.om_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:09:00.086845+00:00
-- url     : https://prove2.me/submissions/d7bd6408-6bd4-42a4-8bd5-0ed4a7648f76

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_f1.hex_5f.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_BlockMinorAbsoluteOfExplicit
import Definitions.hex_f0.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HomogeneityNaturalDegree
import Definitions.hex_3f.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WCellMemOmPlus
import Definitions.hex_f0.hex_bf.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_BFCell
import Definitions.hex_54.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OmpCofLPd
import Definitions.hex_a5.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvMulVecOfFixedVector
import Theorems.hex_ce.hex_98.Thm_Formalism_FourierDecayAlt_P_TLC_om_herm_smul
import Theorems.hex_d0.hex_a8.Thm_Formalism_FourierDecayAlt_P_TLC_om_inv_eq
import Theorems.hex_f3.hex_c3.Thm_Formalism_FourierDecayAlt_P_TLC_om_prod_erase
import Theorems.hex_ca.hex_56.Thm_Formalism_FourierDecayAlt_P_TLC_inv_mulVec_of_fixed_vector
import Theorems.hex_fc.hex_f6.Thm_Formalism_FourierDecayAlt_P5_Rad_wCell_last_eq
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_e0.hex_45.Thm_Formalism_FourierDecayAlt_P_BigCellHermitian_bigCell_mulVec_jV
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_ff.hex_f1.Thm_Formalism_FourierDecayAlt_P_Qx4_uh_mul
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_77.hex_43.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_jV_wbPart
import Theorems.hex_a2.hex_57.Thm_Formalism_FourierDecayAlt_Q_LieAlgebraWeightVectors_glev_inWb
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh
import Theorems.hex_b2.hex_33.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_mul
import Theorems.hex_c6.hex_7d.Thm_Formalism_QuantumDeterminants_big_cell_coordinate_holds
import Theorems.hex_dd.hex_f3.Thm_Formalism_QuantumDeterminants_big_cell_mem_holds
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLC
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TL
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.TLC
theorem _root_.solution {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] (Bs : B.RealPlaceData k r Wp Wq) {B0 : Fin k → Fin (2 * r + k + 1) → ℂ}
    (x : (Fin r → ℂ) × Q.Mx k r) (hx : x ∈ Q.DomR k r Bs.z Bs.z') (j : Fin k) :
    omC Bs B0 (Q.wCell k r (Fin.last r) x.1 * x.2) j = conj (∏ a, x.1 a) * herm (Hpk k r) (x.2⁻¹ *ᵥ Bs.z) (B0 j) := by
  obtain ⟨hc, hM, -⟩ := hx
  have hWU : bigCell k r x.1 1 ∈ UH (Hpk k r) := Formalism.QuantumDeterminants.big_cell_mem_holds k r x.1 1 hc (by simp)
  have hgU : bigCell k r x.1 1 * x.2 ∈ UH (Hpk k r) := Formalism.QuantumDeterminants.WeylGroupFacts.uh_mul hWU hM.1
  have hfix : ∀ b, (bigCell k r x.1 1 * x.2) *ᵥ fvec k r Bs.z' b =
      bigCell k r x.1 1 *ᵥ fvec k r (x.2 *ᵥ Bs.z') b := by
    intro b
    rw [← Matrix.mulVec_mulVec]
    congr 1
    unfold fvec
    split_ifs with hb
    · exact (hM.2 ⟨b.val, hb⟩ (by simp only [Fin.val_last]; exact hb)).1
    · rfl
  have hZ : Zhat k r Bs.z Bs.z' (bigCell k r x.1 1 * x.2) = Zhat k r Bs.z (x.2 *ᵥ Bs.z') (bigCell k r x.1 1) := by
    ext a b
    simp only [Zhat, hfix]
  have hMz' := (Formalism.FourierDecayAlt.Q.LieAlgebraWeightVectors.glev_inWb hM Bs.z'_mem).1
  rw [Formalism.QuantumDeterminants.big_cell_coordinate_holds k r _ _ x.1 1 Bs.z_mem hMz'] at hZ
  have hcof : D.cofL Bs (bigCell k r x.1 1 * x.2) = conj (∏ a, x.1 a) • Bs.z := by
    unfold D.cofL
    rw [hZ, Matrix.adjugate_diagonal, Finset.sum_eq_single (Fin.last r)]
    · rw [Matrix.diagonal_apply_eq, om_prod_erase]
      congr 1
      simp [fvec]
    · intro b _ hb
      rw [Matrix.diagonal_apply_ne _ (Ne.symm hb), map_zero, zero_smul]
    · simp
  have hWz : bigCell k r x.1 1 *ᵥ Bs.z = Bs.z := by
    rw [← Formalism.FourierDecayAlt.P.TwoByOneBlock.jV_wbPart Bs.z_mem, Formalism.FourierDecayAlt.P.BigCellHermitian.bigCell_mulVec_jV, Matrix.one_mulVec]
  rw [Formalism.FourierDecayAlt.P5.Rad.wCell_last_eq]
  show herm (Hpk k r) ((Hpk k r * (bigCell k r x.1 1 * x.2)ᴴ * Hpk k r) *ᵥ
    D.cofL Bs (bigCell k r x.1 1 * x.2)) (B0 j) = _
  rw [om_inv_eq hgU, hcof, Matrix.mulVec_smul, om_herm_smul,
    inv_mulVec_of_fixed_vector _ _ _ (Formalism.QuantumDeterminants.WeylGroupFacts.isUnit_of_uh hM.1) (Formalism.QuantumDeterminants.WeylGroupFacts.isUnit_of_uh hgU) hWz]
end Formalism.FourierDecayAlt.P.TLC
