-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.GX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:22:25.654856+00:00
-- url     : https://prove2.me/submissions/c8d8a73f-dafb-4f65-92d4-0e171397a670

import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ec.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointStep
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Theorems.hex_7a.hex_dc.Thm_Formalism_FourierDecayAlt_P_PBH_M1
import Theorems.hex_f7.hex_6c.Thm_Formalism_FourierDecayAlt_P_PBH_M2
import Theorems.hex_c9.hex_60.Thm_Formalism_FourierDecayAlt_P_PBH_M3
import Theorems.hex_b8.hex_18.Thm_Formalism_FourierDecayAlt_P_PBH_corner_matrix_zero_size_eq
import Theorems.hex_f4.hex_a1.Thm_Formalism_FourierDecayAlt_P_PBH_mMap_sand
import Theorems.hex_0e.hex_fa.Thm_P2M_Formalism_FourierDecayAlt_P_PBH_embG_inv__e606f481920e
import Theorems.hex_18.hex_d3.Thm_Formalism_FourierDecayAlt_P_PBH_castM_invS
import Theorems.hex_f5.hex_01.Thm_Formalism_FourierDecayAlt_P_PBH_rn_unit
import Theorems.hex_36.hex_8a.Thm_Formalism_FourierDecayAlt_P_PBH_qL_unit
import Theorems.hex_2a.hex_a0.Thm_Formalism_FourierDecayAlt_P_PBH_headH_unit
import Theorems.hex_db.hex_71.Thm_Formalism_FourierDecayAlt_P_PBH_qL_ct
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_d2.hex_a3.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_castM_mul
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
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
variable {k j ρ : ℕ}
open Dx2.Split
namespace Formalism.FourierDecayAlt.P.PBH
theorem _root_.solution (σ : Equiv.Perm (Fin j)) (d : Fin j → ℂ) (hd : ∀ i, d i ≠ 0) (c : ℂ) (hc : c ≠ 0)
    (x x' : U.RC k j (1 + ρ)) (η : U.XiH j 0 σ) (y y' : U.RC k 1 ρ) (γ : B.Mat k ρ) :
    D.castM (hs' k j ρ) (U.gaXi (p := j) (s := 0) k (1 + ρ) σ d ((x, x'), η) (fun a => a.elim0)
        ((U.Rn k 1 ρ y)⁻¹ * U.mMap k 1 ρ (Matrix.of (Z1 c)) γ * U.Rn k 1 ρ y')) =
      U.gaXi (p := j) (s := 1) k ρ σ d ((XC x y, XC x' y'), ((aC x, bC x'), η.2)) (Z1 c) γ := by
  have hH := headH_unit σ d hd η
  simp only [U.gaXi, U.ZjH]
  rw [corner_matrix_zero_size_eq, mMap_sand, ← embG_inv' _ (rn_unit y)]
  have e : (U.Rn k j (1 + ρ) x)⁻¹ * ((U.embG k j (1 + ρ) (U.Rn k 1 ρ y))⁻¹ *
        U.mMap k j (1 + ρ) (U.headH σ d η.2.1 η.2.2) (U.mMap k 1 ρ (Matrix.of (Z1 c)) γ) *
        U.embG k j (1 + ρ) (U.Rn k 1 ρ y')) * U.Rn k j (1 + ρ) x' =
      (U.embG k j (1 + ρ) (U.Rn k 1 ρ y) * U.Rn k j (1 + ρ) x)⁻¹ *
        U.mMap k j (1 + ρ) (U.headH σ d η.2.1 η.2.2) (U.mMap k 1 ρ (Matrix.of (Z1 c)) γ) *
        (U.embG k j (1 + ρ) (U.Rn k 1 ρ y') * U.Rn k j (1 + ρ) x') := by
    rw [Matrix.mul_inv_rev]; simp only [Matrix.mul_assoc]
  show D.castM (hs' k j ρ) ((U.Rn k j (1 + ρ) x)⁻¹ * ((U.embG k j (1 + ρ) (U.Rn k 1 ρ y))⁻¹ *
        U.mMap k j (1 + ρ) (U.headH σ d η.2.1 η.2.2) (U.mMap k 1 ρ (Matrix.of (Z1 c)) γ) *
        U.embG k j (1 + ρ) (U.Rn k 1 ρ y')) * U.Rn k j (1 + ρ) x') = _
  rw [e, castM_mul, castM_mul, castM_invS, M1, M1, M2 _ hH c hc, Matrix.mul_inv_rev]
  have e2 : (U.Rn k (j + 1) ρ (XC x y))⁻¹ * (U.muP k (j + 1) ρ (qL x))⁻¹ *
        U.mMap k (j + 1) ρ (U.blk2 (U.headH σ d η.2.1 η.2.2) 0 0 (Matrix.of (Z1 c))) γ *
        (U.muP k (j + 1) ρ (qL x') * U.Rn k (j + 1) ρ (XC x' y')) =
      (U.Rn k (j + 1) ρ (XC x y))⁻¹ * ((U.muP k (j + 1) ρ (qL x))⁻¹ *
        U.mMap k (j + 1) ρ (U.blk2 (U.headH σ d η.2.1 η.2.2) 0 0 (Matrix.of (Z1 c))) γ *
        U.muP k (j + 1) ρ (qL x')) * U.Rn k (j + 1) ρ (XC x' y') := by
    simp only [Matrix.mul_assoc]
  rw [e2, M3 _ _ _ (qL_unit x) (qL_unit x'), qL_ct]
  rfl
end Formalism.FourierDecayAlt.P.PBH
