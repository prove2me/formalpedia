-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.chart_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:08:54.6629+00:00
-- url     : https://prove2.me/submissions/317fe757-8e73-427d-a513-1d5ee5e5093a

import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_6f.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDetBottomLeftNeZero
import Theorems.hex_5f.hex_cf.Thm_Formalism_FourierDecayAlt_P_PBI_block_three_top_left
import Theorems.hex_77.hex_5e.Thm_Formalism_FourierDecayAlt_P_PBI_block_three_middle_left
import Theorems.hex_21.hex_68.Thm_Formalism_FourierDecayAlt_P_PBI_block_three_center
import Theorems.hex_bf.hex_31.Thm_Formalism_FourierDecayAlt_P_PBI_block_three_bottom_left
import Theorems.hex_35.hex_10.Thm_Formalism_FourierDecayAlt_P_PBI_block_three_bottom_center
import Theorems.hex_c0.hex_9f.Thm_Formalism_FourierDecayAlt_P_PBI_block_three_bottom_right
import Theorems.hex_09.hex_5f.Thm_Formalism_FourierDecayAlt_P_PBI_skewCoords_skewOf
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_92.hex_ff.Thm_Formalism_FourierDecayAlt_P_Ux2_block3_mul
import Theorems.hex_95.hex_53.Thm_Formalism_FourierDecayAlt_P_Ux3_bigCell_exists
import Theorems.hex_f9.hex_8f.Thm_Formalism_FourierDecayAlt_P_Ux3_block3_mul
import Theorems.hex_7d.hex_eb.Thm_Formalism_FourierDecayAlt_P_Ux3_hpk_herm
import Theorems.hex_18.hex_40.Thm_Formalism_FourierDecayAlt_P_Ux3_hpk_sq
import Theorems.hex_70.hex_71.Thm_Formalism_FourierDecayAlt_P_Ux3_rn_eq
import Theorems.hex_09.hex_ab.Thm_Formalism_FourierDecayAlt_P_Ux3_rn_mul_inv
import Theorems.hex_eb.hex_73.Thm_Formalism_FourierDecayAlt_P_Ux3_uni_inv
import Theorems.hex_f7.hex_9a.Thm_Formalism_FourierDecayAlt_P_Ux3_wMat_conjTranspose
import Theorems.hex_32.hex_6f.Thm_Formalism_FourierDecayAlt_P_Ux3_wMat_det
import Theorems.hex_12.hex_a8.Thm_Formalism_FourierDecayAlt_P_Ux3_wMat_mul_self
import Theorems.hex_36.hex_6d.Thm_Formalism_FourierDecayAlt_P_Ux4_block3_mul
import Theorems.hex_aa.hex_52.Thm_Formalism_FourierDecayAlt_P_Ux4_wMat_conjTranspose
import Theorems.hex_12.hex_ec.Thm_Formalism_FourierDecayAlt_P_Ux4_wMat_mul_self
import Theorems.hex_69.hex_e5.Thm_Formalism_FourierDecayAlt_P_Ux5_wMat_mul_self
import Theorems.hex_5f.hex_c2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_hpk_sq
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.FourierDecayAlt.P.Ux3 Formalism.FourierDecayAlt.P.PBI.Sm
open scoped ComplexConjugate
noncomputable section
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
variable {k j ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.PBI
theorem _root_.solution (g : B.Mat k (j + ρ)) (hg : g ∈ B.GV k (j + ρ)) (hD : DjU k j ρ g ≠ 0) :
    (chZ g).det ≠ 0 ∧ chMu g ∈ B.GV k ρ ∧
      g = (Rn k j ρ (chX g))⁻¹ * mMap k j ρ (chZ g) (chMu g) * Rn k j ρ (chX' g) := by
  obtain ⟨x, x', Z, γ, hZ, hγ, hgeq⟩ := bigCell_exists g hg hD
  suffices hx : chX g = x ∧ chX' g = x' ∧ chZ g = Z ∧ chMu g = γ by
    obtain ⟨h1, h2, h3, h4⟩ := hx
    rw [h1, h2, h3, h4]
    exact ⟨hZ, hγ, hgeq⟩
  have hb : g = blk3
      ((-(G.wMat j * (Matrix.of x.1)ᴴ * Hpk k ρ) * Matrix.of x.1 -
          G.wMat j * (-(1 / 2 : ℂ) • ((Matrix.of x.1)ᴴ * Hpk k ρ * Matrix.of x.1) + skewOf x.2)) * (G.wMat j * Z))
      ((-(G.wMat j * (Matrix.of x.1)ᴴ * Hpk k ρ) * Matrix.of x.1 -
          G.wMat j * (-(1 / 2 : ℂ) • ((Matrix.of x.1)ᴴ * Hpk k ρ * Matrix.of x.1) + skewOf x.2)) * (G.wMat j * Z) *
          -(G.wMat j * (Matrix.of x'.1)ᴴ * Hpk k ρ) + - -(G.wMat j * (Matrix.of x.1)ᴴ * Hpk k ρ) * γ)
      ((-(G.wMat j * (Matrix.of x.1)ᴴ * Hpk k ρ) * Matrix.of x.1 -
          G.wMat j * (-(1 / 2 : ℂ) • ((Matrix.of x.1)ᴴ * Hpk k ρ * Matrix.of x.1) + skewOf x.2)) * (G.wMat j * Z) *
          (G.wMat j * (-(1 / 2 : ℂ) • ((Matrix.of x'.1)ᴴ * Hpk k ρ * Matrix.of x'.1) + skewOf x'.2)) +
        - -(G.wMat j * (Matrix.of x.1)ᴴ * Hpk k ρ) * γ * Matrix.of x'.1 + Zᴴ⁻¹ * G.wMat j)
      (-Matrix.of x.1 * (G.wMat j * Z))
      (-Matrix.of x.1 * (G.wMat j * Z) * -(G.wMat j * (Matrix.of x'.1)ᴴ * Hpk k ρ) + γ)
      (-Matrix.of x.1 * (G.wMat j * Z) *
          (G.wMat j * (-(1 / 2 : ℂ) • ((Matrix.of x'.1)ᴴ * Hpk k ρ * Matrix.of x'.1) + skewOf x'.2)) +
        γ * Matrix.of x'.1)
      (G.wMat j * Z) (G.wMat j * Z * -(G.wMat j * (Matrix.of x'.1)ᴴ * Hpk k ρ))
      (G.wMat j * Z * (G.wMat j * (-(1 / 2 : ℂ) • ((Matrix.of x'.1)ᴴ * Hpk k ρ * Matrix.of x'.1) + skewOf x'.2))) := by
    rw [hgeq, rn_eq, rn_eq, uni_inv]
    unfold mMap
    rw [block3_mul, block3_mul]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  have hu : IsUnit (G.wMat j * Z).det := by
    rw [Matrix.det_mul]; exact (wMat_det j).mul (isUnit_iff_ne_zero.mpr hZ)
  have hWW : G.wMat j * G.wMat j = 1 := wMat_mul_self j
  have hHH : Hpk k ρ * Hpk k ρ = 1 := hpk_sq k ρ
  have i1 : (G.wMat j * Z) * (G.wMat j * Z)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have i2 : (G.wMat j * Z)⁻¹ * (G.wMat j * Z) = 1 := Matrix.nonsing_inv_mul _ hu
  have e31 : bk31 g = G.wMat j * Z := by rw [hb, block_three_bottom_left]
  have eZ : chZ g = Z := by
    unfold chZ; rw [e31, ← Matrix.mul_assoc, hWW, Matrix.one_mul]
  have eC : chC g = Matrix.of x.1 := by
    unfold chC
    rw [e31, hb, block_three_middle_left]
    simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc, i1, Matrix.mul_one]
  have eC' : chC' g = Matrix.of x'.1 := by
    unfold chC'
    rw [e31, hb, block_three_bottom_center, ← Matrix.mul_assoc, i2, Matrix.one_mul]
    simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, wMat_conjTranspose, hpk_herm,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_neg, Matrix.neg_mul, neg_neg, ← Matrix.mul_assoc, hHH,
      Matrix.one_mul]
    rw [Matrix.mul_assoc, hWW, Matrix.mul_one]
  have eS' : chS' g = skewOf x'.2 := by
    unfold chS'
    rw [eC', e31, hb, block_three_bottom_right, ← Matrix.mul_assoc (G.wMat j * Z)⁻¹, i2, Matrix.one_mul, ← Matrix.mul_assoc, hWW,
      Matrix.one_mul]
    module
  have eS : chS g = skewOf x.2 := by
    unfold chS
    rw [eC, e31, hb, block_three_top_left, Matrix.mul_assoc _ (G.wMat j * Z), i1, Matrix.mul_one]
    simp only [sub_sub_cancel_left, Matrix.mul_neg, neg_neg, Matrix.mul_add, ← Matrix.mul_assoc, hWW,
      Matrix.one_mul, Matrix.mul_sub]
    module
  have eX : chX g = x := by
    unfold chX; rw [eC, eS, Equiv.symm_apply_apply, skewCoords_skewOf]
  have eX' : chX' g = x' := by
    unfold chX'; rw [eC', eS', Equiv.symm_apply_apply, skewCoords_skewOf]
  refine ⟨eX, eX', eZ, ?_⟩
  unfold chMu
  rw [eX, eX']
  conv_lhs => rw [hgeq]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, rn_mul_inv, Matrix.one_mul, Matrix.mul_assoc, rn_mul_inv,
    Matrix.mul_one]
  unfold mMap
  rw [block_three_center]
end Formalism.FourierDecayAlt.P.PBI
