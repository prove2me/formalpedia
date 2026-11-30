-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.be_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:23:59.359546+00:00
-- url     : https://prove2.me/submissions/0f16a728-1af8-4e7d-8af3-1d28d72858a0

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_bc.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSchurW
import Definitions.hex_e4.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HpkMulVecMulVec
import Theorems.hex_9e.hex_ff.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gv_mul_inv
import Theorems.hex_ae.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gv_mul
import Theorems.hex_29.hex_58.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gN_mul_le
import Theorems.hex_6d.hex_b7.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gN_nonneg
import Theorems.hex_a9.hex_40.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gN_inv_le
import Theorems.hex_c3.hex_e5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gN_pos
import Theorems.hex_d7.hex_62.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_KH_pos
import Theorems.hex_e5.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_rpow_neg_le
import Theorems.hex_02.hex_4d.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_uw_gv
import Theorems.hex_4e.hex_14.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_n_gv
import Theorems.hex_ab.hex_bd.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_uw_inv_mem
import Theorems.hex_3c.hex_03.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_sig_mul
import Theorems.hex_b3.hex_63.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_C_nonneg
import Theorems.hex_20.hex_0d.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_psi_norm
import Theorems.hex_22.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_pi_norm_le
import Theorems.hex_79.hex_94.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_ae_UN
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ComplexConjugate
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
theorem _root_.solution (D : RealPlaceData k r Wp Wp) (X : SigData k r) {v : X.Hs} {b Cp : ℝ} (hb0 : 0 ≤ b)
    (hCp : ∀ x ∈ GV k r, ‖mc X X.w v x‖ ≤ Cp * gN x ^ (-b))
    (hS : Integrable (fun p : Mt k r × Mt k r => gN (Matrix.of p.2 * Matrix.of p.1) ^ (-b)) (D.μW.prod D.μN)) :
    ∃ C : ℝ, ∀ y ∈ GV k r, ‖beOp D X (X.σ y X.w) v‖ ≤ C * gN y ^ b := by
  have hCp0 : 0 ≤ Cp := C_nonneg (f := mc X X.w v) hCp
  refine ⟨Cp * KH k r ^ b * ∫ p, gN (Matrix.of p.2 * Matrix.of p.1) ^ (-b) ∂(D.μW.prod D.μN),
    fun y hy => ?_⟩
  have bound : ∀ᵐ p ∂(D.μW.prod D.μN), ‖beInt D X (X.σ y X.w) v p‖ ≤
      (Cp * (KH k r * gN y) ^ b) * gN (Matrix.of p.2 * Matrix.of p.1) ^ (-b) := by
    filter_upwards [ae_UN D] with p hp
    obtain ⟨hp1, hp2⟩ := hp
    have hW : Matrix.of p.1 ∈ GV k r := uw_gv hp1
    have hN : Matrix.of p.2 ∈ GV k r := n_gv hp2
    have hnw : Matrix.of p.2 * Matrix.of p.1 ∈ GV k r := gv_mul hN hW
    have hnwy : Matrix.of p.2 * Matrix.of p.1 * y ∈ GV k r := gv_mul hnw hy
    have hmc : mc X (X.σ y X.w) v (Matrix.of p.2 * Matrix.of p.1) =
        mc X X.w v (Matrix.of p.2 * Matrix.of p.1 * y) := by
      unfold mc
      rw [sig_mul X hnw hy, ContinuousLinearMap.comp_apply]
    have hpos : 0 < gN (Matrix.of p.2 * Matrix.of p.1) := gN_pos hnw
    have hle : gN (Matrix.of p.2 * Matrix.of p.1) ≤
        (KH k r * gN y) * gN (Matrix.of p.2 * Matrix.of p.1 * y) := by
      have h1 := gN_mul_le (Matrix.of p.2 * Matrix.of p.1 * y) y⁻¹
      rw [Matrix.mul_assoc _ y, gv_mul_inv hy, Matrix.mul_one] at h1
      have h2 : gN y⁻¹ ≤ KH k r * gN y := gN_inv_le hy
      calc gN (Matrix.of p.2 * Matrix.of p.1)
          ≤ gN (Matrix.of p.2 * Matrix.of p.1 * y) * gN y⁻¹ := h1
        _ ≤ gN (Matrix.of p.2 * Matrix.of p.1 * y) * (KH k r * gN y) :=
            mul_le_mul_of_nonneg_left h2 (gN_nonneg _)
        _ = (KH k r * gN y) * gN (Matrix.of p.2 * Matrix.of p.1 * y) := mul_comm _ _
    have key := rpow_neg_le hpos (mul_pos KH_pos (gN_pos hy)) hb0 hle
    have hpi : ‖D.π (Matrix.of p.1)⁻¹‖ ≤ 1 := pi_norm_le D (uw_inv_mem hp1)
    unfold beInt
    rw [norm_smul, norm_mul, norm_star, psi_norm, mul_one, hmc]
    calc ‖mc X X.w v (Matrix.of p.2 * Matrix.of p.1 * y)‖ * ‖D.π (Matrix.of p.1)⁻¹‖
        ≤ ‖mc X X.w v (Matrix.of p.2 * Matrix.of p.1 * y)‖ * 1 :=
          mul_le_mul_of_nonneg_left hpi (norm_nonneg _)
      _ ≤ Cp * gN (Matrix.of p.2 * Matrix.of p.1 * y) ^ (-b) := by
          rw [mul_one]
          exact hCp _ hnwy
      _ ≤ Cp * ((KH k r * gN y) ^ b * gN (Matrix.of p.2 * Matrix.of p.1) ^ (-b)) :=
          mul_le_mul_of_nonneg_left key hCp0
      _ = Cp * (KH k r * gN y) ^ b * gN (Matrix.of p.2 * Matrix.of p.1) ^ (-b) := by ring
  have hint : Integrable (fun p : Mt k r × Mt k r =>
      (Cp * (KH k r * gN y) ^ b) * gN (Matrix.of p.2 * Matrix.of p.1) ^ (-b)) (D.μW.prod D.μN) :=
    hS.const_mul _
  unfold beOp
  calc ‖∫ p, beInt D X (X.σ y X.w) v p ∂(D.μW.prod D.μN)‖
      ≤ ∫ p, (Cp * (KH k r * gN y) ^ b) * gN (Matrix.of p.2 * Matrix.of p.1) ^ (-b)
          ∂(D.μW.prod D.μN) := norm_integral_le_of_norm_le hint bound
    _ = (Cp * (KH k r * gN y) ^ b) *
          ∫ p, gN (Matrix.of p.2 * Matrix.of p.1) ^ (-b) ∂(D.μW.prod D.μN) :=
        integral_const_mul _ _
    _ = Cp * KH k r ^ b * (∫ p, gN (Matrix.of p.2 * Matrix.of p.1) ^ (-b) ∂(D.μW.prod D.μN)) *
          gN y ^ b := by
        rw [Real.mul_rpow KH_pos.le (gN_nonneg y)]
        ring
end ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
