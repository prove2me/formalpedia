-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.lossV_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:56:48.792277+00:00
-- url     : https://prove2.me/submissions/afe3177c-a343-4bf1-94b2-3742539d9829

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_3e.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_AbsPointwiseMonoConstant
import Theorems.hex_ab.hex_a8.Thm_Formalism_MainNotions_BridgeLemma_one_le_max_inv
import Theorems.hex_89.hex_1a.Thm_Formalism_MainNotions_BridgeLemma_list_prod_map_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Bridge
variable {k r : ℕ} (b : ℝ) (m : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (γ : MatKR k r) (p : Point ℂ (r + 1))
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (hb : 1 ≤ b) {C C₂ : ℝ} (h : C ≤ C₂) (hG : 0 < Gf k r z z' γ)
    (hD : ∀ l ∈ ptBlockEnds p, DminN z z' γ l ≠ 0) : lossV b C m z z' γ p ≤ lossV b C₂ m z z' γ p := by
  unfold lossV
  have hb0 : 0 < b := by linarith
  have h1 : b ^ (C * (m : ℝ) ^ 4) ≤ b ^ (C₂ * (m : ℝ) ^ 4) :=
    Real.rpow_le_rpow_of_exponent_le hb (mul_le_mul_of_nonneg_right h (by positivity))
  have h2 : (max (Gf k r z z' γ) (Gf k r z z' γ)⁻¹) ^ (C * (m : ℝ) ^ 2) ≤
      (max (Gf k r z z' γ) (Gf k r z z' γ)⁻¹) ^ (C₂ * (m : ℝ) ^ 2) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_max_inv hG) (mul_le_mul_of_nonneg_right h (by positivity))
  have h3 := list_prod_map_le (ptBlockEnds p)
    (fun l => (max ‖DminN z z' γ l‖ ‖DminN z z' γ l‖⁻¹) ^ (C * (m : ℝ)))
    (fun l => (max ‖DminN z z' γ l‖ ‖DminN z z' γ l‖⁻¹) ^ (C₂ * (m : ℝ)))
    (fun l hl => ⟨Real.rpow_nonneg (le_trans zero_le_one (one_le_max_inv (norm_pos_iff.2 (hD l hl)))) _,
      Real.rpow_le_rpow_of_exponent_le (one_le_max_inv (norm_pos_iff.2 (hD l hl)))
        (mul_le_mul_of_nonneg_right h (by positivity))⟩)
  have hG1 : 0 ≤ max (Gf k r z z' γ) (Gf k r z z' γ)⁻¹ := le_trans zero_le_one (one_le_max_inv hG)
  exact mul_le_mul (mul_le_mul h1 h2 (Real.rpow_nonneg hG1 _) (Real.rpow_nonneg hb0.le _)) h3.2 h3.1
    (mul_nonneg (Real.rpow_nonneg hb0.le _) (Real.rpow_nonneg hG1 _))
end Formalism.MainNotions.BridgeLemma
