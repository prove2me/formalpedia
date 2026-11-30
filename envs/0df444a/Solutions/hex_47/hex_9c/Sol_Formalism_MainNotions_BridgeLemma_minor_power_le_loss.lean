-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.minor_power_le_loss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:05:30.927186+00:00
-- url     : https://prove2.me/submissions/f6c760c4-f983-4728-968c-b35e710327e3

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
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Theorems.hex_25.hex_b9.Thm_Formalism_MainNotions_BridgeLemma_one_le_max_self_inv_pos
import Theorems.hex_80.hex_26.Thm_Formalism_MainNotions_BridgeLemma_list_prod_max_inv_rpow_nonneg
import Theorems.hex_e4.hex_70.Thm_Formalism_MainNotions_BridgeLemma_single_factor_le_list_prod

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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Formalism.HermitianLatticeCounting.LatticeSumBounds
open scoped InnerProductSpace
variable {k r : ℕ} (b : ℝ) (m : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (γ : MatKR k r) (p : Point ℂ (r + 1))
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (hb : 1 ≤ b) {C : ℝ} (hC : 0 ≤ C) (hG : 0 < Gf k r z z' γ)
    (hall : ∀ l ∈ ptBlockEnds p, DminN z z' γ l ≠ 0) (l0 : ℕ) (hl0 : l0 ∈ ptBlockEnds p) (N : ℕ)
    (hN : (N : ℝ) ≤ C * (m : ℝ)) : ‖DminN z z' γ l0‖ ^ N ≤ lossV b C m z z' γ p := by
  unfold lossV
  have hpos : ∀ l ∈ ptBlockEnds p, 0 < ‖DminN z z' γ l‖ := fun l hl => norm_pos_iff.2 (hall l hl)
  have h1 : ‖DminN z z' γ l0‖ ^ N ≤ (max ‖DminN z z' γ l0‖ ‖DminN z z' γ l0‖⁻¹) ^ (C * (m : ℝ)) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ (‖DminN z z' γ l0‖⁻¹)) N).trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_max_self_inv_pos (hpos l0 hl0)) hN
  have h2 := single_factor_le_list_prod (ptBlockEnds p) (fun l => ‖DminN z z' γ l‖) hpos (by positivity : 0 ≤ C * (m : ℝ)) l0 hl0
  have h3 : 1 ≤ b ^ (C * (m : ℝ) ^ 4) * (max (Gf k r z z' γ) (Gf k r z z' γ)⁻¹) ^ (C * (m : ℝ) ^ 2) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hb (by positivity))
      (Real.one_le_rpow (one_le_max_self_inv_pos hG) (by positivity))
  refine (h1.trans h2).trans (le_mul_of_one_le_left ?_ h3)
  exact list_prod_max_inv_rpow_nonneg _ (fun l => ‖DminN z z' γ l‖) (fun l => norm_nonneg _) _
end Formalism.MainNotions.BridgeLemma
