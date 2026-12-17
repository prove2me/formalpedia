-- Prove2me | solution 1 for GlobalTheory.MeanOne.slopeMean_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:16:15.433492+00:00
-- url     : https://prove2.me/submissions/eb335d8a-576d-458b-b0b1-4234101dbff8

import Mathlib
import Definitions.hex_ca.hex_04.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadCount
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_a3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeMeanOfInputs
import Definitions.hex_4c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreePrimeRemoval
import Definitions.hex_10.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitFamilyChangeFormula
import Definitions.hex_23.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundFromExactAsymptotic
import Definitions.hex_e5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstantDivisorBound
import Definitions.hex_79.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorAlgebraicStatement
import Definitions.hex_4f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeEqualitySlopeMean
import Theorems.hex_5a.hex_53.Thm_GlobalTheory_MeanOne_change_at
import Theorems.hex_2c.hex_80.Thm_GlobalTheory_MeanOne_tail_at
import Theorems.hex_46.hex_4b.Thm_GlobalTheory_MeanOne_weak_tail_at
import Theorems.hex_44.hex_2a.Thm_GlobalTheory_MeanOne_lower_at
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_dd.hex_f9.Thm_GlobalTheory_Mean4_vol_pos_assembly
import Theorems.hex_a1.hex_4e.Thm_GlobalTheory_T_equal_volume_and_slope_mean
import Theorems.hex_e4.hex_85.Thm_GlobalTheory_T_exact_asymptotic_exists
import Theorems.hex_9a.hex_9a.Thm_GlobalTheory_T_shape_change_of_relabelling
import Theorems.hex_a6.hex_83.Thm_GlobalTheory_T_shape_final_of_shape_change
import Theorems.hex_4d.hex_d6.Thm_GlobalTheory_T_shape_of_antisymmetric_family
import Theorems.hex_6c.hex_7c.Thm_GlobalTheory_T_wall_bound_of_poly_size
import Theorems.hex_4b.hex_a2.Thm_GlobalTheory_T_wall_smallness_of_degrees
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory.CovHt (DeRhamMinusHodgeTateGoodPrimesAt DeRhamHodgeTateDifferenceKilledAt)
noncomputable section
open GlobalTheory GlobalTheory.MeanOne
namespace GlobalTheory.MeanOne
theorem _root_.solution : ∀ r Cf : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : D7) (Y : ShimX D.what₂.Tau), 2 < D.R.f * (Y.N - 1) →
    DeRhamMinusHodgeTateGoodPrimesAt Y → DeRhamHodgeTateDifferenceKilledAt Y → Propor Y → FewBad Y → ∀ (A : SlopeTestRemainingChoices Y) (Φ : ℝ → Fn Y) (hh : Fn Y), Inputs A Φ hh r Cf →
      GlobalTheory.IndefiniteRowSideFullHecke.ComponentMean.VolEq Y ∧ GlobalTheory.IndefiniteRowSideFullHecke.ComponentMean.SlopeMean Y C := by
  intro r Cf
  obtain ⟨C, hC0, hC⟩ := lower_at r Cf (8 * Real.log 4)
  refine ⟨C, hC0, ?_⟩
  intro D Y hf h3 h1t h10 hF A Φ hh hI
  obtain ⟨hLim, hPS, hAg, hPos, hSq, hHt, hDeg, hEq, hAnti, hFl, hRel, hFV, hFB, hTV⟩ := hI
  have hvol : 0 < Y.vol := vol_pos_assembly hDeg
  have hWS := GlobalTheory.T.wall_smallness_of_degrees D _ A hf hPos hSq hHt hDeg
  have hWB := GlobalTheory.T.wall_bound_of_poly_size D _ A Φ hf hPS hAg hWS
  have hT := GlobalTheory.T.shape_of_antisymmetric_family D _ Φ hh hvol hAnti hFl hWB
  have hCc := GlobalTheory.T.shape_change_of_relabelling D _ Φ hh hvol hRel hFl hT
  have hFf := GlobalTheory.T.shape_final_of_shape_change D _ Φ hh hCc
  have hCh := change_at D Y h3 h1t h10 Φ hLim
  have hEx := GlobalTheory.T.exact_asymptotic_exists D _ Φ hh hvol hFf hCh
  have hLow := hC D Y hf h10 (weak_tail_at Y _ (tail_at D Y h10)) hF A Φ hh hDeg hFl hFV hFB hTV hEx
  exact GlobalTheory.T.equal_volume_and_slope_mean D _ A Φ C hf hLim hPS hAg hDeg hEq h10 hLow
end GlobalTheory.MeanOne
