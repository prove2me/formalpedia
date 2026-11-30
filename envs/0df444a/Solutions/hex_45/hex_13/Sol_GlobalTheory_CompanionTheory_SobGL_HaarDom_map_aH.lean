-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SobGL.HaarDom.map_aH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:00:46.193131+00:00
-- url     : https://prove2.me/submissions/bcf66762-928e-45b1-a5c0-f00a6454bea3

import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_77.hex_83.Def_GroundTheory_AutomorphicForms_RealGroupsHaar
import Definitions.hex_c4.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarChartIntegralComparison
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.SobGL
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobGL GlobalTheory.CompanionTheory.SobGL.HaarDom
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open scoped GroundTheory.Automorphic ENNReal
namespace GlobalTheory.CompanionTheory.SobGL.HaarDom
theorem _root_.solution (n : ℕ) : Measure.map (aH n) volume = mu0 n := by
  have h1 : Measurable (cmE n) := (cmE n).toContinuousLinearEquiv.continuous.measurable
  have h2 : Measurable (fun x : Mat n => (1 : Mat n) + x) := (continuous_const.add continuous_id).measurable
  have : (aH n : (Idx n → ℝ) → Mat n) = (fun x : Mat n => (1 : Mat n) + x) ∘ (cmE n) := rfl
  rw [this, ← Measure.map_map h2 h1]
  exact map_add_left_eq_self (mu0 n) 1
end GlobalTheory.CompanionTheory.SobGL.HaarDom
