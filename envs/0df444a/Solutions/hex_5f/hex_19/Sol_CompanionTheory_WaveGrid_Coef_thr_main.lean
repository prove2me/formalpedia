-- Prove2me | solution 1 for CompanionTheory.WaveGrid.Coef.thr_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:52:23.379452+00:00
-- url     : https://prove2.me/submissions/35b5fb1e-40ec-4331-a363-bedab4ceadd2

import Definitions.hex_31.hex_9e.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_Assemble
import Definitions.hex_1f.hex_05.Def_CompanionTheory_AutomorphicTheory_BesselSmoothness_BesselSmoothOf
import Definitions.hex_86.hex_bf.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_EqShift
import Definitions.hex_69.hex_76.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_CoefFacts
import Theorems.hex_f5.hex_ff.Thm_CompanionTheory_WaveGrid_Coef_thrX_nonneg
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.Coef
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP PI.UpqRep CompanionTheory.LimBd.Main
open scoped InnerProductSpace
namespace CompanionTheory.WaveGrid.Coef
theorem _root_.solution {c C A : ℝ} (k r : ℕ) (hc : c ≤ C) (h : C * thrX k r ≤ A) :
    c * ((r : ℝ) + 1) ^ 4 * (((3 * (r + 1) : ℕ) : ℝ) * (2 * (r : ℝ) + k + 1) ^ 2 + (2 * (r : ℝ) + k + 1) ^ 3) ≤ A := by
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_right hc (thrX_nonneg k r)).trans h
end CompanionTheory.WaveGrid.Coef
