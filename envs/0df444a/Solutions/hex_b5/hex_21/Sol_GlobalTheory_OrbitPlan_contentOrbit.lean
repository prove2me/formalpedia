-- Prove2me | solution 1 for GlobalTheory.OrbitPlan.contentOrbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:14:32.693516+00:00
-- url     : https://prove2.me/submissions/f59ee5c9-fc35-450c-a0ef-6b05aa5423cd

import Mathlib
import Definitions.hex_53.hex_8d.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationChoiceHypothesis
import Definitions.hex_00.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_DropLevelsBasic
import Definitions.hex_02.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MulFlowValLe
import Definitions.hex_ab.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ParametersSmallBoundStatement
import Definitions.hex_ba.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LevelsUsedBalancedValueOrbitSumsStatement
import Definitions.hex_c4.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_OrbitSumFiftyOne
import Theorems.hex_c9.hex_f7.Thm_GlobalTheory_OrbitPlan_orbit_sum_fifty_one
import Theorems.hex_62.hex_25.Thm_GlobalTheory_BasicFlow_main
import Theorems.hex_1c.hex_9c.Thm_GlobalTheory_FlowProgramme_main
import Theorems.hex_c2.hex_e4.Thm_GlobalTheory_FlowScaling_main
import Theorems.hex_fe.hex_bf.Thm_GlobalTheory_LevelsOrbits_main
import Theorems.hex_3f.hex_7d.Thm_GlobalTheory_T_levelsUsed_balancedValue_orbitSums


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.FormalSeriesBounds
open GlobalTheory GlobalTheory.OrbitPlan
namespace GlobalTheory.OrbitPlan
theorem _root_.solution : ContentOrbit := by
  intro l d _ hp hl hd he n m k S hn hk hS W Good T θ w th hG hT hw hTW hth hθ
  obtain ⟨p, hok, hb⟩ := orbit_sum_fifty_one l d hp hl hd he n m k S hn hk hS W Good hG
  refine ⟨p, hok, ?_⟩
  have hs := GlobalTheory.FlowScaling.main.2.1 l d (by omega) hd he n T θ w (fun a => (W a : ℝ)) th hT hw hTW
    hth hθ
  obtain ⟨-, h3, -, hthl⟩ := GlobalTheory.T.levelsUsed_balancedValue_orbitSums.1 k l hk (by omega)
  have hi3 : (3 : ℝ) ≤ i0 k l := by exact_mod_cast h3
  have hl1 : (0 : ℝ) < (l : ℝ) - 1 := by
    have : (5 : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  have ht0 : 0 ≤ thl k l := by rw [hthl]; positivity
  have hsum : T * (∑ a, (W a : ℝ)) ≤ ∑ a, w a := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [hTW a]
    have := mul_nonneg (hw a).le (hth a).1
    linarith
  have c0 : 0 ≤ (2 * (i0 k l : ℝ) - 1) * m / ((l : ℝ) - 1) :=
    div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hl1.le
  have e1 := mul_le_mul_of_nonneg_left hsum c0
  have e2 := mul_le_mul_of_nonneg_left hsum (mul_nonneg ht0 (Nat.cast_nonneg n : (0 : ℝ) ≤ n))
  have e3 := mul_le_mul_of_nonneg_left hb hT.le
  have e4 : ∀ x : ℝ, (2 * (i0 k l : ℝ) - 1) * m * x / ((l : ℝ) - 1) =
      (2 * (i0 k l : ℝ) - 1) * m / ((l : ℝ) - 1) * x := fun x => by ring
  rw [e4] at e3 ⊢
  nlinarith
end GlobalTheory.OrbitPlan
