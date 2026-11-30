-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_round_889cb7019308
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:00:38.47114+00:00
-- url     : https://prove2.me/submissions/3b2f48c8-6b22-47cd-96e2-c11fc2016440

import Mathlib
import Definitions.hex_23.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsLocalShell
import Definitions.hex_eb.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShellPolar
import Definitions.hex_77.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PLocalShell
import Theorems.hex_62.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_MulTower_Raises_pow_f43fcada5b6c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology
noncomputable section
namespace GroundTheory.Heights₂.Heights.EffectiveHS
theorem _root_.solution (hP : ShellPolar.Statement) {D : ℕ} (hD : 1 ≤ D) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) :
    ∫⁻ u : Fin D → ℂ, (Icc a b).indicator (fun x => ENNReal.ofReal ((x ^ D)⁻¹)) (localShellSq u) =
      ENNReal.ofReal (Real.pi ^ D / ((D - 1).factorial : ℝ) * Real.log (b / a)) := by
  have hc : Continuous (fun u : Fin D → ℂ => localShellSq u) :=
    continuous_finsetSum _ fun i _ => (continuous_norm.comp (continuous_apply i)).pow 2
  have hmeas : MeasurableSet ((fun u : Fin D → ℂ => localShellSq u) ⁻¹' Icc a b) :=
    measurableSet_Icc.preimage hc.measurable
  rw [← hP D hD a b ha hab, ← lintegral_indicator (show MeasurableSet
    {w : Fin D → ℂ | a ≤ ∑ i, ‖w i‖ ^ 2 ∧ ∑ i, ‖w i‖ ^ 2 ≤ b} from hmeas)]
  exact lintegral_congr fun u => by
    simp only [Set.indicator_apply, localShellSq, Set.mem_Icc, Set.mem_ofPred_eq]
end GroundTheory.Heights₂.Heights.EffectiveHS
