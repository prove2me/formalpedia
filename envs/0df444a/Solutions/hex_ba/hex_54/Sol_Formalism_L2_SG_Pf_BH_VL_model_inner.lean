-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BH.VL.model_inner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:23:13.226777+00:00
-- url     : https://prove2.me/submissions/c646604b-57e7-4e55-bf79-d3e148c571cf

import Mathlib
import Definitions.hex_9a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHModel
import Definitions.hex_a9.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHDim
import Definitions.hex_17.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHVolLim
import Theorems.hex_aa.hex_e4.Thm_Formalism_L2_SG_Pf_BH_VL_z_int
import Theorems.hex_0d.hex_b6.Thm_P2M_Formalism_L2_SG_Pf_BH_VL_enn_sq__5ed2918588f8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH Formalism.L2.SG.Pf.BH.VL
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.BH.VL
theorem _root_.solution (E1 E2 : Type) [NormedAddCommGroup E1] [InnerProductSpace ℝ E1] [FiniteDimensional ℝ E1]
    [MeasurableSpace E1] [BorelSpace E1] [NormedAddCommGroup E2] [InnerProductSpace ℝ E2] [FiniteDimensional ℝ E2]
    [MeasurableSpace E2] [BorelSpace E2] (B : ℝ) (hB : 0 ≤ B) {s : ℝ} (hs : 0 < s) :
    ∫⁻ y1 : E1, ∫⁻ y2 : E2, ∫⁻ y3 : E1,
      (if (‖y1‖₊ : ℝ≥0∞) ^ 2 + ENNReal.ofReal B + (‖y2‖₊ : ℝ≥0∞) ^ 2 + (‖y3‖₊ : ℝ≥0∞) ^ 2 <
          ENNReal.ofReal (s ^ 2) then (1 : ℝ≥0∞) else 0) =
      ∫⁻ y1 : E1, ∫⁻ y3 : E1, volume (Metric.ball (0 : E2) (Real.sqrt (s ^ 2 - (‖y1‖ ^ 2 + B) - ‖y3‖ ^ 2))) := by
  refine lintegral_congr fun y1 => ?_
  have hmeas : Measurable fun p : E2 × E1 =>
      (if (‖y1‖₊ : ℝ≥0∞) ^ 2 + ENNReal.ofReal B + (‖p.1‖₊ : ℝ≥0∞) ^ 2 + (‖p.2‖₊ : ℝ≥0∞) ^ 2 <
          ENNReal.ofReal (s ^ 2) then (1 : ℝ≥0∞) else 0) := by
    refine Measurable.ite (measurableSet_lt ?_ measurable_const) measurable_const measurable_const
    fun_prop
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  refine lintegral_congr fun y3 => ?_
  have e : ∀ y2 : E2, (if (‖y1‖₊ : ℝ≥0∞) ^ 2 + ENNReal.ofReal B + (‖y2‖₊ : ℝ≥0∞) ^ 2 + (‖y3‖₊ : ℝ≥0∞) ^ 2 <
      ENNReal.ofReal (s ^ 2) then (1 : ℝ≥0∞) else 0) =
      (if ENNReal.ofReal (‖y1‖ ^ 2 + B) + (‖y2‖₊ : ℝ≥0∞) ^ 2 + ENNReal.ofReal (‖y3‖ ^ 2) <
      ENNReal.ofReal (s ^ 2) then (1 : ℝ≥0∞) else 0) := by
    intro y2
    rw [enn_sq' y1, enn_sq' y3, ← ENNReal.ofReal_add (by positivity) hB]
  simp_rw [e]
  exact z_int volume hs (by positivity) (by positivity)
end Formalism.L2.SG.Pf.BH.VL
