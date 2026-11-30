-- Prove2me | solution 1 for GlobalTheory.Mean4O.BdSec.continuous_norm_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:47:42.253932+00:00
-- url     : https://prove2.me/submissions/87ee3a3d-0b81-4d45-b410-b59d4faa321e

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_31.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableOnOfNormLeSumAbsLogAddLogLog
import Definitions.hex_30.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtLogNorm
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_f2.hex_01.Thm_ReciprocityTheory_AnForm_P_LeviFormBoundaryTopology_continuousAt_of_holoOn
import Theorems.hex_03.hex_89.Thm_ReciprocityTheory_AnForm_P_LeviFormBoundaryTopology_continuousAt_of_smoothOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Mean4O
open ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Mean4O
open GlobalTheory.Mean4O.BdSec
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X} {L : LocPot X} {s : X → X → ℂ}
namespace GlobalTheory.Mean4O.BdSec
theorem _root_.solution (hL : IsPotential A L) (hS : IsSection A L s) :
    Continuous fun y => ‖s y y‖ * Real.exp (-L.φ y y) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  have hc := continuousAt_of_holoOn A (hS.1 y) (L.mem_U y)
  have hφ := continuousAt_of_smoothOn A (L.isOpen_U y) (hL.1 y) (L.mem_U y)
  refine (hc.norm.mul (Real.continuous_exp.continuousAt.comp hφ.neg)).congr ?_
  filter_upwards [(L.isOpen_U y).mem_nhds (L.mem_U y)] with z hz
  exact hS.2 y z z ⟨hz, L.mem_U z⟩
end GlobalTheory.Mean4O.BdSec
