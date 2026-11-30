-- Prove2me | solution 1 for GlobalTheory.Mean4O.BdSec.smoothOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:12:07.192181+00:00
-- url     : https://prove2.me/submissions/48b091db-1356-4546-806e-d4eeaede4e92

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_31.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableOnOfNormLeSumAbsLogAddLogLog
import Definitions.hex_30.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtLogNorm
import Theorems.hex_69.hex_b7.Thm_GlobalTheory_Mean4O_BdSec_contDiffAt_log_norm
import Theorems.hex_fa.hex_78.Thm_GlobalTheory_Mean4O_BdSec_contDiffAt_pot
import Theorems.hex_69.hex_68.Thm_GlobalTheory_Mean4O_BdSec_local_eventuallyEq
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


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
variable {r : X → ℝ}
namespace GlobalTheory.Mean4O.BdSec
theorem _root_.solution (hL : IsPotential A L) (hS : IsSection A L s) (hr : ∀ x, x ∉ bdry s → r x = rW L s x) :
    A.SmoothOn (bdry s)ᶜ r := by
  intro j y hy
  have hm : y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' L.U ((A.chart j).symm y) := ⟨hy.1, L.mem_U _⟩
  exact ((contDiffAt_const.sub (contDiffAt_const.mul ((contDiffAt_log_norm (hS.1 _ j y hm) hy.2).sub
    (contDiffAt_pot hL _ j hm)))).congr_of_eventuallyEq
    (local_eventuallyEq hS hr j hy.1 hy.2)).contDiffWithinAt
end GlobalTheory.Mean4O.BdSec
