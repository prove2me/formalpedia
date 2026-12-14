-- Prove2me | solution 2 for P2M_GroundTheory_Heights__Theta_continuous_char_comp_b200d50f3320
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:57.758028+00:00
-- url     : https://prove2.me/submissions/e872d392-ea06-4a64-9211-83460531ac7f

import Mathlib
import Definitions.hex_04.hex_6c.Def_GroundTheory_LocalFields_LocalFourier
import Definitions.hex_d7.hex_d1.Def_GroundTheory_AutomorphicForms_MeasuresModulus
import Definitions.hex_94.hex_f8.Def_GroundTheory_HeightsAndTheta_Theta_WeilBox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.LocalField ValuativeRel MeasureTheory Measure Topology Filter Matrix
open scoped WithZero NNReal ENNReal Pointwise
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {ι : Type*} [Fintype ι]
variable [MeasurableSpace F] [BorelSpace F]
variable {ψ : AddChar F Circle}
variable (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
include hψ
theorem solution {g : (ι → F) → F} (hg : Continuous g) :
    Continuous fun x => (ψ (g x) : ℂ) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
