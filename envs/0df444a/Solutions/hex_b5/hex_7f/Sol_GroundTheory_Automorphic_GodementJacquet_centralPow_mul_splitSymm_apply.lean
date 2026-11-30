-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.centralPow_mul_splitSymm_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:54:45.793289+00:00
-- url     : https://prove2.me/submissions/0ca48db2-0270-4fa1-9c9b-aaf1935a1a58

import Mathlib
import Definitions.hex_ce.hex_27.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviPeel
import Definitions.hex_86.hex_1a.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviMulti
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal MeasureTheory Measure Parabolic
open scoped NNReal ENNReal
set_option linter.unusedSectionVars false
universe uF u w
variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {a : ι}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (j : ι → ℤ) (y : ∀ i : {i // i ≠ a}, GL (Fin (d i)) F)
    (k : {i // i ≠ a}) :
    ((fun i => centralUnif F (d i) ^ j i) * splitSymm d a 1 y) k =
      centralUnif F (d k) ^ j k * y k := by
  rw [Pi.mul_apply, splitSymm_apply_ne]
end GroundTheory.Automorphic.GodementJacquet
