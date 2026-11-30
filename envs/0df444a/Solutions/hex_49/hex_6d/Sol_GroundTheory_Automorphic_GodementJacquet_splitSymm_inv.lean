-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.splitSymm_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:56:41.112326+00:00
-- url     : https://prove2.me/submissions/e988f1c6-0359-40b5-a4b2-93dc4924410c

import Mathlib
import Definitions.hex_27.hex_04.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviConv
import Definitions.hex_44.hex_1c.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlock
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_ce.hex_27.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviPeel
import Theorems.hex_35.hex_dd.Thm_GroundTheory_Automorphic_GodementJacquet_splitSymm_mul
import Theorems.hex_c5.hex_75.Thm_GroundTheory_Automorphic_GodementJacquet_splitSymm_one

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
open Matrix GLnLocal MeasureTheory Measure
open scoped NNReal ENNReal
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ) (H : Type*) [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] (a : ι)
variable {d a}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (g : GL (Fin (d a)) F) (y : ∀ i : {i // i ≠ a}, GL (Fin (d i)) F) :
    (splitSymm d a g y)⁻¹ = splitSymm d a g⁻¹ y⁻¹ := by
  rw [eq_comm, ← mul_eq_one_iff_eq_inv, ← splitSymm_mul, inv_mul_cancel, inv_mul_cancel,
    splitSymm_one]
end GroundTheory.Automorphic.GodementJacquet
