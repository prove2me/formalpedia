-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.peelFst_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:48:51.558488+00:00
-- url     : https://prove2.me/submissions/621d94ca-71dd-46f3-84cf-c394b6aa7003

import Mathlib
import Definitions.hex_27.hex_04.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviConv
import Definitions.hex_44.hex_1c.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlock
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_ce.hex_27.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviPeel
import Theorems.hex_db.hex_43.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_congr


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
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (q : GL (Fin (d a)) F × ((∀ i : {i // i ≠ a}, GL (Fin (d i)) F) × H)) :
    (peelFst d H a).symm q = (splitSymm d a q.1 q.2.1, q.2.2) := by
  apply (peelFst d H a).injective
  rw [ContinuousMulEquiv.apply_symm_apply]
  obtain ⟨g, y, h⟩ := q
  show (g, (y, h)) = (splitSymm d a g y a, ((fun j : {i // i ≠ a} => splitSymm d a g y j), h))
  rw [splitSymm_apply_self]
  congr 2
  funext j
  exact (splitSymm_apply_ne g y j).symm
end GroundTheory.Automorphic.GodementJacquet
