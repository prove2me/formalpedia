-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.norm_apply_fst_le_height
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:30:26.104522+00:00
-- url     : https://prove2.me/submissions/6a97de30-8d93-4aa0-b2f3-288dba7b114b

import Mathlib
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
import Definitions.hex_5a.hex_3a.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeBounds
import Theorems.hex_1a.hex_cf.Thm_GroundTheory_Automorphic_GJGlobal_locHeight_infAt_le_height
import Theorems.hex_1f.hex_f1.Thm_GroundTheory_Automorphic_AutomorphicForm_norm_apply_le_locHeight
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply



set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution (g : AdelicGLn.AdelicGL K n) (i j : Fin n)
    (w : InfinitePlace K) :
    ‖((g : Matrix (Fin n) (Fin n) 𝔸[K]) i j).1 w‖ ≤ AutomorphicForm.height g := by
  rw [← Reduction.infAt_apply]
  exact (AutomorphicForm.norm_apply_le_locHeight _ i j).trans (locHeight_infAt_le_height g w)
end GroundTheory.Automorphic.GJGlobal
