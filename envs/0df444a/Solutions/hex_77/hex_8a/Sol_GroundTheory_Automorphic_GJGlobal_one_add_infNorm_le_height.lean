-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.one_add_infNorm_le_height
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:58:37.427487+00:00
-- url     : https://prove2.me/submissions/8f26dec3-836e-4fcf-9c71-b8813db5b2a3

import Mathlib
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
import Definitions.hex_5a.hex_3a.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeBounds
import Theorems.hex_f4.hex_04.Thm_GroundTheory_Automorphic_GJGlobal_infNorm_le_height
import Theorems.hex_25.hex_2c.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_height


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution (g : AdelicGLn.AdelicGL K n) :
    1 + infNorm (g : Matrix (Fin n) (Fin n) 𝔸[K]) ≤
      (1 + n * n * Fintype.card (InfinitePlace K) : ℝ) * AutomorphicForm.height g := by
  have h1 := infNorm_le_height g
  have h2 := AutomorphicForm.one_le_height g
  nlinarith [show (0 : ℝ) ≤ n * n * Fintype.card (InfinitePlace K) by positivity]
end GroundTheory.Automorphic.GJGlobal
