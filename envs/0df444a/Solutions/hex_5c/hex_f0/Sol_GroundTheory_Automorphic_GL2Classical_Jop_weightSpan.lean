-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.Jop_weightSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:47:01.988615+00:00
-- url     : https://prove2.me/submissions/f333a7dc-42c2-4eb6-a040-ea414ec7ae7e

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
import Theorems.hex_52.hex_16.Thm_GroundTheory_Automorphic_GL2Classical_Jop_weightPiece
import Theorems.hex_2c.hex_e4.Thm_GroundTheory_Automorphic_GL2Classical_mem_weightSpan_of_mem
import Theorems.hex_2c.hex_c1.Thm_GroundTheory_Automorphic_GL2Classical_weightSpan_map_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ} (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution : ∀ v ∈ weightSpan f, Jop v ∈ weightSpan f := by
  refine weightSpan_map_mem f Jop fun i v hv => ?_
  rw [Jop_weightPiece f hv]
  exact Submodule.smul_mem _ _ (mem_weightSpan_of_mem f hv)
end GroundTheory.Automorphic.GL2Classical
