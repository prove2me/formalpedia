-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.blockOrd_blockUnif_pow_inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:49:01.333745+00:00
-- url     : https://prove2.me/submissions/b3f0c397-bad5-41cd-af09-4084fb0d75c5

import Mathlib
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Definitions.hex_80.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaConv
import Theorems.hex_77.hex_58.Thm_GroundTheory_Automorphic_GodementJacquet_blockOrd_blockUnif
import Theorems.hex_35.hex_2d.Thm_GroundTheory_Automorphic_GodementJacquet_blockOrd_inv
import Theorems.hex_21.hex_43.Thm_GroundTheory_Automorphic_GodementJacquet_blockOrd_mul
import Theorems.hex_32.hex_96.Thm_GroundTheory_Automorphic_GodementJacquet_blockOrd_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
  [MeasurableSpace (levi F n β)] [BorelSpace (levi F n β)]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (b b' : Set.range β) (j : ℕ) (m : levi F n β) :
    blockOrd F b' ((blockUnif F b ^ j)⁻¹ * m) =
      blockOrd F b' m - if b' = b then (j : ℤ) * blockSize β b else 0 := by
  rw [blockOrd_mul, blockOrd_inv, blockOrd_pow, blockOrd_blockUnif]
  split_ifs <;> ring
end GroundTheory.Automorphic.GodementJacquet
