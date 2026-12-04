-- Prove2me | solution 1 for GlobalTheory.LocBasisSnoc.blk_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:20:48.6835+00:00
-- url     : https://prove2.me/submissions/946a1e9c-1e80-44c1-a7f0-3ff43899f464

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_a5.hex_44.Def_Formalism_LocalToGlobal_Columns_TiedValLatG
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_8c.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLocalBasisSnocOfLocalBasis
import Theorems.hex_b1.hex_e9.Thm_GlobalTheory_LocBasisSnoc_blk_mulVec_castSucc
import Theorems.hex_96.hex_b5.Thm_GlobalTheory_LocBasisSnoc_blk_mulVec_last
import Theorems.hex_04.hex_60.Thm_GlobalTheory_LocBasisSnoc_blk_mulVec_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 Matrix
noncomputable section
open GlobalTheory GlobalTheory.LocBasisSnoc
variable {E : Type} [Field E] {n : ℕ}
namespace GlobalTheory.LocBasisSnoc
theorem _root_.solution : blk (1 : Matrix (Fin n) (Fin n) E) 1 = 1 := by
  refine blk_mulVec_ext fun x => ?_
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [blk_mulVec_last, one_mul, Matrix.one_mulVec]
  · rw [blk_mulVec_castSucc, Matrix.one_mulVec, Matrix.one_mulVec]
    rfl
end GlobalTheory.LocBasisSnoc
