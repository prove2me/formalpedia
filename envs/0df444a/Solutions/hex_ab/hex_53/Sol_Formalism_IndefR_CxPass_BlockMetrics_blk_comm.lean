-- Prove2me | solution 1 for Formalism.IndefR.CxPass.BlockMetrics.blk_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:59:36.624153+00:00
-- url     : https://prove2.me/submissions/f3cda8f9-8957-41d7-9601-5d5ff26ec19d

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet
import Theorems.hex_0b.hex_2f.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_goodBot
import Theorems.hex_56.hex_82.Thm_Formalism_L2_DIV_BlockDat_gaMat_single
import Theorems.hex_d2.hex_b9.Thm_Formalism_L2_DIV_group_action_matrix_hom
import Theorems.hex_45.hex_3c.Thm_Formalism_L2_DIV_idemOf_central


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass Formalism.IndefR.CxPass.BlockMetrics
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
namespace Formalism.IndefR.CxPass.BlockMetrics
theorem _root_.solution (B : BlockDat K G Pl0) (X : Finset (G → K)) (hX : ∀ χ ∈ X, IsAbsIrrChar χ) (t : G) :
    B.S.gaMat B.r (goodAt X ⊥ 1) * B.S.actMat B.r t = B.S.actMat B.r t * B.S.gaMat B.r (goodAt X ⊥ 1) := by
  rw [← B.gaMat_single t, ← (group_action_matrix_hom K B.S G B.r).2, ← (group_action_matrix_hom K B.S G B.r).2, blk_goodBot,
    idemOf_central X hX]
end Formalism.IndefR.CxPass.BlockMetrics
