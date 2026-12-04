-- Prove2me | solution 1 for Formalism.L2.SG.FixedDecomposition.Phi_zpow_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:16:11.627505+00:00
-- url     : https://prove2.me/submissions/dda42243-a5ac-49c3-862a-b0c936277ff6

import Mathlib
import Definitions.hex_66.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SchurNFCOf
import Definitions.hex_ad.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NinfConjIff
import Definitions.hex_42.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KppOffCOfSteps
import Definitions.hex_a0.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HaarRelevantTerms
import Definitions.hex_c5.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ShiftCore
import Definitions.hex_c5.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FixedDecomposition
import Theorems.hex_a6.hex_ec.Thm_Formalism_L2_SG_FixedDecomposition_Phi_mul
import Theorems.hex_1e.hex_00.Thm_Formalism_L2_SG_FixedDecomposition_Phi_inv
import Theorems.hex_18.hex_84.Thm_Formalism_L2_SG_FixedDecomposition_Phi_one
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.Pf.UkEmb
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.FixedDecomposition
open PI.SchurPlaces PI.SchurPlaces.Geo Formalism.L2.SG.KappaOffDiagonal Formalism.L2.SG.TermOp.Vanish
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {n k : ℕ} {ι : Type} [Fintype ι] (ε : ι → Fin n → Bool) (wt : ι → Fin k → Fin n → ℂ)
  (hon : ∀ v a b, hJ (ε v) (wt v a) (wt v b) = if a = b then 1 else 0)
namespace Formalism.L2.SG.FixedDecomposition
theorem _root_.solution (M : UPi ι k) (m : ℤ) : (Phi ε wt hon M) ^ m ∈ Set.range (Phi ε wt hon) := by
  induction m using Int.induction_on with
  | zero => rw [zpow_zero, ← Phi_one ε wt hon]; exact ⟨_, rfl⟩
  | succ m ih =>
    obtain ⟨N, hN⟩ := ih
    rw [_root_.zpow_add_one, ← hN, Phi_mul]; exact ⟨_, rfl⟩
  | pred m ih =>
    obtain ⟨N, hN⟩ := ih
    rw [_root_.zpow_sub_one, ← hN, Phi_inv, Phi_mul]; exact ⟨_, rfl⟩
end Formalism.L2.SG.FixedDecomposition
