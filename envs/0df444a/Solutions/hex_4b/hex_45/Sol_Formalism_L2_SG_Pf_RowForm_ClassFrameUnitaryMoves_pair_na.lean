-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryMoves.pair_na
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:44:39.021759+00:00
-- url     : https://prove2.me/submissions/6d52e3a7-18d4-4c08-8a61-db544eaa242e

import Mathlib
import Definitions.hex_a5.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO3FrameValTrans
import Definitions.hex_15.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPf
import Definitions.hex_d9.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SpanPreservation
import Definitions.hex_02.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameMoveH
import Theorems.hex_29.hex_f5.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameUnitaryMoves_hJ_adj
import Theorems.hex_f7.hex_81.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameUnitaryMoves_fix_inv
import Theorems.hex_74.hex_d3.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_hJ_sum_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm
open Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryMoves
variable {n r k : ℕ}
variable {ε : Fin n → Bool}
namespace Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryMoves
theorem _root_.solution (e : Fin r → Fin n → ℂ) (z : Fin n → ℂ) (nn a : Formalism.REAL.UJ ε)
    (Q : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (hQ : ∀ b, uMat nn⁻¹ *ᵥ fam e z b = ∑ c, Q c b • fam e z c)
    (ha : ∀ b, uMat a *ᵥ fam e z b = fam e z b) (b : Fin (r + 1)) (y : Fin n → ℂ) :
    hJ ε (fam e z b) (uMat nn *ᵥ (uMat a *ᵥ y)) = ∑ d, star (Q d b) * hJ ε (fam e z d) y := by
  rw [hJ_adj, hJ_adj, hQ, mulVec_sum, PtRepPf.hJ_sum_left]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [mulVec_smul, fix_inv a (ha d), PtRepPf.hJ_smul_left]
end Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryMoves
