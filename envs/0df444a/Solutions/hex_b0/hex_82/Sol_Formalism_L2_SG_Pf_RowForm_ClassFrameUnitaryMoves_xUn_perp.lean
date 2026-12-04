-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryMoves.xUn_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:44:42.936179+00:00
-- url     : https://prove2.me/submissions/b9e8eb5b-b55e-4de0-ace7-223fcd09dba3

import Mathlib
import Definitions.hex_a5.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO3FrameValTrans
import Definitions.hex_15.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPf
import Definitions.hex_d9.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SpanPreservation
import Definitions.hex_02.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameMoveH
import Theorems.hex_29.hex_f5.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameUnitaryMoves_hJ_adj
import Theorems.hex_68.hex_6b.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_fam_cs
import Theorems.hex_62.hex_1b.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_hJ_sum_right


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
theorem _root_.solution (f : Fin (r + 1) → Fin n → ℂ) (e' : Fin r → Fin n → ℂ) (z' : Fin n → ℂ) (g : Formalism.REAL.UJ ε)
    (c : Fin r) : hJ ε (e' c) (uMat g⁻¹ *ᵥ xUn (Zhat ε f (fam e' z') (uMat g)) f) = 0 := by
  have h1 := congrFun₂ (adjugate_mul (Zhat ε f (fam e' z') (uMat g))) (Fin.last r) (Fin.castSucc c)
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_ne (Fin.castSucc_lt_last c).ne', smul_zero] at h1
  rw [hJ_adj, inv_inv]
  unfold xUn
  rw [PtRepPf.hJ_sum_right]
  calc ∑ a, hJ ε (uMat g *ᵥ e' c) (star (adjugate (Zhat ε f (fam e' z') (uMat g)) (Fin.last r) a) • f a)
      = star (∑ a, adjugate (Zhat ε f (fam e' z') (uMat g)) (Fin.last r) a *
          Zhat ε f (fam e' z') (uMat g) a (Fin.castSucc c)) := by
        rw [star_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [PtRepPf.hJ_smul_right, star_mul', ← PtRepPf.hJ_conj, ← PtRepPf.fam_cs e' z' c]
        rfl
    _ = 0 := by rw [h1, star_zero]
end Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryMoves
