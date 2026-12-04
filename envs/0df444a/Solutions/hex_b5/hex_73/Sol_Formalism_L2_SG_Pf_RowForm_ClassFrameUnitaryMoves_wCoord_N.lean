-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryMoves.wCoord_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:53:12.726516+00:00
-- url     : https://prove2.me/submissions/6b8d0353-32a6-4d1a-8256-fbc16c492280

import Mathlib
import Definitions.hex_a5.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO3FrameValTrans
import Definitions.hex_15.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPf
import Definitions.hex_d9.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SpanPreservation
import Definitions.hex_02.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameMoveH
import Theorems.hex_36.hex_41.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameUnitaryMoves_hJ_span_zero
import Theorems.hex_99.hex_09.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_Fr_we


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
variable (F : PtRepPf.Fr ε r k)
namespace Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryMoves
theorem _root_.solution (N : Matrix (Fin n) (Fin n) ℂ) (hN : InN ε F.e F.z N) {x : Fin n → ℂ}
    (hx : ∀ c, hJ ε (F.e c) x = 0) : wCoord ε F.wb (N *ᵥ x) = wCoord ε F.wb x := by
  funext i
  show hJ ε (F.wb i) (N *ᵥ x) = hJ ε (F.wb i) x
  have e1 : N *ᵥ x = x + (N - 1) *ᵥ x := by rw [sub_mulVec, one_mulVec]; abel
  have h0 : hJ ε (F.wb i) ((N - 1) *ᵥ x) = 0 := by
    refine hJ_span_zero (F.wb i) (fun y hy => ?_) (hN.2 x hx)
    obtain ⟨c, -, rfl⟩ := hy
    exact F.we i c
  rw [e1, PtRepPf.hJ_add_right, h0, add_zero]
end Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryMoves
