-- Prove2me | solution 1 for PositivityTheory.RgBcC.LfSt.Kchain.KcInv.det_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:54:36.275366+00:00
-- url     : https://prove2.me/submissions/cb0e388c-2cc6-47e3-9507-8f05289b84ec

import Definitions.hex_4a.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_KchainSt
import Definitions.hex_90.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_InvContDiffOn
import Theorems.hex_68.hex_fa.Thm_PositivityTheory_RgBcC_LfSt_Kchain_KcInv_entry_contDiff
import Theorems.hex_1b.hex_9c.Thm_PositivityTheory_RgBcC_LfSt_Kchain_KcInv_det_contDiffOn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff ComplexConjugate ComplexOrder
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt PositivityTheory.RgBcC.LfSt.Kchain PositivityTheory.RgBcC.LfSt.Kchain.KcInv
open PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt PositivityTheory.RgBcC.LfSt.Kchain
open PositivityTheory.RgTw (Mat G th tw hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
namespace PositivityTheory.RgBcC.LfSt.Kchain.KcInv
theorem _root_.solution : ContDiff ℝ ∞ (fun y : Mat n => y.det) := by
  rw [← contDiffOn_univ]
  exact det_contDiffOn fun a b => (entry_contDiff a b).contDiffOn
end PositivityTheory.RgBcC.LfSt.Kchain.KcInv
