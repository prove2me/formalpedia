-- Prove2me | solution 1 for PositivityTheory.RgBcC.cfPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:17:32.021683+00:00
-- url     : https://prove2.me/submissions/7e57021d-e253-4858-a178-613178e446aa

import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_ae.hex_d3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_ConjugateTransposeDerivatives_CfSandwich
import Theorems.hex_17.hex_7e.Thm_PositivityTheory_RgBcC_cf_apply
import Theorems.hex_3e.hex_fc.Thm_PositivityTheory_RgBcC_hbExp
import Theorems.hex_2d.hex_54.Thm_PositivityTheory_RgBcC_Cxa_hbM_eq
import Theorems.hex_9a.hex_82.Thm_PositivityTheory_RgBcC_Cxa_hb_herm
import Theorems.hex_26.hex_77.Thm_PositivityTheory_RgBcC_Cxa_trace_re_of_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
namespace PositivityTheory.RgBcC.Cxa
end PositivityTheory.RgBcC.Cxa
section
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat hb)
open Cxa
private theorem cf_eq_trace_mul_hbM_of_isHermitian {n : ℕ} (H : Mat n) (hH : H.IsHermitian) (m : Md n) :
    cf n H m = (H * hbM m).trace := by
  rw [cf_apply]
  exact trace_re_of_herm hH (by rw [hbM_eq]; exact hb_herm _)
end PositivityTheory.RgBcC
end
end

set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat hb)
open Cxa
namespace PositivityTheory.RgBcC
theorem _root_.solution : CfPair := by
  intro n H H' hH hH'
  conv_rhs => rw [hbExp n H' hH']
  rw [Matrix.mul_sum, trace_sum]
  simp_rw [mul_smul_comm, trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [cf_eq_trace_mul_hbM_of_isHermitian H hH m, mul_comm]
end PositivityTheory.RgBcC
