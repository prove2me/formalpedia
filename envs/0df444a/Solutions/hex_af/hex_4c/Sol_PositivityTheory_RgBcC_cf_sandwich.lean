-- Prove2me | solution 1 for PositivityTheory.RgBcC.cf_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:17:45.161013+00:00
-- url     : https://prove2.me/submissions/6a3144bc-e201-44f0-b7e0-95fc76cae617

import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_ae.hex_d3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_ConjugateTransposeDerivatives_CfSandwich
import Theorems.hex_17.hex_7e.Thm_PositivityTheory_RgBcC_cf_apply
import Theorems.hex_3e.hex_fc.Thm_PositivityTheory_RgBcC_hbExp
import Theorems.hex_2d.hex_54.Thm_PositivityTheory_RgBcC_Cxa_hbM_eq
import Theorems.hex_9a.hex_82.Thm_PositivityTheory_RgBcC_Cxa_hb_herm
import Theorems.hex_3b.hex_6c.Thm_PositivityTheory_RgBcC_Cxa_herm_sandwich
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
theorem _root_.solution {n : ℕ} (x K : Mat n) (hK : K.IsHermitian) (p : Md n) :
    cf n (x * K * xᴴ) p = ∑ r, cf n K r * cf n (x * hbM r * xᴴ) p := by
  have hM : ∀ r : Md n, (hbM r).IsHermitian := fun r => by rw [hbM_eq]; exact hb_herm _
  rw [cf_eq_trace_mul_hbM_of_isHermitian _ (herm_sandwich x K hK) p]
  conv_lhs => rw [hbExp n K hK]
  rw [Matrix.mul_sum, Finset.sum_mul, Finset.sum_mul, trace_sum]
  simp_rw [mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [cf_eq_trace_mul_hbM_of_isHermitian _ (herm_sandwich x _ (hM r)) p]
end PositivityTheory.RgBcC
