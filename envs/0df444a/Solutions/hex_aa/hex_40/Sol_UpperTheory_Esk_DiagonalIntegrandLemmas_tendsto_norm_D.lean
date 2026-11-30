-- Prove2me | solution 1 for UpperTheory.Esk.DiagonalIntegrandLemmas.tendsto_norm_D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:12:12.93865+00:00
-- url     : https://prove2.me/submissions/9e695498-7dce-45c2-b9ff-48c3e4979d68

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_a3.hex_a7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalIntegrandVanishesProof
import Theorems.hex_6a.hex_33.Thm_UpperTheory_Esk_DiagonalIntegrandLemmas_D_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.DiagonalIntegrandLemmas
namespace UpperTheory.Esk.DiagonalIntegrandLemmas
theorem _root_.solution {A s : ℝ} (hA : A ≠ 0) {l : Filter ℝ} (hl : Tendsto (fun x : ℝ => |x|) l atTop) :
    Tendsto (fun x => ‖D A s x‖) l atTop := by
  refine tendsto_atTop_mono (fun x => ?_) (hl.const_mul_atTop (abs_pos.2 hA))
  have h := Complex.abs_re_le_norm (D A s x)
  rw [D_re, abs_mul] at h
  exact h
end UpperTheory.Esk.DiagonalIntegrandLemmas
