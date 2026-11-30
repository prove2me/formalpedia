-- Prove2me | solution 1 for UpperTheory.Esk.DiagonalIntegrandLemmas.sq_norm_D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:12:07.115549+00:00
-- url     : https://prove2.me/submissions/d6142a25-7476-4c43-b1f5-ec5fa69b8775

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_a3.hex_a7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalIntegrandVanishesProof
import Theorems.hex_6a.hex_33.Thm_UpperTheory_Esk_DiagonalIntegrandLemmas_D_re
import Theorems.hex_53.hex_c7.Thm_UpperTheory_Esk_DiagonalIntegrandLemmas_D_im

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
theorem _root_.solution (A s x : ℝ) : ‖D A s x‖ ^ 2 = A ^ 2 * x ^ 2 + s ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, D_re, D_im]; ring
end UpperTheory.Esk.DiagonalIntegrandLemmas
