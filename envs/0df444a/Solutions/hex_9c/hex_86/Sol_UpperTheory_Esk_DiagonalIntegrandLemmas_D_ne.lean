-- Prove2me | solution 1 for UpperTheory.Esk.DiagonalIntegrandLemmas.D_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:19:36.539024+00:00
-- url     : https://prove2.me/submissions/74200d7b-7619-45b6-8d99-ddd388dd5ead

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_a3.hex_a7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalIntegrandVanishesProof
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
theorem _root_.solution {A s : ℝ} (hs : s ≠ 0) (x : ℝ) : D A s x ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  rw [D_im] at this
  exact hs (by simpa using this)
end UpperTheory.Esk.DiagonalIntegrandLemmas
