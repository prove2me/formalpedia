-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LevelCompress.muQ_lowCount
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:32:38.667123+00:00
-- url     : https://prove2.me/submissions/202c4f82-9b03-4972-b6bd-bf57cb621fbc

import Mathlib
import Definitions.hex_29.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_IsCoreMod
import Definitions.hex_f9.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealCompression
import Theorems.hex_6a.hex_20.Thm_GlobalTheory_CompanionTheory_LevelCompress_rhoU_lowCount

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevelCompress
open PositivityTheory.RgBcC.RealD
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.LevelCompress
theorem _root_.solution (lam : Fin n → ℤ) (lev : Fin n → ℕ) : muQ lam (lowCount lev) = muQ lam lev := by
  unfold muQ
  rw [rhoU_lowCount]
end GlobalTheory.CompanionTheory.LevelCompress
