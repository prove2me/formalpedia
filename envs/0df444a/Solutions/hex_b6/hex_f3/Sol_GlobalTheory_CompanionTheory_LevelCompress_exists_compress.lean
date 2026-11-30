-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LevelCompress.exists_compress
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:34:22.032987+00:00
-- url     : https://prove2.me/submissions/428eb533-6172-4c71-b60d-b000696fcdde

import Mathlib
import Definitions.hex_29.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_IsCoreMod
import Definitions.hex_f9.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealCompression
import Theorems.hex_58.hex_4e.Thm_GlobalTheory_CompanionTheory_LevelCompress_lowCount_lt
import Theorems.hex_6e.hex_6a.Thm_GlobalTheory_CompanionTheory_LevelCompress_muQ_lowCount
import Theorems.hex_12.hex_0c.Thm_GlobalTheory_CompanionTheory_LevelCompress_isLev_lowCount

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
theorem _root_.solution (lam : Fin n → ℤ) (lev : Fin n → ℕ) (h : IsLev lam lev) :
    ∃ l : Fin n → Fin n, (IsLev lam fun a => (l a : ℕ)) ∧ (muQ lam fun a => (l a : ℕ)) = muQ lam lev := by
  exact ⟨fun a => ⟨lowCount lev a, lowCount_lt lev a⟩, isLev_lowCount h, muQ_lowCount lam lev⟩
end GlobalTheory.CompanionTheory.LevelCompress
