-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ModelS.gelfVal_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:25:12.266676+00:00
-- url     : https://prove2.me/submissions/ab85c278-1847-4aee-b1bd-cd10491367b4

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_7f.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjGelfValOfIsHerm
import Definitions.hex_a7.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandValuePermInvariant
import Theorems.hex_b9.hex_47.Thm_GlobalTheory_CompanionTheory_WaveMult_gelfVal_comp_perm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace GlobalTheory.CompanionTheory.ModelS
theorem _root_.solution :
    ∀ (n : ℕ) (χ : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (k : ℕ),
      GlobalTheory.Dec.gelfVal (fun a => χ (σ a)) k = GlobalTheory.Dec.gelfVal χ k :=
  fun _ χ σ k => GlobalTheory.CompanionTheory.WaveMult.gelfVal_comp_perm χ σ k
end GlobalTheory.CompanionTheory.ModelS
