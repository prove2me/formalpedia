-- Prove2me | solution 1 for GlobalTheory.IsolatedTheoremFive.target
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:16:48.127469+00:00
-- url     : https://prove2.me/submissions/080a1957-ab45-48d8-8c34-089da2a523cf

import Mathlib
import Definitions.hex_c2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsExtra
import Theorems.hex_e4.hex_71.Thm_GlobalTheory_IsolatedTheoremFive_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IsolatedTheoremFive
namespace GlobalTheory.IsolatedTheoremFive
theorem _root_.solution : ∀ {K K' : Type} [inst : Field K] [inst_1 : Field K'] (φ : K →+* K') {n d : ℕ} (E : Matrix (Fin n) (Fin d) K), Function.Injective (Matrix.mulVec E) → Function.Injective (Matrix.mulVec (Matrix.map E (⇑φ : K → K'))) := by
  intro K K' _ _ φ n d E h
  exact main φ E h
end GlobalTheory.IsolatedTheoremFive
