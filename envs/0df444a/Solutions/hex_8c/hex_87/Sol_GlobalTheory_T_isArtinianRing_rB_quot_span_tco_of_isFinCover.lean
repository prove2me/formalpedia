-- Prove2me | solution 1 for GlobalTheory.T.isArtinianRing_rB_quot_span_tco_of_isFinCover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:02:50.843252+00:00
-- url     : https://prove2.me/submissions/19f8e631-a8c7-4b7b-b77e-93e6ccb4d058

import Mathlib
import Definitions.hex_57.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsArtinianRingFibQuot
import Mathlib
import Definitions.hex_4a.hex_86.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TcoMem
import Definitions.hex_c5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsArtinianRingFibQuotStatement
import Theorems.hex_cd.hex_6f.Thm_GlobalTheory_PD_isArtinianRing_fib_quot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (F : Type) [Field F] [Algebra k F] [Algebra F K]
    [IsScalarTower k F K] (d : ℕ) (x : Fin (d + 1) → F), IsFinCover k K x →
    IsArtinianRing (rB k K x {0} ⧸ Ideal.span (Set.range fun j : Fin d => (⟨_, tco_mem k K x j⟩ : rB k K x {0}))) := by
  first | (exact @GlobalTheory.PD.isArtinianRing_fib_quot) | (exact GlobalTheory.PD.isArtinianRing_fib_quot) | (intros; apply GlobalTheory.PD.isArtinianRing_fib_quot  <;> assumption)
end _root_.GlobalTheory.T
