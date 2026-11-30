-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__zeroHLat_good_687ed665e99a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:38:27.185906+00:00
-- url     : https://prove2.me/submissions/0dd6a14e-92f8-4425-a0bf-6b8a28823dbc

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_08.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleRanksRankComplement
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.BasicNotions NumberField
variable (Tau : Type) [Fintype Tau]
variable (T : ℕ) [hT : Fact T.Prime]
variable (K : Type) [Field K] [NumberField K] [StarRing K]
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution : (zeroHLat K).Good := by
  refine ⟨fun _ => ?_, ?_, Subsingleton.elim _ _⟩
  · rw [show (zeroHLat K).X _ = 1 from rfl, Matrix.det_one]
    exact isUnit_one
  · rw [show (zeroHLat K).L = ⊤ from rfl, Subsingleton.elim (⊤ : Submodule (𝓞 K) (zeroHLat K).V) ⊥]
    exact Submodule.fg_bot
end Formalism.BasicNotions.Examples₂
