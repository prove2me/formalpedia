-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.Sig_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:17:07.015264+00:00
-- url     : https://prove2.me/submissions/68bbb9c4-8efa-4fb5-8f04-189f89c1835b

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Mathlib.NumberTheory.Harmonic.Bounds
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
import Theorems.hex_f2.hex_84.Thm_Formalism_MainNotions_AuxBlock8_Pf_kapv_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (X : Inst D L) (K : Consts) (hK : K.Nonneg) (Cm : ℝ) (h8 : adm8 D L X K Cm)
    (N : NumMean D L K Cm) (hI : RestHypI X K) (hρ : rho D K L.sc ≤ rhoB D K L.sc) (a b : HH D → ℤ) (p : ℕ) (hc : Cand D L K p) :
    0 ≤ Sig X K a b p := by
  unfold Sig
  exact mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun t0 ht0 => kapv_nonneg X K hK Cm h8 N hI hρ p hc t0 ht0 a b)
end Formalism.MainNotions.AuxBlock8.Pf
