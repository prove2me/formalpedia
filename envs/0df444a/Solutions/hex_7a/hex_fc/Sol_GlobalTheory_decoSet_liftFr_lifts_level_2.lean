-- Prove2me | solution 2 for GlobalTheory.decoSet_liftFr_lifts_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:33:28.220718+00:00
-- url     : https://prove2.me/submissions/2b948aa0-31d0-4da5-9874-74b69728e79b

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_08.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DecorationLiftStdLatticeReduction
import Theorems.hex_45.hex_ae.Thm_GlobalTheory_TopStep_liftFr_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (n : ℕ) (ST SG : Finset (HeightOneSpectrum (𝓞 E)))
      (d : DecoSet E n ST SG) (w : SG),
      (∀ x, d.1.liftFr w x ∈ d.1.at w.1 ↔ x ∈ stdAt E n w.1) ∧
        ∀ x ∈ stdAt E n w.1, d.1.be w (d.1.liftFr w x) = redV w.1 x :=
  fun _ _ _ _ _ _ _ d w => GlobalTheory.TopStep.liftFr_spec d.2 w
end GlobalTheory
