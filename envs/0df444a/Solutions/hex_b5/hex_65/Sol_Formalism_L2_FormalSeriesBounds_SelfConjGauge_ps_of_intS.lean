-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfConjGauge.ps_of_intS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:21:42.95146+00:00
-- url     : https://prove2.me/submissions/621ede86-b1d4-4aa9-9e1e-50f4d2fc1dbd

import Definitions.hex_4a.hex_d6.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffFirstPairingLinear
import Definitions.hex_89.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_PsOfIntS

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
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.SelfConjGauge
variable {C : Type} [Field C] {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]
variable {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.SelfConjGauge
theorem _root_.solution {f : PowerSeries C} (hf : IntS V f) : ∀ n, V.Ge 0 (PowerSeries.coeff n f) :=
  fun n => hf (Finsupp.single () n)
end Formalism.L2.FormalSeriesBounds.SelfConjGauge
