-- Prove2me | solution 1 for Formalism.ExponentWindows.E.IteratedPhiHomomorphisms.le_dv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T22:33:45.319449+00:00
-- url     : https://prove2.me/submissions/6e7e99b2-f618-4894-8b6a-832352597ba4

import Mathlib
import Definitions.hex_61.hex_ac.Def_Formalism_DistinguishedUnitIdeals_ArcLiftOfLocalizationData
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
import Theorems.hex_c4.hex_9e.Thm_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms_mem_dv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
open PowerSeries
variable {O : Type} [CommRing O]
variable {V V' : Type} [AddCommGroup V] [Module (PowerSeries O) V] [AddCommGroup V']
  [Module (PowerSeries O) V']
namespace Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
theorem _root_.solution (a : PowerSeries O) (S : Submodule (PowerSeries O) V) : S ≤ dv a S := by
  intro v hv
  exact mem_dv.2 (S.smul_mem _ hv)
end Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
