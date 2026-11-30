-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ea_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:58:45.818428+00:00
-- url     : https://prove2.me/submissions/0eba3f9f-0cd1-4a7d-8394-b5725b00b8b1

import Definitions.hex_2b.hex_f9.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EntryAOneParity
import Definitions.hex_93.hex_f9.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AtPiEqRescale
import Definitions.hex_38.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaRestSExpV
import Theorems.hex_99.hex_a3.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_restSU_of
import Theorems.hex_21.hex_08.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_restBU
import Theorems.hex_9e.hex_c5.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_first_theorem_place_of_series
import Theorems.hex_20.hex_8a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_second_lemma_place_of_series


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (X : Sys p) (Y : Pend X) (hE : ea_RestSExpV X) (h1 : SeriesGaussValuationFirst X)
    (h2 : SeriesGaussValuationSecond X) (h3 : ea_RestKerB X) : EntryBoundOfHypotheses X Y D ∧ PlacewiseLowerBoundEvenShift X Y D ∧ RestBU X Y D :=
  ⟨first_theorem_place_of_series D Y (ea_restSU_of X Y hE) h1, second_lemma_place_of_series D Y (ea_restSU_of X Y hE) h2,
    ea_restBU D Y (ea_restSU_of X Y hE) h3⟩
end Formalism.MainNotions.FormalGroupSystem.Pf
