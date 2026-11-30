-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.WeilDatumUniquenessCriterion.IsTildeDet.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:47:08.011598+00:00
-- url     : https://prove2.me/submissions/d2654523-6859-452b-970a-cc33231848cf

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_65.hex_6c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumUniqueness

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.WeilDatumUniquenessCriterion
variable {D : D7}
namespace GlobalTheory.IndefiniteRowSideFullHecke.WeilDatumUniquenessCriterion
namespace IsTildeDet
theorem _root_.solution {V : HSp D} {ξ : (AE D)ˣ →* Circle} {g : GA D V} {c c' : Circle}
    (h : IsTildeDet V ξ g c) (h' : IsTildeDet V ξ g c') : c = c' := by
  obtain ⟨x, hx⟩ := h.1
  rw [← h.2 x hx, ← h'.2 x hx]
end IsTildeDet
end GlobalTheory.IndefiniteRowSideFullHecke.WeilDatumUniquenessCriterion
