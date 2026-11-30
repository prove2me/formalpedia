-- Prove2me | solution 1 for Formalism.MainNotions.ThetaNormsAndLinks.run_conditions_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:00:04.206179+00:00
-- url     : https://prove2.me/submissions/5ae2c1e8-7bac-4565-a169-72ea33fc2970

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ThetaNormsAndLinks
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped TensorProduct
attribute [instance] QPack.rA QPack.aT QPack.mT QPack.aM QPack.mM
namespace Formalism.MainNotions.ThetaNormsAndLinks
theorem _root_.solution (D : D7) (L : SizeData₂ D) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch) (H : WeightAlgebra.KHyp)
    (C2 A2 CR CT CRd : ℝ) : RunFromInputs D L X H C2 A2 CR CT CRd := by
  rintro ⟨hc, hn, h4, hs, hd, hS⟩ j h1 h2
  obtain ⟨c1, c2⟩ := hc j h1 h2
  obtain ⟨nA, nC, n3, nT, nR⟩ := hn j h1 h2
  obtain ⟨d0, d1, d2, d3⟩ := hd j h1 h2
  refine ⟨c1, fun i0 => ⟨(nR i0).1, (nR i0).2.1, (nR i0).2.2, c2 i0⟩, fun hg =>
    ⟨nA, nC, hs j h1 h2, ⟨d0, d1, d2, fun la y => ?_⟩, hS j h1 h2, n3, h4 j h1 h2, nT⟩⟩
  by_cases h : ∃ i0, X.laOver i0 la
  · obtain ⟨i0, hi⟩ := h; exact hg i0 la hi y
  · exact d3 la (not_exists.1 h) y
end Formalism.MainNotions.ThetaNormsAndLinks
