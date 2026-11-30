-- Prove2me | solution 1 for Formalism.MainNotions.ThetaNormsAndLinks.integral_all_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:59:52.942139+00:00
-- url     : https://prove2.me/submissions/6686d947-f5f1-4d12-bd1e-af3c95d7f25d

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
theorem _root_.solution (D : D7) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch)
    (h : AdditiveCharacterIntegrality D X ∧ ScalingIntegrality D X ∧ CrudeIntegrality D X ∧ ThetaLevelPrimeIntegrality D X) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
    (la : HeightOneSpectrum (𝓞 X.B.KO)) : Int4 X j h1 h2 la := by
  obtain ⟨hg, hr, ho, he⟩ := h
  by_cases hd : laDiv X (2 * (NumberField.discr D.host.E).natAbs * D.host.g 0 * D.host.g 1 * D.host.pde *
      D.host.pde') la
  · have hp := la.isPrime
    unfold laDiv at hd
    push_cast at hd
    rcases hp.mem_or_mem hd with hd | hd
    · rcases hp.mem_or_mem hd with hd | hd
      · rcases hp.mem_or_mem hd with hd | hd
        · rcases hp.mem_or_mem hd with hd | hd
          · exact hr j h1 h2 la (by unfold laDiv; push_cast; exact hd)
          · exact hg j h1 h2 0 la hd
        · exact hg j h1 h2 1 la hd
      · exact ho j h1 h2 la (by unfold laDiv; push_cast; exact Ideal.mul_mem_right _ _ hd)
    · exact ho j h1 h2 la (by unfold laDiv; push_cast; exact Ideal.mul_mem_left _ _ hd)
  · exact he j h1 h2 la hd
end Formalism.MainNotions.ThetaNormsAndLinks
