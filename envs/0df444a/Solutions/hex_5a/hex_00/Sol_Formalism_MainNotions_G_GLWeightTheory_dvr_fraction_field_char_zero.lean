-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.dvr_fraction_field_char_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:44:59.502893+00:00
-- url     : https://prove2.me/submissions/0bd91172-ef68-4424-a963-3caaf643419e

import Definitions.hex_b6.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FockLatticeFiniteSpanning
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Theorems.hex_2a.hex_a1.Thm_Formalism_MainNotions_G_GLWeightTheory_dvr_ring_charZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {p : ℕ} (hp : p.Prime) (S : UniformizedDVR p O) : CharZero (KK O) := by
  haveI := dvr_ring_charZero hp S
  refine charZero_of_inj_zero fun n hn => ?_
  have h' : algebraMap O (KK O) (n : O) = 0 := by rw [map_natCast]; exact hn
  have h'' : (n : O) = 0 := IsFractionRing.injective O (KK O) (by rw [h', map_zero])
  exact_mod_cast h''
end Formalism.MainNotions.G.GLWeightTheory
