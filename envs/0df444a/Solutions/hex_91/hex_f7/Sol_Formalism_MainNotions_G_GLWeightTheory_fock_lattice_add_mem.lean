-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.fock_lattice_add_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:01:15.671788+00:00
-- url     : https://prove2.me/submissions/c76df839-0a78-4121-8665-294ce222a3f2

import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_2c.hex_01.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralPolyLinearMapClosed
import Theorems.hex_83.hex_21.Thm_Formalism_MainNotions_G_GLWeightTheory_mem_fock_lattice_iff_coeff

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
theorem _root_.solution {p : ℕ} (hV : ValuationProperties p O) {σ : Type} {F G : MvPolynomial σ (KK O)}
    (hF : InBB (O := O) p F) (hG : InBB (O := O) p G) : InBB (O := O) p (F + G) := by
  obtain ⟨-, -, hVadd, -, -, -⟩ := id hV
  rw [mem_fock_lattice_iff_coeff hV] at hF hG ⊢
  intro m
  rw [coeff_add]
  calc (0 : WithTop ℚ)
      ≤ min (vK p (F.coeff m) + halfFactorialValuation p m) (vK p (G.coeff m) + halfFactorialValuation p m) := le_min (hF m) (hG m)
    _ = min (vK p (F.coeff m)) (vK p (G.coeff m)) + halfFactorialValuation p m := min_add_add_right _ _ _
    _ ≤ vK p (F.coeff m + G.coeff m) + halfFactorialValuation p m := add_le_add_left (hVadd _ _) _
end Formalism.MainNotions.G.GLWeightTheory
