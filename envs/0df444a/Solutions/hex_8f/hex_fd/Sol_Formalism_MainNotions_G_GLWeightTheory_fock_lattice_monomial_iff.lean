-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.fock_lattice_monomial_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:01:12.794137+00:00
-- url     : https://prove2.me/submissions/5f5e4a74-bc14-46ea-89bd-d341d2ba31d5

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
theorem _root_.solution {p : ℕ} (hV : ValuationProperties p O) {σ : Type} (m : σ →₀ ℕ) (c : KK O) :
    InBB (O := O) p (monomial m c) ↔ 0 ≤ vK p c + halfFactorialValuation p m := by
  classical
  obtain ⟨hV0, -, -, -, -, -⟩ := id hV
  rw [mem_fock_lattice_iff_coeff hV]
  constructor
  · intro h
    have hm := h m
    rwa [coeff_monomial, if_pos rfl] at hm
  · intro h m'
    rw [coeff_monomial]
    split_ifs with hm
    · rw [← hm]
      exact h
    · rw [hV0, top_add]
      exact le_top
end Formalism.MainNotions.G.GLWeightTheory
