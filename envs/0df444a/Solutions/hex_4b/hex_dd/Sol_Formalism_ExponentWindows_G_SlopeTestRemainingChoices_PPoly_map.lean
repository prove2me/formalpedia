-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.PPoly_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:34:27.78484+00:00
-- url     : https://prove2.me/submissions/800b8cc8-2da1-4b3d-9322-aa0b278a68a1

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open Formalism.ExponentWindows.G.SlopeTestRemainingChoices
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (u : Rˣ) (ℓ E : ℕ)
    (JS : Finset ℤ) : (PPoly u ℓ E JS).map φ = PPoly (Units.map (φ : R →* R') u) ℓ E JS := by
  simp only [PPoly, Polynomial.map_mul]
  rw [← Polynomial.coe_mapRingHom, map_prod, map_sum]
  simp
  congr 1
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [← map_zpow, Units.coe_map]
  all_goals rfl
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
