-- Prove2me | solution 1 for Formalism.ExponentWindows.ne_zero_of_unitDist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:34:18.966976+00:00
-- url     : https://prove2.me/submissions/d4384e17-2f26-4df1-9c3a-a13a06ccc9da

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r : ℕ}
namespace Formalism.ExponentWindows
theorem _root_.solution (ϖ : O) (hϖ : Irreducible ϖ) (d : ℕ) (p : PowerSeries O)
    (hp : UnitDist ϖ d p) : p ≠ 0 := by
  obtain ⟨u, E, hu, hE, -, rfl⟩ := hp
  have hE0 : (E : PowerSeries O) ≠ 0 := by
    rw [Ne, Polynomial.coe_eq_zero_iff]
    exact hE.monic.ne_zero
  exact mul_ne_zero hu.ne_zero hE0
end Formalism.ExponentWindows
