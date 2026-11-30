-- Prove2me | solution 1 for Formalism.ExponentWindows.map_unitDist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:56:58.119524+00:00
-- url     : https://prove2.me/submissions/1d758ea0-878d-42af-b77b-a2a06137da87

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_53.hex_4d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_DUConst
import Theorems.hex_2f.hex_20.Thm_Formalism_ExponentWindows_map_distinguished_eq_X_pow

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
variable {O : Type} [CommRing O] [IsDomain O]
namespace Formalism.ExponentWindows
theorem _root_.solution (ϖ : O) (d : ℕ) (p : PowerSeries O) (hp : UnitDist ϖ d p) :
    ∃ U : PowerSeries (O ⧸ Ideal.span {ϖ}), IsUnit U ∧
      PowerSeries.map (Ideal.Quotient.mk (Ideal.span {ϖ})) p = U * X ^ d := by
  obtain ⟨u, E, hu, hE, hd, rfl⟩ := hp
  refine ⟨PowerSeries.map (Ideal.Quotient.mk (Ideal.span {ϖ})) u, hu.map _, ?_⟩
  rw [map_mul, map_distinguished_eq_X_pow ϖ E hE, hd]
end Formalism.ExponentWindows
