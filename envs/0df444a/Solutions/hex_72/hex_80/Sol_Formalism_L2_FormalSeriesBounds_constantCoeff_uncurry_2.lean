-- Prove2me | solution 2 for Formalism.L2.FormalSeriesBounds.constantCoeff_uncurry
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:23:14.536511+00:00
-- url     : https://prove2.me/submissions/f28f2c77-a13d-4b21-8d42-86f14e1351ad

import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_87.hex_13.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieAxes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C]
variable {dd : ℕ}
theorem solution (f : PS C 1 dd) : constantCoeff (un1 f) = constantCoeff f := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
