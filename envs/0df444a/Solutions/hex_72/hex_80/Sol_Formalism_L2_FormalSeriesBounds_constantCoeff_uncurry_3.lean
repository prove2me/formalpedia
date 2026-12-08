-- Prove2me | solution 3 for Formalism.L2.FormalSeriesBounds.constantCoeff_uncurry
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:06:38.746771+00:00
-- url     : https://prove2.me/submissions/ea056097-ff79-4d11-9d72-d6a9058665e7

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold constantCoeff; try unfold un1; first | rfl | ring | abel | norm_num | simp_all | grind)
