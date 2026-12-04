-- Prove2me | solution 1 for GlobalTheory.HolConj.unit_mul_ne_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:17:55.945489+00:00
-- url     : https://prove2.me/submissions/d98bf014-65e4-4bd7-91bf-1e876611ade6

import Mathlib
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_e9.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicFamilyConjConstant
import Theorems.hex_64.hex_47.Thm_GlobalTheory_HolConj_pi_single_mul_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory
open GlobalTheory.HolConj
variable {J : Type} [Fintype J] [DecidableEq J] {d : J → ℕ}
namespace GlobalTheory.HolConj
theorem _root_.solution {j j' : J} (h : j ≠ j') (p q : Fin (d j)) (p' q' : Fin (d j')) :
    unit (d := d) j p q * unit j' p' q' = 0 :=
  pi_single_mul_ne h _ _
end GlobalTheory.HolConj
