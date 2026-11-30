-- Prove2me | solution 1 for LevelTowerAlt.LocFin.repr_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:37:25.533909+00:00
-- url     : https://prove2.me/submissions/f61dea03-6421-47db-8599-64e8bffa4e09

import Mathlib
import Definitions.hex_87.hex_0a.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_UniLatA
import Definitions.hex_92.hex_27.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FiniteSat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open LevelTowerAlt LevelTowerAlt.LocFin
variable {Λ : Type} [AddCommGroup Λ] {N m : ℕ}
namespace LevelTowerAlt.LocFin
theorem _root_.solution (e : Module.Basis (Fin N) ℤ Λ) (v : Fin m → Λ) (y : Fin m → ℤ) :
    (fun k => e.repr (∑ i, y i • v i) k) = (coords e v)ᵀ *ᵥ y := by
  funext k
  simp [coords, mulVec, dotProduct, map_sum, Finsupp.finset_sum_apply, mul_comm]
end LevelTowerAlt.LocFin
