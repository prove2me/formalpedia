-- Prove2me | solution 1 for SeymourMFMC.Binary.claim_5_12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:49:45.675163+00:00
-- url     : https://prove2.me/submissions/822bd775-bc4a-4e22-b0c2-345c00382afe

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Definitions.hex_ca.hex_63.Def_SMFC_Basic

namespace SeymourMFMC.Binary

theorem solution_inner {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (x y : α) (hx : x ∈ Zset L) (hyx : Arrow L y x) : y ∈ Zset L := by
  have hc := hL.clutter
  have hb := hL.binary
  rw [Zset, Finset.mem_filter] at hx
  obtain ⟨hxG, hxZ⟩ := hx
  obtain ⟨hyG, -, hyxB, hxpy⟩ := hyx
  rw [Zset, Finset.mem_filter]
  refine ⟨hyG, fun w hwG hwy => ?_⟩
  obtain ⟨-, -, hwyB, hypw⟩ := hwy
  -- w ∉ point y
  have hwpy : w ∉ point L y := fun h => hypw (mem_point_comm hc hb hyG h)
  by_cases hwpx : w ∈ point L x
  · refine ⟨hyG, hwG, fun B hB hyB => ?_, hwpy⟩
    have hxB := hyxB B hB hyB
    exact point_subset_of_mem_blocker hc hb (mem_mb.mp hB).1 hxB hwpx
  · have hwx : Arrow L w x := by
      refine ⟨hwG, hxG, fun B hB hwB => hyxB B hB (hwyB B hB hwB), fun h => ?_⟩
      exact hwpx (mem_point_comm hc hb hwG h)
    have hxw := hxZ w hwG hwx
    obtain ⟨-, -, hxwB, -⟩ := hxw
    exact ⟨hyG, hwG, fun B hB hyB => hxwB B hB (hyxB B hB hyB), hwpy⟩

end SeymourMFMC.Binary

open SeymourMFMC.Binary in
theorem solution {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (x y : α) (hx : x ∈ Zset L) (hyx : Arrow L y x) : y ∈ Zset L := by
  exact SeymourMFMC.Binary.solution_inner L hL x y hx hyx
