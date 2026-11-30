-- Prove2me | solution 1 for SeymourMFMC.Binary.claim_5_29
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:34:47.638209+00:00
-- url     : https://prove2.me/submissions/7b225a09-dc56-4d3e-9df2-7f3e51b06781

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Definitions.hex_7f.hex_f6.Def_SeymourMFMC_Binary_mb
import Definitions.hex_f9.hex_b3.Def_SeymourMFMC_Binary_IsCircuit
import Theorems.hex_83.hex_4a.Thm_SeymourMFMC_Binary_claim_5_27
import Theorems.hex_c0.hex_1c.Thm_SeymourMFMC_Binary_claim_5_28

namespace SeymourMFMC.Binary

theorem solution_inner {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (Zi Zj : Finset α) (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hij : Zi ≠ Zj)
    (u v : α) (hu : u ∈ Ustar L Zi) (hv : v ∈ Ustar L Zj) (huv : Imp L Zi u v)
    (B : Finset α) (hB : B ∈ blocker L) (huB : u ∈ B) (hBZ : Disjoint B (Zset L)) :
    Imp L Zj v u := by
  obtain ⟨v', hv'B, hv'u⟩ := claim_5_28 L hL Zi Zj hZi hZj hij u hu B hB huB hBZ
  have hv' : v' ∈ Ustar L Zj := (Finset.mem_inter.mp hv'B).2
  exact (claim_5_27 L hL Zi Zj hZi hZj hij u v v' hu hv hv' hv'u huv).2.2

end SeymourMFMC.Binary

open SeymourMFMC.Binary in
theorem solution {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (Zi Zj : Finset α) (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hij : Zi ≠ Zj)
    (u v : α) (hu : u ∈ Ustar L Zi) (hv : v ∈ Ustar L Zj) (huv : Imp L Zi u v)
    (B : Finset α) (hB : B ∈ blocker L) (huB : u ∈ B) (hBZ : Disjoint B (Zset L)) :
    Imp L Zj v u := by
  exact SeymourMFMC.Binary.solution_inner L hL Zi Zj hZi hZj hij u v hu hv huv B hB huB hBZ
