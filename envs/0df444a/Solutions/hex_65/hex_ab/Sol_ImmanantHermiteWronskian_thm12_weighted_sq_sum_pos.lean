-- Prove2me | solution 1 for ImmanantHermiteWronskian.thm12_weighted_sq_sum_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:35:07.979555+00:00
-- url     : https://prove2.me/submissions/6736786a-6a45-4575-9bfa-aca531103328

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG
import Theorems.hex_9a.hex_5c.Thm_ImmanantHermiteWronskian_int_sq_nonneg
import Theorems.hex_cf.hex_11.Thm_ImmanantHermiteWronskian_thm10_cm_confining_hessian_pos
import Theorems.hex_b8.hex_14.Thm_ImmanantHermiteWronskian_thm11_weighted_sq_sum_nonneg

open ImmanantHermiteWronskian

theorem solution (xs : List (Nat × Int))
    (hpos : ∀ p ∈ xs, 0 < p.1) (hnz : ∃ p ∈ xs, p.2 ≠ 0) :
    0 < weightedSqSum xs := by
  induction xs with
  | nil =>
    rcases hnz with ⟨_, hmem, _⟩
    cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨m, x⟩
    dsimp [weightedSqSum]
    have hm : 0 < m := hpos (m, x) (List.Mem.head tl)
    have htl_nn : 0 ≤ weightedSqSum tl := thm11_weighted_sq_sum_nonneg tl
    rcases hnz with ⟨p, hmem, hpne⟩
    cases hmem with
    | head =>
      have hhd : 0 < (m : Int) * (x * x) := thm10_cm_confining_hessian_pos m x hm hpne
      omega
    | tail _ hmem_tl =>
      have hhd_nn : 0 ≤ (m : Int) * (x * x) :=
        Int.mul_nonneg (Int.natCast_nonneg m) (int_sq_nonneg x)
      have hpos_tl : ∀ q ∈ tl, 0 < q.1 := fun q hq => hpos q (List.Mem.tail (m, x) hq)
      have htl_pos : 0 < weightedSqSum tl := ih hpos_tl ⟨p, hmem_tl, hpne⟩
      omega
