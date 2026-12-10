-- Prove2me | solution 1 for Golovanov2026ParallelSum.scalar_shift_law
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:56:15.38163+00:00
-- url     : https://prove2.me/submissions/37813e15-8164-47ca-8684-b719a06aaca4

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib
open Golovanov2026ParallelSum
open Matrix

theorem solution {R : Type*} [Ring R] (na nc β ε : R) (h1 : (na + nc) * β = 1)
    (h2 : β * (na + nc) = 1) (hε : ∀ x : R, ε * x = x * ε) :
    (na + ε) * β * (nc - ε) = na * β * nc + ε * (nc * β - β * na) - ε ^ 2 * β ∧
      (nc * β = β * na ↔ na ^ 2 = nc ^ 2) := by
  have e1 : na * β = 1 - nc * β := by
    rw [eq_sub_iff_add_eq, ← add_mul, h1]
  have e2 : β * na = 1 - β * nc := by
    rw [eq_sub_iff_add_eq, ← mul_add, h2]
  refine ⟨?_, ?_⟩
  · have c1 : na * β * ε = ε * (na * β) := (hε _).symm
    have c2 : ε * ε * β = ε ^ 2 * β := by rw [sq]
    have c3 : ε * (β * nc) = β * nc * ε := hε _ 
    have c4 : ε * (nc * β) = nc * β * ε := hε _
    have c5 : β * ε = ε * β := (hε _).symm
    have key : ε * (nc * β - β * na) = ε * (β * nc - na * β) := by
      rw [e1, e2]; noncomm_ring
    have : (na + ε) * β * (nc - ε) = na * β * nc - na * β * ε + ε * (β * nc) - ε * β * ε := by
      noncomm_ring
    rw [this]
    have c6 : ε * β * ε = ε ^ 2 * β := by
      rw [mul_assoc, c5, ← mul_assoc, sq]
    rw [c6, key, c1]; noncomm_ring
  · constructor
    · intro h
      have : (na + nc) * (nc * β) * (na + nc) = (na + nc) * (β * na) * (na + nc) := by rw [h]
      have l : (na + nc) * (nc * β) * (na + nc) = (na + nc) * nc := by
        calc _ = (na + nc) * (nc * (β * (na + nc))) := by noncomm_ring
          _ = _ := by rw [h2, mul_one]
      have r : (na + nc) * (β * na) * (na + nc) = na * (na + nc) := by
        calc _ = ((na + nc) * β) * (na * (na + nc)) := by noncomm_ring
          _ = _ := by rw [h1, one_mul]
      rw [l, r] at this
      have h3 : na ^ 2 - nc ^ 2 = 0 := by
        have h4 : na * (na + nc) - (na + nc) * nc = 0 := sub_eq_zero.mpr this.symm
        rw [← h4]; noncomm_ring
      exact sub_eq_zero.mp h3
    · intro h
      have h5 : (na + nc) * nc = na * (na + nc) := by
        have : na * (na + nc) - (na + nc) * nc = 0 := by
          have : na ^ 2 - nc ^ 2 = 0 := sub_eq_zero.mpr h
          rw [← this]; noncomm_ring
        exact (sub_eq_zero.mp this).symm
      have : β * ((na + nc) * nc) * β = β * (na * (na + nc)) * β := by rw [h5]
      have l : β * ((na + nc) * nc) * β = nc * β := by
        calc _ = (β * (na + nc)) * (nc * β) := by noncomm_ring
          _ = _ := by rw [h2, one_mul]
      have r : β * (na * (na + nc)) * β = β * na := by
        calc _ = (β * na) * ((na + nc) * β) := by noncomm_ring
          _ = _ := by rw [h1, mul_one]
      rw [l, r] at this
      exact this
