-- Prove2me | solution 1 for AutobidInapprox.exact_is_approx_equilibrium
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:31:31.851423+00:00
-- url     : https://prove2.me/submissions/a491f2b3-a223-4ca8-b75c-f81c066914dd

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Theorems.hex_c2.hex_ba.Thm_AutobidInapprox_noreserve_equilibrium_basics

open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (β : ℝ) (hβ0 : 0 ≤ β)
    (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    I.IsApproxEquilibrium β m x := by
  obtain ⟨hprice, hfull, -, hm⟩ := noreserve_equilibrium_basics I hNR m x heq
  obtain ⟨-, hx, htop, -, hros, hpace⟩ := heq
  have hbid : ∀ i j, 0 ≤ I.bid m i j := fun i j =>
    mul_nonneg (by linarith [(hm i).1]) (hV.1 i j)
  have hsumP : ∀ i, ∑ j, x i j * I.price m i j = ∑ j, x i j * I.highestOther m i j := by
    intro i; refine Finset.sum_congr rfl fun j _ => ?_; rw [(hprice i j).1]
  have hP0 : ∀ i, 0 ≤ ∑ j, x i j * I.highestOther m i j := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hx i j).1 (hprice i j).2
  refine ⟨hm, hx, ?_, hfull, ?_, ?_⟩
  · intro i j hxij i'
    have h1 := (htop i j hxij).1 i'
    have h2 := hbid i' j
    nlinarith
  · intro i
    have := hros i
    rw [hsumP] at this
    nlinarith [hP0 i]
  · intro i hi
    have := hpace i hi
    rw [hsumP] at this
    nlinarith [hP0 i]
