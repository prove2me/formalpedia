-- Prove2me | solution 1 for AutobidInapprox.approx_equilibrium_large_beta
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:48:04.794042+00:00
-- url     : https://prove2.me/submissions/556c06eb-f239-41bb-b20c-2f0ee1c17271

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (hV : I.Valid) (β : ℝ) (hβ : 1 ≤ β) (y : N → S → ℝ) (hy : IsAllocation y) :
    I.IsApproxEquilibrium β (fun _ => I.M) y := by
  obtain ⟨hval, hM, -, -⟩ := hV
  have hbid : ∀ i j, 0 ≤ I.bid (fun _ => I.M) i j := fun i j =>
    mul_nonneg (by linarith) (hval i j)
  have hO0 : ∀ i j, 0 ≤ I.highestOther (fun _ => I.M) i j := by
    intro i j
    unfold Instance.highestOther
    rw [Finset.le_fold_max]; exact Or.inl le_rfl
  refine ⟨fun _ => ⟨hM, le_rfl⟩, hy.1, ?_, hy.2, ?_, ?_⟩
  · intro i j _ i'
    nlinarith [hbid i' j, hbid i j]
  · intro i
    have h1 : 0 ≤ ∑ j, y i j * I.highestOther (fun _ => I.M) i j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hy.1 i j).1 (hO0 i j)
    have h2 : 0 ≤ ∑ j, y i j * I.val i j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hy.1 i j).1 (hval i j)
    nlinarith
  · intro i hi
    exact absurd rfl hi
