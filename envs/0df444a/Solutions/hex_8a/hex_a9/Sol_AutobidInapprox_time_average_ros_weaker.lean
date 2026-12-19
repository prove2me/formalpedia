-- Prove2me | solution 1 for AutobidInapprox.time_average_ros_weaker
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:55:52.992487+00:00
-- url     : https://prove2.me/submissions/2c1fd7ab-2371-41fb-bed3-8b5e63fc0b47

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical
open AutobidInapprox

namespace TARW

theorem part1 {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (T : ℕ) (β : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hT : 1 ≤ T) (hβ : 0 ≤ β) (ha : I.IsAuctionSeq T m x)
    (h : ∀ t ∈ Finset.Icc 1 T, ∀ i,
        ∑ j, x t i j * I.highestOther (m t) i j ≤ ∑ j, x t i j * I.val i j) :
    I.IsSecondPriceSeq T β m x := by
  refine ⟨hT, ha, fun i => ?_⟩
  have hs : ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.highestOther (m t) i j ≤
      ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j :=
    Finset.sum_le_sum fun t ht => h t ht i
  have h1T : (0 : ℝ) ≤ 1 / (T : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_left hs h1T
  linarith

def I0 : Instance (Fin 2) (Fin 1) :=
  Instance.mk (fun i _ => ![1, 1 / 2] i) 3 (fun _ => 0) (fun _ _ => 0)

theorem hO0 (mm : Fin 2 → ℝ) (j : Fin 1) : I0.highestOther mm 0 j = max (mm 1 * (1 / 2)) 0 := by
  unfold Instance.highestOther
  have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0 = {1} := by
    ext a; fin_cases a <;> simp
  show Finset.fold max 0 (fun i' => I0.bid mm i' j)
    (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0) = _
  rw [this, Finset.fold_singleton]
  simp [Instance.bid, I0]

theorem hO3 : I0.highestOther (fun _ => (3 : ℝ)) 0 0 = 3 / 2 := by
  rw [hO0]; norm_num

theorem hO1 : I0.highestOther (fun _ => (1 : ℝ)) 0 0 = 1 / 2 := by
  rw [hO0]; norm_num

theorem hv0 (j : Fin 1) : I0.val 0 j = 1 := by simp [I0]

end TARW

open TARW

theorem solution :
    (∀ {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (T : ℕ) (β : ℝ)
      (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ), 1 ≤ T → 0 ≤ β → I.IsAuctionSeq T m x →
      (∀ t ∈ Finset.Icc 1 T, ∀ i,
        ∑ j, x t i j * I.highestOther (m t) i j ≤ ∑ j, x t i j * I.val i j) →
      I.IsSecondPriceSeq T β m x) ∧
    (let I : Instance (Fin 2) (Fin 1) :=
        Instance.mk (fun i _ => ![1, 1 / 2] i) 3 (fun _ => 0) (fun _ _ => 0)
     let m : ℕ → Fin 2 → ℝ := fun t _ => if t = 1 then 3 else 1
     let x : ℕ → Fin 2 → Fin 1 → ℝ := fun _ i _ => if i = 0 then 1 else 0
     I.Valid ∧ I.NoReserve ∧ I.IsSecondPriceSeq 2 0 m x ∧
       ∑ j, x 1 0 j * I.val 0 j < ∑ j, x 1 0 j * I.highestOther (m 1) 0 j) := by
  refine ⟨fun I T β m x hT hβ ha h => part1 I T β m x hT hβ ha h, ?_⟩
  intro I m x
  show I0.Valid ∧ I0.NoReserve ∧ I0.IsSecondPriceSeq 2 0 m x ∧
       ∑ j, x 1 0 j * I0.val 0 j < ∑ j, x 1 0 j * I0.highestOther (m 1) 0 j
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  refine ⟨⟨fun i j => ?_, by norm_num [I0], fun _ => le_rfl, fun _ _ => le_rfl⟩,
    ⟨fun _ => rfl, fun _ _ => rfl⟩, ⟨by norm_num, fun t ht => ⟨fun i => ?_, fun i j => ?_,
      fun i j hpos => ?_, fun j => ?_⟩, fun i => ?_⟩, ?_⟩
  · fin_cases i <;> simp [I0]
  · rw [hIcc] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> simp [m, I0]
  · by_cases h : i = 0 <;> simp [x, h]
  · have hi : i = 0 := by
      by_contra h; simp [x, h] at hpos
    subst hi
    intro i'
    rw [hIcc] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    fin_cases i' <;> rcases ht with rfl | rfl <;> simp [Instance.bid, m, I0] <;> norm_num
  · simp [x]
  · rw [hIcc]
    fin_cases i
    · simp [x, m, hO3, hO1, hv0]
      norm_num
    · simp [x]
  · simp [x, m, hO3, hv0]
    norm_num
