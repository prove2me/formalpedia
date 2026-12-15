-- Prove2me | solution 1 for Erdos128.Slab.exists_half_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:50:34.866863+00:00
-- url     : https://prove2.me/submissions/1902648f-26f5-499f-b8a1-4d0f6b4c269d

import Mathlib
import Definitions.hex_bd.hex_02.Def_E128_Slab
import Theorems.hex_61.hex_a4.Thm_Erdos128_Slab_c5_lemma
import Theorems.hex_3d.hex_92.Thm_Erdos128_Slab_exists_good_target
import Theorems.hex_73.hex_a8.Thm_Erdos128_Slab_pullback

section
namespace Erdos128.Slab

open Finset

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable (c : Fin 5 → V)

variable {G c}

theorem merged_nonneg {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (i j : Fin 5) :
    0 ≤ merged (G := G) (c := c) x i j :=
  sum_nonneg fun v _ => by split_ifs <;> simp [hx0 v]

theorem merged_sum {x : V → ℝ} (hx1 : ∑ v, x v = 1) (i : Fin 5) :
    ∑ j, merged (G := G) (c := c) x i j = 1 := by
  unfold merged; rw [sum_comm, ← hx1]
  exact sum_congr rfl fun v _ => by simp

end

end Erdos128.Slab
end

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (c : Fin 5 → V)
variable {G c}
theorem solution (hG : G.CliqueFree 3) (hC : IsInducedC5 G c) (x : V → ℝ)
    (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∑ v, x v = 1) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧
      edgeW G y ≤ max 0 (1 / 50 - 3 / 100 * eps G c x) + B G c x := by
  obtain ⟨i, hi⟩ := exists_good_target hG hC hx0 hx1
  obtain ⟨z, hz, hzs, he⟩ := c5_lemma (merged (G := G) (c := c) x i) (merged_nonneg hx0 i)
    (merged_sum hx1 i) i
  obtain ⟨y, hy, hys, hyw⟩ := pullback hG hC hx0 i z hz hzs
  refine ⟨y, hy, hys, ?_⟩
  have := he.trans (max_le_max (le_refl (0 : ℝ)) (show 1 / 50 - 3 / 20 *
    (merged (G := G) (c := c) x i i + merged (G := G) (c := c) x i (i + 2) - 2 / 5) ≤
      1 / 50 - 3 / 100 * eps G c x by linarith))
  linarith
