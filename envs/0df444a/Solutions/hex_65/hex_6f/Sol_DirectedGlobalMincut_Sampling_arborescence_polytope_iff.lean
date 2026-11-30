-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.arborescence_polytope_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:00:36.33329+00:00
-- url     : https://prove2.me/submissions/4179e93a-c750-4ead-a0d1-63c6f5bb9279

import Mathlib
import Theorems.hex_e0.hex_60.Thm_DirectedGlobalMincut_Sampling_edmonds_dominated_point_real
import Theorems.hex_b6.hex_83.Thm_DirectedGlobalMincut_Sampling_arborescence_polytope_valid

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (x : Fin m → ℝ) :
    x ∈ arborescencePolytope G r ↔
      (∀ e, 0 ≤ x e) ∧
      (∀ v, ∑ e ∈ Finset.univ.filter (fun e => G.head e = v), x e = if v = r then 0 else 1) ∧
      ∀ S, IsRootedCut r S → 1 ≤ ∑ e ∈ G.enteringArcs S, x e := by
  constructor
  · intro hx
    obtain ⟨h1, -, h3, -, h5⟩ := arborescence_polytope_valid G r x hx
    exact ⟨fun e => (h1 e).1, h3, h5⟩
  · rintro ⟨h0, hdeg, hcut⟩
    obtain ⟨y, hy, hle⟩ := edmonds_dominated_point_real G r x h0 1 one_pos hcut
    simp only [div_one] at hle
    obtain ⟨-, -, -, hysum, -⟩ := arborescence_polytope_valid G r y hy
    have hxsum : ∑ e, x e = (n : ℝ) - 1 := by
      rw [← Finset.sum_fiberwise Finset.univ (fun e => G.head e) x]
      simp_rw [hdeg]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
      have : (Finset.univ.filter (fun v : Fin n => ¬ v = r)) = Finset.univ.erase r := by
        ext v; simp
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (fun h => by subst h; exact r.elim0)
      rw [Nat.cast_sub hn]; simp
    have heq : ∀ e ∈ (Finset.univ : Finset (Fin m)), y e = x e := by
      rw [← Finset.sum_eq_sum_iff_of_le (fun e _ => hle e)]
      rw [hysum, hxsum]
    have : x = y := by funext e; exact (heq e (Finset.mem_univ _)).symm
    rw [this]; exact hy
