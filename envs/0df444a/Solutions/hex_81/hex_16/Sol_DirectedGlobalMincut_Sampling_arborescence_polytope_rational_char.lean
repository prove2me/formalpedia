-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.arborescence_polytope_rational_char
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:45:13.98605+00:00
-- url     : https://prove2.me/submissions/82d27a84-976c-4b3d-bd85-8b2cb9ecfa52

import Mathlib
import Theorems.hex_5a.hex_89.Thm_DirectedGlobalMincut_Sampling_edmonds_dominated_point
import Theorems.hex_b6.hex_83.Thm_DirectedGlobalMincut_Sampling_arborescence_polytope_valid

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℕ) (k : ℕ) (hk : 1 ≤ k)
    (hdeg : ∀ v, ∑ e ∈ Finset.univ.filter (fun e => G.head e = v), w e = if v = r then 0 else k)
    (hcut : ∀ S, IsRootedCut r S → k ≤ ∑ e ∈ G.enteringArcs S, w e) :
    (fun e => (w e : ℝ) / k) ∈ arborescencePolytope G r := by
  obtain ⟨y, hy, hle⟩ := edmonds_dominated_point G r w k hk hcut
  obtain ⟨-, -, -, hysum, -⟩ := arborescence_polytope_valid G r y hy
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hxsum : ∑ e, (w e : ℝ) / k = (n : ℝ) - 1 := by
    rw [← Finset.sum_div]
    have hN : ∑ e, w e = (n - 1) * k := by
      rw [← Finset.sum_fiberwise Finset.univ (fun e => G.head e) w]
      simp_rw [hdeg]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
      have : (Finset.univ.filter (fun v : Fin n => ¬ v = r)) = Finset.univ.erase r := by
        ext v; simp
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (fun h => by subst h; exact r.elim0)
    rw [← Nat.cast_sum, hN, Nat.cast_mul, Nat.cast_sub hn, mul_div_assoc, div_self hk0.ne']
    simp
  have heq : ∀ e ∈ (Finset.univ : Finset (Fin m)), y e = (w e : ℝ) / k := by
    rw [← Finset.sum_eq_sum_iff_of_le (fun e _ => hle e)]
    rw [hysum, hxsum]
  have : (fun e => (w e : ℝ) / k) = y := by
    funext e; exact (heq e (Finset.mem_univ _)).symm
  rw [this]; exact hy
