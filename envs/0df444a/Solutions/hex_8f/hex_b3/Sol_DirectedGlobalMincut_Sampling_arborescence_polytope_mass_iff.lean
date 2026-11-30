-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.arborescence_polytope_mass_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:49:43.093226+00:00
-- url     : https://prove2.me/submissions/b7fb7a82-d1b3-4a81-b685-42b92650719c

import Mathlib
import Theorems.hex_65.hex_6f.Thm_DirectedGlobalMincut_Sampling_arborescence_polytope_iff
import Theorems.hex_b6.hex_83.Thm_DirectedGlobalMincut_Sampling_arborescence_polytope_valid

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace APM

variable {n m : ℕ}

theorem back (G : Graph n m) (r : Fin n) (x : Fin m → ℝ) (h0 : ∀ e, 0 ≤ x e)
    (htot : ∑ e, x e = (n : ℝ) - 1)
    (hcut : ∀ S, IsRootedCut r S → 1 ≤ ∑ e ∈ G.enteringArcs S, x e) :
    x ∈ arborescencePolytope G r := by
  refine (arborescence_polytope_iff G r x).2 ⟨h0, ?_, hcut⟩
  set d : Fin n → ℝ := fun v => ∑ e ∈ Finset.univ.filter (fun e => G.head e = v), x e with hd
  have hd0 : ∀ v, 0 ≤ d v := fun v => Finset.sum_nonneg fun e _ => h0 e
  have hd1 : ∀ v, v ≠ r → 1 ≤ d v := by
    intro v hv
    have hS : IsRootedCut r {v} := ⟨Finset.singleton_nonempty v, by simpa [eq_comm] using hv⟩
    refine (hcut {v} hS).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ => h0 e)
    intro e he
    simp only [Digraph.enteringArcs, Finset.mem_filter, Finset.mem_singleton] at he
    simp [he.2.2]
  have hsum : ∑ v, d v = (n : ℝ) - 1 := by
    rw [← htot]
    exact Finset.sum_fiberwise Finset.univ G.head x
  have hind : ∑ v : Fin n, (if v = r then (0 : ℝ) else 1) = (n : ℝ) - 1 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (Finset.univ.filter (fun v : Fin n => ¬ v = r)) = Finset.univ.erase r := by
      ext v; simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (Fin.pos r), Nat.cast_one]
  have hnn : ∀ v ∈ (Finset.univ : Finset (Fin n)), 0 ≤ d v - (if v = r then 0 else 1) := by
    intro v _
    by_cases hv : v = r
    · simp [hv, hd0 r]
    · simp [hv, hd1 v hv]
  have hz : ∑ v, (d v - (if v = r then (0 : ℝ) else 1)) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, hind, sub_self]
  intro v
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hz v (Finset.mem_univ v)
  change d v = _
  linarith

end APM

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (x : Fin m → ℝ) :
    x ∈ arborescencePolytope G r ↔
      (∀ e, 0 ≤ x e) ∧ ∑ e, x e = (n : ℝ) - 1 ∧
        ∀ S, IsRootedCut r S → 1 ≤ ∑ e ∈ G.enteringArcs S, x e := by
  constructor
  · intro hx
    obtain ⟨h01, -, -, htot, hcut⟩ := arborescence_polytope_valid G r x hx
    exact ⟨fun e => (h01 e).1, htot, hcut⟩
  · rintro ⟨h0, htot, hcut⟩
    exact APM.back G r x h0 htot hcut
