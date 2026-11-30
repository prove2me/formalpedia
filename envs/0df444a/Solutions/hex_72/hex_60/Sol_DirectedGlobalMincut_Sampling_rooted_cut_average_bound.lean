-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.rooted_cut_average_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:06:53.638611+00:00
-- url     : https://prove2.me/submissions/c9888ddf-48fa-4e89-be00-24e9c3040a2c

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (lam : ℝ) (hcut : ∀ S, IsRootedCut r S → lam ≤ ∑ e ∈ G.enteringArcs S, w e) :
    lam * ((n : ℝ) - 1) ≤ ∑ e, w e := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (fun h => by subst h; exact r.elim0)
  have hsing : ∀ v ∈ Finset.univ.erase r, lam ≤ ∑ e ∈ G.enteringArcs {v}, w e :=
    fun v hv => hcut {v} ⟨Finset.singleton_nonempty v, by
      simpa [eq_comm] using Finset.ne_of_mem_erase hv⟩
  have hdisj : (↑(Finset.univ.erase r) : Set (Fin n)).PairwiseDisjoint
      (fun v => G.enteringArcs {v}) := by
    intro u _ v _ huv
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Digraph.enteringArcs, Finset.mem_filter, Finset.mem_singleton] at ha hb
    exact huv (ha.2.2.symm.trans hb.2.2)
  calc lam * ((n : ℝ) - 1) = ∑ _v ∈ Finset.univ.erase r, lam := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn]; push_cast; ring
    _ ≤ ∑ v ∈ Finset.univ.erase r, ∑ e ∈ G.enteringArcs {v}, w e := Finset.sum_le_sum hsing
    _ = ∑ e ∈ (Finset.univ.erase r).biUnion (fun v => G.enteringArcs {v}), w e :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ e, w e := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun e _ _ => hw e)
