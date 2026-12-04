-- Prove2me | solution 1 for MWCSherali.lemma_2_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T17:00:43.829346+00:00
-- url     : https://prove2.me/submissions/7cd1541b-999e-45ef-9b11-1039cee0953d

import Mathlib
import Definitions.hex_d8.hex_e4.Def_MWCSherali_Grid
import Definitions.hex_9c.hex_24.Def_MWCSherali_edges
import Definitions.hex_e8.hex_ad.Def_MWCSherali_cell

open MWCSherali

theorem mwc_lemma_2_3_aux (k n : ℕ) (x y : Grid k n) (i j : Fin k) (hij : i ≠ j)
    (h : x.1 + Pi.single j 1 = y.1 + Pi.single i 1) :
    ∃! V : Grid k (n + 1), x ∈ cell V ∧ y ∈ cell V := by
  have hs : ∑ t, (x.1 + (Pi.single j 1 : Fin k → ℕ)) t = n + 1 := by
    simp [Finset.sum_add_distrib, x.2]
  refine ⟨⟨x.1 + Pi.single j 1, hs⟩, ⟨?_, ?_⟩, ?_⟩
  · simp only [cell, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨j, rfl⟩
  · simp only [cell, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i, h.symm⟩
  · rintro V ⟨hx, hy⟩
    simp only [cell, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    have hab : x.1 + Pi.single a 1 = y.1 + Pi.single b 1 := ha.trans hb.symm
    have hi := congrFun h i
    have hj := congrFun h j
    have hai := congrFun hab i
    have haj := congrFun hab j
    simp only [Pi.add_apply, Pi.single_apply] at hi hj hai haj
    have hne : j ≠ i := hij.symm
    have haeq : a = j := by
      by_contra hc
      split_ifs at hi hj hai haj <;> subst_vars <;> simp_all <;> omega
    apply Subtype.ext
    rw [← ha, haeq]

theorem solution (k n : ℕ) (hn : 0 < n) (x y : MWCSherali.Grid k n)
    (he : s(x, y) ∈ MWCSherali.edges k n) :
    ∃! V : MWCSherali.Grid k (n + 1), x ∈ MWCSherali.cell V ∧ y ∈ MWCSherali.cell V := by
  simp only [edges, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
  obtain ⟨⟨p, q⟩, ⟨i, j, hij, h⟩, hpq⟩ := he
  rcases Sym2.eq_iff.mp hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact mwc_lemma_2_3_aux k n p q i j hij h
  · obtain ⟨V, hV, hu⟩ := mwc_lemma_2_3_aux k n p q i j hij h
    exact ⟨V, hV.symm, fun W hW => hu W hW.symm⟩
