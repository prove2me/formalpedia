-- Prove2me | solution 1 for FTConnOracle.Main.claim_4_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T06:28:47.454671+00:00
-- url     : https://prove2.me/submissions/30bbf033-e849-49a5-bfc8-57cee0f244b1

import Mathlib
import Definitions.hex_9c.hex_99.Def_FTConnOracle_Main_Oracle
import Definitions.hex_47.hex_c0.Def_FTConnOracle_Main_Expander

set_option autoImplicit false

namespace FTC41
open FTConnOracle.Main

open Classical in
theorem main {n r ℓ t : ℕ} (B : Fin n → Finset (Fin r)) (G : SimpleGraph (Fin n))
    (F : Finset (Sym2 (Fin n))) (hF : F ⊆ edges G) (S : Finset (Fin n))
    (hcut : delta (removeEdges G F) S = ∅) :
    testCut (col B) (nbrSketch B G) S F = true := by
  set H := removeEdges G F with hHdef
  set c : Fin n → Fin n → ℤ := fun u v => if H.Adj u v then 1 else 0 with hc
  have hHadj : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ∉ F := by
    intro u v
    simp [hHdef, removeEdges, SimpleGraph.deleteEdges_adj]
  have hFadj : ∀ u v, s(u, v) ∈ F → G.Adj u v := by
    intro u v h
    have := hF h
    simpa [edges] using this
  have hout : ∀ u ∈ S, ∀ v, v ∉ S → ¬ H.Adj u v := by
    intro u hu v hv hadj
    have hmem : s(u, v) ∈ delta H S := by
      unfold delta cutEdges
      rw [Finset.mem_filter]
      refine ⟨?_, u, hu, v, hv, rfl⟩
      simpa [edges] using hadj
    rw [hcut] at hmem
    exact Finset.notMem_empty _ hmem
  have hQ : ∀ i j, testMatrix (col B) (nbrSketch B G) S F i j =
      ∑ u ∈ S, ∑ v ∈ S, c u v * (col B u i * col B v j) := by
    intro i j
    unfold testMatrix nbrSketch
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Finset.sum_apply,
      Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · apply Finset.sum_congr rfl
      intro v _
      simp only [hc]
      by_cases hG : G.Adj u v
      · have hG' : G.Adj v u := hG.symm
        by_cases hFm : s(u, v) ∈ F
        · have : ¬ H.Adj u v := fun h => ((hHadj u v).1 h).2 hFm
          simp [hG', hFm, this]
        · have : H.Adj u v := (hHadj u v).2 ⟨hG, hFm⟩
          simp [hG', hFm, this]
      · have hG' : ¬ G.Adj v u := fun h => hG h.symm
        have hFm : s(u, v) ∉ F := fun h => hG (hFadj u v h)
        have : ¬ H.Adj u v := fun h => hG ((hHadj u v).1 h).1
        simp [hG', hFm, this]
    · intro v _ hv
      have hG' := hout u hu v hv
      by_cases hG : G.Adj u v
      · have hFm : s(u, v) ∈ F := by
          by_contra hFm
          exact hG' ((hHadj u v).2 ⟨hG, hFm⟩)
        simp [hG.symm, hFm]
      · have hG2 : ¬ G.Adj v u := fun h => hG h.symm
        have hFm : s(u, v) ∉ F := fun h => hG (hFadj u v h)
        simp [hG2, hFm]
  unfold testCut
  rw [decide_eq_true_iff]
  ext i j
  rw [Matrix.transpose_apply, hQ, hQ, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  have hcs : c v u = c u v := by
    simp only [hc]
    by_cases h : H.Adj u v
    · simp [h, h.symm]
    · have h' : ¬ H.Adj v u := fun h2 => h h2.symm
      simp [h, h']
  rw [hcs]
  ring

end FTC41

open FTConnOracle.Main in
theorem solution {n r ℓ t : ℕ} (hn : 2 ≤ n) (B : Fin n → Finset (Fin r))
    (hB : IsLosslessExpander B ℓ t) (G : SimpleGraph (Fin n)) (F : Finset (Sym2 (Fin n)))
    (hF : F ⊆ edges G) (S : Finset (Fin n)) (hcut : delta (removeEdges G F) S = ∅) :
    testCut (col B) (nbrSketch B G) S F = true :=
  FTC41.main (ℓ := ℓ) (t := t) B G F hF S hcut

#print axioms solution
