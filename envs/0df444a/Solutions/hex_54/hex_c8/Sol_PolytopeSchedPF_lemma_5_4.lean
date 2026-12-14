-- Prove2me | solution 1 for PolytopeSchedPF.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:29.766548+00:00
-- url     : https://prove2.me/submissions/f9d9d9ab-4ed0-4642-8cbb-b4450c62475d

import Mathlib
import Definitions.hex_e5.hex_12.Def_PolytopeSchedPF_Orders
import Definitions.hex_2c.hex_45.Def_PolytopeSchedPF_IsSupportSubmodular

open PolytopeSchedPF

theorem solution {n D : ℕ} (P : RatePolytope n D) (hP : IsSupportSubmodular P)
    (w : Fin n → ℝ) (hw : ∀ j, 0 < w j) (π : Equiv.Perm (Fin n)) (α : Fin n → ℝ)
    (hα : ∀ j, 0 ≤ α j) (htight : ∀ b : ℕ, b ≤ n → P.H α (suffix π b) = wsum w (suffix π b)) :
    ∀ U : Finset (Fin n), wsum w U ≤ P.H α U := by
  have mem (b : ℕ) (i : Fin n) : π i ∈ suffix π b ↔ b ≤ i.val := by
    simp [suffix, π.injective.eq_iff]
  have bound (b : ℕ) (hb : b ≤ n) :
      ∀ U ⊆ suffix π b, wsum w U ≤ P.H α U := by
    induction hb using Nat.decreasingInduction with
    | self =>
      intro U hU
      have heq : U = suffix π n := by
        refine Finset.Subset.antisymm hU ?_
        intro x hx
        obtain ⟨i, rfl⟩ := π.surjective x
        exact (i.isLt.not_ge ((mem n i).mp hx)).elim
      rw [heq, htight n le_rfl]
    | of_succ b hb ih =>
      intro U hU
      let j := π ⟨b, hb⟩
      have step : suffix π b = insert j (suffix π (b + 1)) := by
        ext x
        obtain ⟨i, rfl⟩ := π.surjective x
        simp only [j, Finset.mem_insert, mem, π.injective.eq_iff, Fin.ext_iff]
        omega
      rw [step] at hU
      by_cases hj : j ∈ U
      · have hu : U ∪ suffix π (b + 1) = suffix π b := by
          rw [step]
          exact Finset.Subset.antisymm
            (Finset.union_subset hU (Finset.subset_insert _ _))
            (Finset.insert_subset (Finset.mem_union_left _ hj) (Finset.subset_union_right))
        have hsub := hP α hα U (suffix π (b + 1))
        have hwadd : wsum w (U ∪ suffix π (b + 1)) + wsum w (U ∩ suffix π (b + 1)) =
            wsum w U + wsum w (suffix π (b + 1)) := Finset.sum_union_inter
        rw [hu, htight b hb.le, htight (b + 1) hb] at hsub
        rw [hu] at hwadd
        have hinter := ih (U ∩ suffix π (b + 1)) Finset.inter_subset_right
        exact le_of_add_le_add_right (hwadd.symm.le.trans ((add_le_add le_rfl hinter).trans hsub))
      · apply ih U
        intro x hx
        exact (Finset.mem_insert.mp (hU hx)).resolve_left (fun e => hj (e ▸ hx))
  intro U
  apply bound 0 (Nat.zero_le n) U
  intro x _
  obtain ⟨i, rfl⟩ := π.surjective x
  exact (mem 0 i).mpr (Nat.zero_le _)
