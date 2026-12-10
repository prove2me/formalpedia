-- Prove2me | solution 1 for SinkhornTropicalCore.cut_balanced_potential_unique
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:07:39.737407+00:00
-- url     : https://prove2.me/submissions/253d035c-dacf-4536-a03f-7832e84d922b

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z
import Theorems.hex_dd.hex_2a.Thm_SinkhornTropicalCore_exists_max_fin_aux

open SinkhornTropicalCore

theorem solution {n : Nat} (hn : 0 < n)
    (C : Fin n → Fin n → Int) (f g : Fin n → Int)
    (hf : IsCutBalanced C f) (hg : IsCutBalanced C g) :
    ∀ i j : Fin n, f i - g i = f j - g j := by
  let d : Fin n → Int := fun k => f k - g k
  have hlast : n - 1 < n := Nat.sub_lt hn (Nat.succ_pos 0)
  obtain ⟨m, _, hmmax⟩ := exists_max_fin_aux d (n - 1) hlast
  have hall_le : ∀ k : Fin n, d k ≤ d m := fun k => hmmax k (Nat.le_sub_one_of_lt k.isLt)
  -- Show d k = d m for every k : Fin n by contradiction on the cut S = {k | d k = d m}
  have hall_eq : ∀ k : Fin n, d k = d m := by
    intro k
    by_cases hkm : d k = d m
    · exact hkm
    · exfalso
      let S : Fin n → Bool := fun x => decide (d x = d m)
      have hSm : S m = true := by simp [S]
      have hSk : S k = false := by simp [S, hkm]
      obtain ⟨Φf, hΦf_out_le, _, _, ⟨i1, j1, hSi1, hSj1, hΦf_in_eq⟩⟩ :=
        hf S ⟨m, hSm⟩ ⟨k, hSk⟩
      obtain ⟨Φg, _, ⟨i0, j0, hSi0, hSj0, hΦg_out_eq⟩, hΦg_in_le, _⟩ :=
        hg S ⟨m, hSm⟩ ⟨k, hSk⟩
      -- On outgoing edge (i0, j0): d i0 = d m > d j0, so reducedCost f < reducedCost g
      have hdi0 : d i0 = d m := of_decide_eq_true (by simpa [S] using hSi0)
      have hdj0_ne : d j0 ≠ d m := of_decide_eq_false (by simpa [S] using hSj0)
      have hdj0_lt : d j0 < d m := by have := hall_le j0; omega
      have hout_strict : reducedCost C f i0 j0 < reducedCost C g i0 j0 := by
        have hdiff : reducedCost C g i0 j0 - reducedCost C f i0 j0 = d i0 - d j0 := by
          simp only [reducedCost, d]
          omega
        omega
      have hΦf_lt_Φg : Φf < Φg := by
        have h1 : Φf ≤ reducedCost C f i0 j0 := hΦf_out_le i0 j0 hSi0 hSj0
        omega
      -- On incoming edge (i1, j1): S i1 = false (d i1 < d m), S j1 = true (d j1 = d m)
      have hdj1 : d j1 = d m := of_decide_eq_true (by simpa [S] using hSj1)
      have hdi1_ne : d i1 ≠ d m := of_decide_eq_false (by simpa [S] using hSi1)
      have hdi1_lt : d i1 < d m := by have := hall_le i1; omega
      have hin_strict : reducedCost C g i1 j1 < reducedCost C f i1 j1 := by
        have hdiff : reducedCost C f i1 j1 - reducedCost C g i1 j1 = d j1 - d i1 := by
          simp only [reducedCost, d]
          omega
        omega
      have hΦg_lt_Φf : Φg < Φf := by
        have h2 : Φg ≤ reducedCost C g i1 j1 := hΦg_in_le i1 j1 hSi1 hSj1
        omega
      omega
  intro i j
  have hi := hall_eq i
  have hj := hall_eq j
  exact hi.trans hj.symm
