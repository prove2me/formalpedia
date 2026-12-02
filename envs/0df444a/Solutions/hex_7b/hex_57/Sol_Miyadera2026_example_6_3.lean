-- Prove2me | solution 1 for Miyadera2026.example_6_3
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:15:52.67969+00:00
-- url     : https://prove2.me/submissions/33514739-e123-4cd0-8a95-8cb5de51e428

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
open Miyadera2026 Finset

theorem solution (i : Fin 6) (h : ℤ → ℤ)
    (hh : IsH 11 (Fin.castLE (by norm_num) i) h) :
    ![h 0, h 2, h 4] =
      (![![52, 23, 1], ![22, 11, 1], ![-10, -7, -1], ![22, 13, 1], ![16, 7, 1], ![4, 1, -1]] i) ∧
    ∀ k : ℤ, 0 ≤ k → k ≠ 0 → k ≠ 2 → k ≠ 4 → h k = 0 := by
  have hbad : (adm 11).filter (fun ε => 5 < surplus ε) = ∅ := by decide
  have hs : ∀ ε ∈ adm 11, surplus ε ≤ 5 := by
    intro ε hε
    by_contra hn
    have hm : ε ∈ (adm 11).filter (fun ε => 5 < surplus ε) :=
      Finset.mem_filter.mpr ⟨hε, by omega⟩
    simpa [hbad] using hm
  have hg0 (k : ℤ) (hk : 5 < k) : gcoef 11 (Fin.castLE (by norm_num) i) k = 0 := by
    unfold gcoef
    apply Finset.sum_eq_zero
    intro ε hε
    obtain ⟨hmem, heq⟩ := Finset.mem_filter.mp hε
    have := hs ε hmem
    omega
  have htail (k : ℤ) (hk : 5 ≤ k) : h k = 0 := by
    obtain ⟨N, hN⟩ := hh.1
    have hshift (j : ℕ) : h k = h (k + 2 * (j : ℤ)) := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hr := hh.2.2 (k + 2 * (j : ℤ) + 1)
        rw [hg0 _ (by omega)] at hr
        have ha : k + 2 * (j : ℤ) + 1 - 1 = k + 2 * (j : ℤ) := by omega
        have hb : k + 2 * (j : ℤ) + 1 + 1 = k + 2 * ((j + 1 : ℕ) : ℤ) := by omega
        rw [ha, hb] at hr
        exact ih.trans (sub_eq_zero.mp hr.symm)
    have hb : (N : ℤ) < |k + 2 * ((N + 1 : ℕ) : ℤ)| := by
      rw [abs_of_nonneg (by omega)]
      omega
    exact (hshift (N + 1)).trans (hN _ hb)
  have hcoeff : ∀ j : Fin 6,
      gcoef 11 (Fin.castLE (by norm_num) j) 1 = ![29, 11, -3, 9, 9, 3] j ∧
      gcoef 11 (Fin.castLE (by norm_num) j) 2 = 0 ∧
      gcoef 11 (Fin.castLE (by norm_num) j) 3 = ![22, 10, -6, 12, 6, 2] j ∧
      gcoef 11 (Fin.castLE (by norm_num) j) 4 = 0 ∧
      gcoef 11 (Fin.castLE (by norm_num) j) 5 = ![1, 1, -1, 1, 1, -1] j := by decide
  obtain ⟨hg1, hg2, hg3, hg4, hg5⟩ := hcoeff i
  have e1 := hh.2.2 1
  have e2 := hh.2.2 2
  have e3 := hh.2.2 3
  have e4 := hh.2.2 4
  have e5 := hh.2.2 5
  rw [hg1] at e1
  rw [hg2] at e2
  rw [hg3] at e3
  rw [hg4] at e4
  rw [hg5] at e5
  norm_num at e1 e2 e3 e4 e5
  have ht5 := htail 5 (by norm_num)
  have ht6 := htail 6 (by norm_num)
  constructor
  · fin_cases i <;> ext j <;> fin_cases j <;> norm_num at * <;> omega
  · intro k hk hk0 hk2 hk4
    have hc : k = 1 ∨ k = 3 ∨ 5 ≤ k := by omega
    rcases hc with rfl | rfl | hk5
    · omega
    · omega
    · exact htail k hk5
