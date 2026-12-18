-- Prove2me | solution 1 for KidneyCore.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:13:04.698656+00:00
-- url     : https://prove2.me/submissions/0b1e3f2b-f4a2-49d4-9df7-6801b488abd8

import Theorems.hex_9c.hex_31.Thm_KidneyCore_lemma_2
import Theorems.hex_61.hex_04.Thm_KidneyCore_pairwise_rounding
import Theorems.hex_d3.hex_f1.Thm_KidneyCore_core_of_rounding
import Theorems.hex_ee.hex_51.Thm_KidneyCore_paretoCore_of_core

open KidneyCore

/-- In a bipartite mutual-compatibility graph there is no odd cycle. -/
theorem KidneyCoreAux.no_oddCycle_of_bipartite {V : Type*} {G : CompatibilityGraph V}
    (hb : MutualGraphBipartite G) (C : MutualOddCycle G) : False := by
  obtain ⟨color, hcol⟩ := hb
  have hL : 0 < C.length := by have := C.length_ge_three; omega
  have key : ∀ j (hj : j < C.length),
      color (C.vertex ⟨j, hj⟩) = (if j % 2 = 0 then color (C.vertex ⟨0, hL⟩)
        else !color (C.vertex ⟨0, hL⟩)) := by
    intro j
    induction j with
    | zero => intro hj; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have hm := hcol _ _ (C.compatible ⟨j, by omega⟩)
      have hs : cyclicSucc hL ⟨j, by omega⟩ = ⟨j + 1, hj⟩ := by
        simp [cyclicSucc, Nat.mod_eq_of_lt hj]
      rw [hs] at hm
      rcases Nat.mod_two_eq_zero_or_one j with h | h
      · have : (j + 1) % 2 = 1 := by omega
        rw [if_pos h] at h1
        rw [if_neg (by omega)]
        revert hm h1
        cases color (C.vertex ⟨j + 1, hj⟩) <;> cases color (C.vertex ⟨j, by omega⟩) <;>
          cases color (C.vertex ⟨0, hL⟩) <;> simp
      · have : (j + 1) % 2 = 0 := by omega
        rw [if_neg (by omega)] at h1
        rw [if_pos this]
        revert hm h1
        cases color (C.vertex ⟨j + 1, hj⟩) <;> cases color (C.vertex ⟨j, by omega⟩) <;>
          cases color (C.vertex ⟨0, hL⟩) <;> simp
  obtain ⟨k, hk⟩ := C.odd_length
  have hlast := key (C.length - 1) (by omega)
  have heven : (C.length - 1) % 2 = 0 := by omega
  rw [if_pos heven] at hlast
  have hm := hcol _ _ (C.compatible ⟨C.length - 1, by omega⟩)
  have hs : cyclicSucc (by omega) ⟨C.length - 1, by omega⟩ = (⟨0, hL⟩ : Fin C.length) := by
    simp only [cyclicSucc, Fin.mk.injEq]
    rw [show C.length - 1 + 1 = C.length by omega, Nat.mod_self]
  rw [hs] at hm
  exact hm hlast

theorem KidneyCoreAux.oddCycleNumber_zero_of_bipartite {V : Type*} {G : CompatibilityGraph V}
    (hb : MutualGraphBipartite G) : IsIndependentOddCycleNumber G 0 := by
  refine ⟨⟨⟨0, Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩, rfl⟩, fun F => ?_⟩
  by_contra h
  exact KidneyCoreAux.no_oddCycle_of_bipartite hb (F.cycle ⟨0, by omega⟩)

theorem solution {Org V : Type*} [Fintype Org] [Fintype V]
    (E : Economy Org V) (hE : E.WellFormed) (ν : ℕ)
    (hpairwise : E.graph.cycleBound = 2)
    (hν : IsIndependentOddCycleNumber E.graph ν) :
    HasParetoSupplementedCoreAtMost E ν ∧
      (MutualGraphBipartite E.graph → HasParetoSupplementedCoreAtMost E 0) := by
  obtain ⟨y, hy, hcore⟩ := lemma_2 E hE
  have key : ∀ n, IsIndependentOddCycleNumber E.graph n → HasParetoSupplementedCoreAtMost E n := by
    intro n hn
    obtain ⟨X, hX⟩ := pairwise_rounding E hpairwise y hy n hn
    exact paretoCore_of_core E n (core_of_rounding E y hy hcore X n hX)
  exact ⟨key ν hν, fun hb => key 0 (KidneyCoreAux.oddCycleNumber_zero_of_bipartite hb)⟩
