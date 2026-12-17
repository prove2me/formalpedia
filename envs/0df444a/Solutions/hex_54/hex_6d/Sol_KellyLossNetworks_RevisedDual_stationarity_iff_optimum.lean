-- Prove2me | solution 1 for KellyLossNetworks.RevisedDual.stationarity_iff_optimum
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-07T10:02:19.645847+00:00
-- url     : https://prove2.me/submissions/ddccc0ea-bfca-4f2c-add8-da271a9430a5

import Mathlib
import Definitions.hex_44.hex_02.Def_KellyStochasticNetworks_Erlang
import Definitions.hex_87.hex_39.Def_KellyLossNetworks_RevisedDual_Problem
import Theorems.hex_bc.hex_a6.Thm_KellyLossNetworks_RevisedDual_theorem_3_7
import Theorems.hex_3f.hex_58.Thm_KellyLossNetworks_RevisedDual_fixedPoint_iff_stationarity

open KellyLossNetworks.RevisedDual in
theorem solution {J R : ℕ} (A : Fin J → Fin R → ℕ) (ν : Fin R → ℝ)
    (C : Fin J → ℕ) (hν : ∀ r, 0 < ν r) (hC : ∀ j, 1 ≤ C j) (y : Fin J → ℝ)
    (hy : ∀ j, 0 ≤ y j) :
    IsRevisedDualOptimum A ν C y ↔ StationarityConditions A ν C y := by
  obtain ⟨ys, hys, huniq, hE⟩ := theorem_3_7 A ν C hν hC
  have hfp := (fixedPoint_iff_stationarity A ν C hν hC).2 y hy
  have hIcc : ∀ j, (fun j => 1 - Real.exp (-y j)) j ∈ Set.Icc (0 : ℝ) 1 := by
    intro j
    have h1 : Real.exp (-y j) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hy j])
    have h2 := Real.exp_pos (-y j)
    exact ⟨by simp only; linarith, by simp only; linarith⟩
  rw [← hfp]
  constructor
  · intro hopt
    have := huniq y hopt
    subst this
    exact ((hE _).mpr rfl).2
  · intro hfix
    have heq := (hE _).mp ⟨hIcc, hfix⟩
    have : y = ys := by
      funext j
      have := congrFun heq j
      have h2 : Real.exp (-y j) = Real.exp (-ys j) := by linarith
      have := Real.exp_injective h2
      linarith
    rw [this]; exact hys
