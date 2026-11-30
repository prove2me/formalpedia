-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS22.kkt_region
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:01:34.148066+00:00
-- url     : https://prove2.me/submissions/79cf5b54-29ea-4d1d-a332-890312328ab0

import Theorems.hex_13.hex_72.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_lemma_4_3
import Definitions.hex_72.hex_19.Def_NetworkEquilibriumCLS_LinearNash_KKT2DPromise

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.FGHS22

theorem solution (I : AbsInst) (hI : I.Valid) (z : Fin 2 → ℝ) (ε : ℝ) (hε : ε ≤ 1 / 100)
    (hk : BoxSigns (fun i : Fin 2 => if i = 0 then gridFx I.gridD I.N (I.N * z 0) (I.N * z 1)
      else gridFy I.gridD I.N (I.N * z 0) (I.N * z 1)) z ε) :
    I.CellInRegion (cellIdx I.N (I.N * z 0)) (cellIdx I.N (I.N * z 1)) := by
  obtain ⟨hc, hs⟩ := hk
  obtain ⟨p0, q0⟩ := hs 0
  obtain ⟨p1, q1⟩ := hs 1
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 from by decide] at p0 q0 p1 q1
  obtain ⟨a0, b0⟩ := hc 0
  obtain ⟨a1, b1⟩ := hc 1
  have hN : (0 : ℝ) ≤ I.N := Nat.cast_nonneg _
  apply lemma_4_3 I hI
  · exact mul_nonneg hN a0
  · nlinarith
  · exact mul_nonneg hN a1
  · nlinarith
  · intro h
    have : 0 < z 0 := by
      by_contra hn; have hn := not_lt.mp hn; nlinarith
    linarith [p0 this]
  · intro h
    have : z 0 < 1 := by
      by_contra hn; have hn := not_lt.mp hn; nlinarith
    linarith [q0 this]
  · intro h
    have : 0 < z 1 := by
      by_contra hn; have hn := not_lt.mp hn; nlinarith
    linarith [p1 this]
  · intro h
    have : z 1 < 1 := by
      by_contra hn; have hn := not_lt.mp hn; nlinarith
    linarith [q1 this]
