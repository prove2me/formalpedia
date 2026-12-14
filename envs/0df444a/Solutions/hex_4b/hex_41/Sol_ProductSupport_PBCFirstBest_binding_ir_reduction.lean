-- Prove2me | solution 1 for ProductSupport.PBCFirstBest.binding_ir_reduction
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:42:12.610886+00:00
-- url     : https://prove2.me/submissions/a3079839-09aa-4638-8f2d-3e0381ccfa3d

import Mathlib
import Definitions.hex_4b.hex_c5.Def_ProductSupport_PBCFirstBest_Model

open ProductSupport.PBCFirstBest

theorem solution (P : Params) (hS : P.Standing)
    (lam M mu v : ℝ) (hlam : 0 < lam) (hmu : lam < mu)
    (hIR : M ≤ custPayoff P lam ⟨v, mu⟩) :
    suppPayoff P lam ⟨v, mu⟩ ≤
      -M + P.r - P.cr * lam - P.r * lam / mu - P.c * mu ∧
    custPayoff P lam ⟨vBinding P lam M mu, mu⟩ = M ∧
    suppPayoff P lam ⟨vBinding P lam M mu, mu⟩ =
      -M + P.r - P.cr * lam - P.r * lam / mu - P.c * mu := by
  have splitPayoff (w : ℝ) :
      suppPayoff P lam ⟨w, mu⟩ =
        -custPayoff P lam ⟨w, mu⟩ + P.r - P.cr * lam - P.r * lam / mu - P.c * mu := by
    simp only [suppPayoff, custPayoff, uptime]
    ring
  have binding : custPayoff P lam ⟨vBinding P lam M mu, mu⟩ = M := by
    have hpos : 0 < mu := hlam.trans hmu
    have hdiff : lam - mu ≠ 0 := sub_ne_zero.mpr hmu.ne
    simp only [custPayoff, vBinding, uptime]
    field_simp
    ring
  refine ⟨?_, binding, ?_⟩
  · rw [splitPayoff]
    linarith only [hIR]
  · rw [splitPayoff, binding]
