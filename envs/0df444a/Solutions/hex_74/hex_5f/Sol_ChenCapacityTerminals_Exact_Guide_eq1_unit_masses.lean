-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Guide.eq1_unit_masses
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:36:12.796941+00:00
-- url     : https://prove2.me/submissions/40f10167-33ff-4ae9-807c-9af9f35b8a30

import Theorems.hex_27.hex_5f.Thm_ChenCapacityTerminals_Exact_Guide_eq2_from_entry_count

set_option autoImplicit false

open ChenCapacityTerminals.Exact.Guide

theorem solution (n d K : ℕ) (hd : 1 ≤ d) (hK : K ≤ Nat.log 2 n)
    (L fX sizeX Ncomp : ℝ) (hL : 0 < L) (hf : 0 ≤ fX)
    -- unit masses with separator threshold t = d: each component of T[X] has at most d vertices
    (hmass : sizeX ≤ d * Ncomp)
    -- Lemma 2.3 with τ = L/(4d)
    (hcount : Ncomp ≤ (1 + K) * fX / (L / (4 * d))) :
    -- Eq. (1): f(X) ≥ L |X| / (4 d² (3 + ⌈log₂ n⌉)), i.e. f(X) ≥ L / O(d² log n) · |X|
    L * sizeX / (4 * d ^ 2 * (3 + Nat.clog 2 n)) ≤ fX := by
  have h := (eq2_from_entry_count n d K hd hK L d fX sizeX Ncomp hL (by positivity) hf hmass
    hcount).2
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : (0 : ℝ) < 4 * d ^ 2 * (3 + Nat.clog 2 n) := by positivity
  rw [div_le_iff₀ hpos]
  rw [le_div_iff₀ hL] at h
  nlinarith
