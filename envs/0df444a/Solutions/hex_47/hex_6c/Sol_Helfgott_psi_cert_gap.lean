-- Prove2me | solution 1 for Helfgott.psi_cert_gap
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T11:55:23.222173+00:00
-- url     : https://prove2.me/submissions/7cb905cc-4531-4fa8-8987-671cdda1bb4c

import Mathlib
import Definitions.hex_eb.hex_90.Def_Helfgott_PZL6_40
import Theorems.hex_c9.hex_c0.Thm_Helfgott_psi_chain_book
open PsiFinite
set_option maxHeartbeats 800000

theorem solution {x : ℝ} (h₁ : 1500 ≤ x) (h₂ : x ≤ 10 ^ 10) :
    |Chebyshev.psi x - x| ≤ (4 / 5 : ℝ) * Real.sqrt x := by
  by_cases h : x < 10000
  · exact small_four_fifths h₁ h
  · have hc := (Helfgott.psi_chain_book encl_tenK).2
    have hx1 : (10000 : ℝ) ≤ x := by push_cast; linarith
    have hx2 : x ≤ (10000000000 : ℝ) := by push_cast; linarith
    have hb := hc x hx1 hx2
    simpa using hb
