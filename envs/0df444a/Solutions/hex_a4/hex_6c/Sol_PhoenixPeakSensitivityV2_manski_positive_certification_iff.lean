-- Prove2me | solution 1 for PhoenixPeakSensitivityV2.manski_positive_certification_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:49:44.93623+00:00
-- url     : https://prove2.me/submissions/77e7a954-8bd7-42a4-aa7e-39d5b9c1a72e

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP
import Theorems.hex_d1.hex_6f.Thm_PhoenixPeakSensitivityV2_window_envelope_attained
import Theorems.hex_2a.hex_d5.Thm_PhoenixPeakSensitivityV2_window_envelope_contains

open PhoenixPeakSensitivityV2

theorem solution (p : Nat → Int) (refSum epsLo epsHi : Int)
    (t0 W Δ : Nat) (helo : 0 ≤ epsLo) (hehi : 0 ≤ epsHi) :
    (∀ cf : Int, ∀ idx : Nat,
      refSum - epsLo ≤ cf → cf ≤ refSum + epsHi → t0 - Δ ≤ idx → idx ≤ t0 + Δ →
      0 < cf - windowSum p idx W) ↔
    windowMaxOverRadius p t0 W Δ < refSum - epsLo := by
  rcases window_envelope_attained p t0 W Δ with ⟨⟨iMax, hM1, hM2, hMeq⟩, _⟩
  constructor
  · intro hall
    have h := hall (refSum - epsLo) iMax (by omega) (by omega) hM1 hM2
    omega
  · intro hlt cf idx h1 h2 h3 h4
    have hbr := window_envelope_contains p t0 W Δ idx h3 h4
    omega
