-- Prove2me | solution 1 for OffPlatformThreats.Leakage.g2_strictly_increasing_in_n
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T17:42:11.312087+00:00
-- url     : https://prove2.me/submissions/8acc3a55-e424-44ff-aa93-752f63aea8ac

import Mathlib
import Definitions.hex_11.hex_1e.Def_OffPlatformThreats_Leakage_Market
import Definitions.hex_af.hex_73.Def_OffPlatformThreats_Leakage_g2

open OffPlatformThreats.Leakage

/-- On `n > 0`, `g2 = µ v (s - 1)/(s + 1)` with `s = √(1 + n v/(cφ))`. -/
lemma g2_eq_s (m : Market) (hc : 0 < m.c) (hphi : 0 < m.phi) (v : ℝ) (hv : 0 < v)
    (n : ℝ) (hn : 0 < n) :
    g2 m n v = m.mu * v * (Real.sqrt (1 + n * v / (m.c * m.phi)) - 1) /
      (Real.sqrt (1 + n * v / (m.c * m.phi)) + 1) := by
  have hcp : 0 < m.c * m.phi := mul_pos hc hphi
  set s := Real.sqrt (1 + n * v / (m.c * m.phi)) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = 1 + n * v / (m.c * m.phi) :=
    Real.sq_sqrt (by positivity)
  have key : m.c * m.phi * (s ^ 2 - 1) = n * v := by
    rw [hsq]; field_simp; ring
  unfold g2
  rw [← hs, div_mul_eq_mul_div, div_eq_div_iff hn.ne' (by positivity)]
  linear_combination (m.mu * (s - 1)) * key

theorem solution (m : OffPlatformThreats.Leakage.Market) (hc : 0 < m.c) (hphi : 0 < m.phi)
    (hmu : 0 < m.mu) (v : ℝ) (hv : 0 < v) :
    StrictMonoOn (fun n : ℝ => OffPlatformThreats.Leakage.g2 m n v) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx : (0 : ℝ) < x := hx
  have hy : (0 : ℝ) < y := hy
  simp only
  rw [g2_eq_s m hc hphi v hv x hx, g2_eq_s m hc hphi v hv y hy]
  have hcp : 0 < m.c * m.phi := mul_pos hc hphi
  have hlt : Real.sqrt (1 + x * v / (m.c * m.phi)) < Real.sqrt (1 + y * v / (m.c * m.phi)) := by
    apply Real.sqrt_lt_sqrt (by positivity)
    gcongr
  set a := Real.sqrt (1 + x * v / (m.c * m.phi))
  set b := Real.sqrt (1 + y * v / (m.c * m.phi))
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hmv : 0 < m.mu * v := mul_pos hmu hv
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hmv (sub_pos.mpr hlt)]
