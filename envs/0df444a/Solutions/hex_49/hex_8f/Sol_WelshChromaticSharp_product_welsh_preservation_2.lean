-- Prove2me | solution 2 for WelshChromaticSharp.product_welsh_preservation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:09:29.660671+00:00
-- url     : https://prove2.me/submissions/ffd8ee3c-2cb6-4b9e-9b72-251c21a26ff2

import Definitions.hex_66.hex_96.Def_WelshChromaticSharp_9F4V5T
import Theorems.hex_f1.hex_20.Thm_WelshChromaticSharp_int_sq_nonneg

open WelshChromaticSharp

theorem solution (fm f0 fp gm g0 gp : Int) :
    ((f0 * g0) * (f0 * g0) - (fm * gm) * (fp * gp) =
      (f0 * f0) * (g0 * g0 - gm * gp) + (gm * gp) * (f0 * f0 - fm * fp)) ∧
    (0 ≤ gm * gp → 0 ≤ f0 * f0 - fm * fp → 0 ≤ g0 * g0 - gm * gp →
      0 ≤ (f0 * g0) * (f0 * g0) - (fm * gm) * (fp * gp)) := by
  have hId : (f0 * g0) * (f0 * g0) - (fm * gm) * (fp * gp) =
      (f0 * f0) * (g0 * g0 - gm * gp) + (gm * gp) * (f0 * f0 - fm * fp) := by
    have h1 : (f0 * g0) * (f0 * g0) = (f0 * f0) * (g0 * g0) := by ac_rfl
    have h2 : (fm * gm) * (fp * gp) = (gm * gp) * (fm * fp) := by ac_rfl
    have h3 : (f0 * f0) * (gm * gp) = (gm * gp) * (f0 * f0) := by ac_rfl
    rw [h1, h2, Int.mul_sub, Int.mul_sub, h3]
    omega
  refine ⟨hId, ?_⟩
  intro hgp hdf hdg
  rw [hId]
  have hA : 0 ≤ (f0 * f0) * (g0 * g0 - gm * gp) := Int.mul_nonneg (int_sq_nonneg f0) hdg
  have hB : 0 ≤ (gm * gp) * (f0 * f0 - fm * fp) := Int.mul_nonneg hgp hdf
  omega
