-- Prove2me | solution 1 for O3.anchor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:45:48.990578+00:00
-- url     : https://prove2.me/submissions/dd83cdd3-7812-492c-993f-f15cfffc920e

import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Theorems.hex_18.hex_58.Thm_O3_anchorScaleCap_le_logCeil
import Theorems.hex_5f.hex_2e.Thm_O3_anchor_cap_test_passes
import Theorems.hex_d9.hex_f8.Thm_O3_anchor_radius_le_two_minimizerDistance
import Theorems.hex_71.hex_e0.Thm_O3_runAnchor_some_add_fuel
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_5d.hex_1c.Thm_O3_anchorScaleCap_dominates
import Theorems.hex_66.hex_6d.Thm_O3_anchorScaleCap_lt_two_mul
import Theorems.hex_49.hex_ec.Thm_O3_anchorScale_mono
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_3d.hex_a1.Thm_O3_runAnchor_acceptsBy
import Theorems.hex_a3.hex_c1.Thm_O3_runAnchor_callCount_le
import Theorems.hex_1d.hex_4d.Thm_O3_runAnchor_epoch_lt
import Theorems.hex_0c.hex_ce.Thm_O3_runAnchor_result_valid
import Theorems.hex_26.hex_50.Thm_O3_runAnchor_traceExact
import Theorems.hex_0e.hex_5d.Thm_O3_secantScale_le
import Theorems.hex_59.hex_a5.Thm_O3_traceExact_nil
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open O3
open Stage3Anchor
namespace O3
theorem _root_.solution : AnchorStatement := by
  intro p d P
  dsimp only
  let cfg := P.anchorConfig
  let N := Nat.ceil (Real.logb 2 (P.L / P.M0))
  intro hGeps
  have hGpos : 0 < cfg.G := P.eps_pos.trans hGeps
  have hM0 : 0 < P.M0 := P.secant.2.2.2
  have hM0L : P.M0 ≤ P.L := by
    have hsec := secantScale_le (p := p) (q := conjugateExponent p)
      (L := P.L) P.smooth P.secant.1
    calc
      P.M0 = lpNorm (conjugateExponent p) (P.grad P.z0 - P.grad P.x0) /
          lpNorm p (P.z0 - P.x0) := P.secant.2.2.1
      _ = secantScale p (conjugateExponent p) P.grad P.x0 P.z0 := rfl
      _ ≤ P.L := hsec
  let cap := anchorScaleCap P.M0 P.L hM0
  have hcapN : cap ≤ N := by
    exact anchorScaleCap_le_logCeil hM0 P.L_pos
  have hcapPass :
      let D := anchorRadius cfg.G cfg.M₀ cap
      let y := anchorProbePoint cfg.q cfg.x₀ cfg.g₀ cfg.G cfg.M₀ cap
      P.oracle.value y ≤ cfg.f₀ - cfg.G * D / 2 := by
    apply anchor_cap_test_passes P
    · exact hGpos
    · exact anchorScaleCap_dominates hM0
  obtain ⟨result, hrunCap⟩ :=
    runAnchor_acceptsBy P.oracle cfg 0 cap [] (by simpa using hcapPass)
  have hrun : runAnchor P.oracle cfg (1 + N) 0 [] = some result := by
    have hext := runAnchor_some_add_fuel P.oracle cfg hrunCap (N - cap)
    have harith : cap + 1 + (N - cap) = 1 + N := by omega
    rwa [harith] at hext
  have hvalid := runAnchor_result_valid P.oracle cfg hrunCap
  have hepoch : result.epoch ≤ cap := by
    have he := runAnchor_epoch_lt P.oracle cfg hrunCap
    omega
  have hscale : result.acceptedScale < 2 * P.L := by
    rw [hvalid.1]
    exact (anchorScale_mono hM0.le hepoch).trans_lt
      (anchorScaleCap_lt_two_mul hM0 hM0L)
  have haccept : AnchorTest P.f P.x0 cfg.G result.acceptedRadius
      result.acceptedPoint := by
    exact hvalid.2.2.2
  have hradius : result.acceptedRadius ≤ 2 * P.radius := by
    apply anchor_radius_le_two_minimizerDistance P hGpos
    exact haccept
  have hcount : result.observations.length ≤ 1 + N := by
    have hc := runAnchor_callCount_le P.oracle cfg hrunCap
    simp only [List.length_nil, zero_add] at hc
    omega
  have htrace : TraceExact P.oracle result.observations :=
    runAnchor_traceExact P.oracle cfg (traceExact_nil P.oracle) hrunCap
  refine ⟨result, hrun, hvalid.1, ?_, hvalid.2.2.1, haccept,
    hscale, hradius, hcount, htrace⟩
  rw [hvalid.2.1, hvalid.1]
  rfl
end O3
