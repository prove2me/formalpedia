-- Prove2me | solution 1 for stableLaplaceExtendedSlopeIsZeroV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:09:23.058408+00:00
-- url     : https://prove2.me/submissions/e2cf87a4-768d-4e90-9586-67579618bb93

import Mathlib.Topology.Order.WithTop
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic
open Filter Set
open scoped Topology
set_option autoImplicit false

theorem solution
    (psi : ℝ → ℝ) (alpha c : ℝ) (ha : 1 < alpha)
    (hf : ∀ theta : ℝ, 0 ≤ theta → psi theta = c * theta ^ alpha)
    (d : WithBot ℝ)
    (hd : Tendsto (fun theta : ℝ => (((psi theta - psi 0) / theta : ℝ) : WithBot ℝ))
      (nhdsWithin 0 (Ioi 0)) (nhds d)) : d = (0 : WithBot ℝ) := by
  have hpos : 0 < alpha - 1 := sub_pos.mpr ha
  have hpsi0 : psi 0 = 0 := by rw [hf 0 le_rfl, Real.zero_rpow (ne_of_gt (by linarith : 0 < alpha)), mul_zero]
  have hc : ContinuousAt (fun theta : ℝ => c * theta ^ (alpha - 1)) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 (alpha-1) (Or.inr hpos.le))
  have ht : Tendsto (fun theta : ℝ => c * theta ^ (alpha - 1))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have z : c * (0:ℝ) ^ (alpha-1) = 0 := by rw [Real.zero_rpow (ne_of_gt hpos), mul_zero]
    simpa only [z] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hct : Continuous (fun x : ℝ => (x : WithBot ℝ)) := WithBot.continuous_coe
  have hto := (hct.continuousAt (x := (0:ℝ))).tendsto.comp ht
  have he : (fun theta : ℝ => (↑((psi theta - psi 0) / theta) : WithBot ℝ)) =ᶠ[nhdsWithin 0 (Ioi 0)]
      (fun theta : ℝ => (↑(c * theta ^ (alpha-1)) : WithBot ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with theta htheta
    have hp : 0 < theta := htheta
    rw [hf theta hp.le,hpsi0,sub_zero,mul_div_assoc, Real.rpow_sub hp, Real.rpow_one]
  exact tendsto_nhds_unique hd (hto.congr' he.symm)
