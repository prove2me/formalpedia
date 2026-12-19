-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.le_max_endpoints_of_critical_second_positive
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T01:40:56.662845+00:00
-- url     : https://prove2.me/submissions/8d7f1939-1b36-458f-9dfb-78db28f90cc7

import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Topology.Order.Compact

open Set Filter
open scoped Topology

theorem solution {f : ℝ → ℝ} {a b t : ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hsecond : ∀ x ∈ Ioo a b, deriv f x = 0 → 0 < deriv (deriv f) x)
    (ht : t ∈ Icc a b) : f t ≤ max (f a) (f b) := by
  by_contra hnot
  have hbig : max (f a) (f b) < f t := lt_of_not_ge hnot
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ht⟩ hf
  have ham : a < m := by
    by_contra hn
    have he : m = a := le_antisymm (le_of_not_gt hn) hm.1
    have hh := hmax ht
    rw [he] at hh
    exact (not_lt_of_ge (hh.trans (le_max_left _ _))) hbig
  have hmb : m < b := by
    by_contra hn
    have he : m = b := le_antisymm hm.2 (le_of_not_gt hn)
    have hh := hmax ht
    rw [he] at hh
    exact (not_lt_of_ge (hh.trans (le_max_right _ _))) hbig
  have hnb : Icc a b ∈ 𝓝 m := Icc_mem_nhds ham hmb
  have hcm : ContinuousAt f m := hf.continuousAt hnb
  have hmaxloc : IsLocalMax f m := hmax.isLocalMax hnb
  have hz : deriv f m = 0 := hmaxloc.deriv_eq_zero
  have hpos := hsecond m ⟨ham, hmb⟩ hz
  have hminloc : IsLocalMin f m := isLocalMin_of_deriv_deriv_pos hpos hz hcm
  have he : f =ᶠ[𝓝 m] (fun _ => f m) := by
    filter_upwards [hmaxloc, hminloc] with x hmaxx hminx
    exact le_antisymm hmaxx hminx
  have hd : deriv f =ᶠ[𝓝 m] (fun _ => 0) := by simpa using he.deriv
  have hz2 : deriv (deriv f) m = 0 := by simpa using hd.deriv_eq
  exact (ne_of_gt hpos) hz2
