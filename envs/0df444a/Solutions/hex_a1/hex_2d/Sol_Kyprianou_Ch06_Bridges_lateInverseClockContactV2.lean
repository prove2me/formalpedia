-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.lateInverseClockContactV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:27:45.723755+00:00
-- url     : https://prove2.me/submissions/11ab5f86-1a1f-40bb-8522-1d40e2d7e819

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Kyprianou.Ch06
open scoped NNReal
set_option autoImplicit false

/-- First strict increase is a contact if the clock is locally constant to
the right off the contact set and cannot jump upward away from contact. -/
theorem solution {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega) (n r : NNReal)
    (hm : Monotone (fun t => L t w))
    (hr : excursionInverseClockV2 L (L n w) w = (r : WithTop NNReal))
    (hRight : ∀ t, X t w ≠ runningMaximum X t w →
      ∃ u : NNReal, t < u ∧ L u w = L t w)
    (hJump : ∀ t, n ≤ t → X t w ≠ runningMaximum X t w →
      (∀ v, v < t → L v w ≤ L n w) → L t w ≤ L n w) :
    X r w = runningMaximum X r w := by
  by_contra hn
  have hnr : n ≤ r := by
    have hle : (n : WithTop NNReal) ≤ excursionInverseClockV2 L (L n w) w := by
      unfold excursionInverseClockV2
      apply le_sInf
      rintro _ ⟨v, hv, rfl⟩
      exact WithTop.coe_le_coe.mpr (le_of_not_gt (fun hvn =>
        (not_lt_of_ge (hm hvn.le)) hv))
    rw [hr] at hle
    exact WithTop.coe_le_coe.mp hle
  have hbefore (v : NNReal) (hv : v < r) : L v w ≤ L n w := by
    by_contra! h
    have hle : excursionInverseClockV2 L (L n w) w ≤ (v : WithTop NNReal) :=
      sInf_le ⟨v, h, rfl⟩
    rw [hr] at hle
    exact (not_le_of_gt hv) (WithTop.coe_le_coe.mp hle)
  have hle := hJump r hnr hn hbefore
  obtain ⟨u, hu, hclock⟩ := hRight r hn
  have ht : excursionInverseClockV2 L (L n w) w < (u : WithTop NNReal) := by
    rw [hr]
    exact WithTop.coe_lt_coe.mpr hu
  obtain ⟨_, ⟨v, hv, rfl⟩, hvu⟩ := sInf_lt_iff.mp ht
  exact (not_lt_of_ge ((hm (WithTop.coe_lt_coe.mp hvu).le).trans
    (by simpa only [hclock] using hle))) hv
