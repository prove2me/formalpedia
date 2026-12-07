-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.killed_driver_upper_clock_eq_truncated_strict_entry
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T11:36:11.732428+00:00
-- url     : https://prove2.me/submissions/8cd0267a-4886-4c82-a448-eaf4133357a2

import Theorems.hex_0c.hex_2e.Thm_Kyprianou_Ch10_ProgenyClock_strict_lifetime_truncated_infimum
import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (upcross)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3)
theorem solution
    {Ω : Type*} (X : Time → Ω → ℝ) (life : Ω → Mass) (w : Ω) (a : ℝ) :
    sInf ((fun u : Time => (u : Mass)) '' {u : Time |
      ∃ v : ℝ, Killing.atLifetime X life u w = some v ∧ a < v}) =
    (let τ := sInf {t : Mass | t ≠ ⊤ ∧ a < X t.toNNReal w}
     if τ < life w then τ else ⊤) := by
  let S : Set Mass := {t | t ≠ ⊤ ∧ a < X t.toNNReal w}
  have hSet : ((fun u : Time => (u : Mass)) '' {u : Time |
      ∃ v : ℝ, Killing.atLifetime X life u w = some v ∧ a < v}) = S ∩ Iio (life w) := by
    ext t
    constructor
    · rintro ⟨u,⟨v,hv,ha⟩,rfl⟩
      have hl : (u : Mass) < life w := by
        by_contra! h
        simp [Killing.atLifetime,not_lt.mpr h] at hv
      have he : X u w = v := by simpa [Killing.atLifetime,hl] using hv
      exact ⟨⟨ENNReal.coe_ne_top,by simpa only [ENNReal.toNNReal_coe,he] using ha⟩,hl⟩
    · rintro ⟨⟨ht,ha⟩,hl⟩
      refine ⟨t.toNNReal,⟨X t.toNNReal w,?_,ha⟩,ENNReal.coe_toNNReal ht⟩
      have hu : (t.toNNReal : Mass) < life w := by simpa only [ENNReal.coe_toNNReal ht] using (show t < life w from hl)
      simp [Killing.atLifetime,hu]
  rw [hSet]
  exact Kyprianou.Ch10.ProgenyClock.strict_lifetime_truncated_infimum S (life w)

