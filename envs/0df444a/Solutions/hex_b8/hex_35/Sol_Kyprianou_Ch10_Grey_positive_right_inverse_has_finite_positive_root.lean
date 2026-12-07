-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.positive_right_inverse_has_finite_positive_root
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:27:24.544473+00:00
-- url     : https://prove2.me/submissions/e4740b03-bb00-4fe4-a92d-74312df98621

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Theorems.hex_e1.hex_81.Thm_Kyprianou_Ch10_Grey_positive_root_equals_right_inverse
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)

theorem solution (T : Mechanism.Parameters) (hk : T.killing = 0)
    (hg : MechanismGrows T) (q : Time) (hq : 0 < q) :
    ∃ r : Time, 0 < r ∧ Mechanism.psi T r = (q : ℝ) ∧
      Progeny.rightInverse (Mechanism.psi T) q = (r : Mass) := by
  have h0 : Mechanism.psi T 0 = 0 := by simp [Mechanism.psi,Mechanism.jumpIntegrand,hk]
  have hcv := (Kyprianou.Ch10.Grey.branching_psi_continuous_convex T).2.1
  obtain ⟨b,hb⟩ := (hg.eventually_ge_atTop (q : ℝ)).exists
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  obtain ⟨r,hr,hrq⟩ := intermediate_value_Icc (show (0 : Time) ≤ b from zero_le)
    hcv.continuousOn (show (q : ℝ) ∈ Icc (Mechanism.psi T 0) (Mechanism.psi T b) from
      ⟨by rw [h0]; exact hq0.le,hb⟩)
  have hr0 : 0 < r := by
    by_contra! H
    have he : r = 0 := le_antisymm H zero_le
    rw [he,h0] at hrq
    exact hq0.ne' hrq.symm
  exact ⟨r,hr0,hrq,Kyprianou.Ch10.Grey.positive_root_equals_right_inverse T hk q r hq hrq⟩
