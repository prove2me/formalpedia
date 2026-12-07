-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.largest_mechanism_root_exists_and_tail_positive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:00:40.7299+00:00
-- url     : https://prove2.me/submissions/e96136da-8cfb-4a9a-b54a-0b56afec99c6

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.NNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)

theorem solution (T : Mechanism.Parameters) (hkill : T.killing = 0)
    (hg : MechanismGrows T) :
    ∃ r : Time, Mechanism.psi T r = 0 ∧
      Progeny.rightmostRoot (Mechanism.psi T) = (r : Mass) ∧
      ∀ θ : Time, r < θ → 0 < Mechanism.psi T θ := by
  let ψ := Mechanism.psi T
  have hψ := (Kyprianou.Ch10.Grey.branching_psi_continuous_convex T).2.1
  have h0 : ψ 0 = 0 := by simp [ψ,Mechanism.psi,Mechanism.jumpIntegrand,hkill]
  obtain ⟨A,hA⟩ := eventually_atTop.mp (hg.eventually_gt_atTop 0)
  let S := {θ : Time | ψ θ = 0}
  have hS0 : S.Nonempty := ⟨0,h0⟩
  have hSC : IsClosed S := isClosed_eq hψ continuous_const
  have hSA : S ⊆ Icc (0 : Time) A := by
    intro θ hθ
    refine ⟨zero_le,?_⟩
    by_contra! hn
    exact (hA θ hn.le).ne' hθ
  have hcomp : IsCompact S := isCompact_Icc.of_isClosed_subset hSC hSA
  obtain ⟨r,hr⟩ := hcomp.exists_isGreatest hS0
  refine ⟨r,hr.1, ?_, ?_⟩
  · apply le_antisymm
    · apply sSup_le
      rintro _ ⟨θ,hθ,rfl⟩
      exact ENNReal.coe_le_coe.mpr (hr.2 hθ)
    · exact le_sSup ⟨r,hr.1,rfl⟩
  · intro θ hθ
    by_contra! hn
    let B := max A θ
    have hB := hA B (le_max_left _ _)
    obtain ⟨b,hb,hbz⟩ := intermediate_value_Icc (le_max_right A θ) hψ.continuousOn
      (show (0 : ℝ) ∈ Icc (ψ θ) (ψ B) from ⟨hn,hB.le⟩)
    exact (not_lt_of_ge (hr.2 hbz)) (hθ.trans_le hb.1)
