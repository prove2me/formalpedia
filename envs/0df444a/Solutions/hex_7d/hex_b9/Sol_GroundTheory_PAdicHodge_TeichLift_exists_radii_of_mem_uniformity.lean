-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_radii_of_mem_uniformity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:09:16.777846+00:00
-- url     : https://prove2.me/submissions/ad2389d2-cadd-44e4-b30a-737f5381118a

import Mathlib
import Definitions.hex_62.hex_bb.Def_GroundTheory_PAdicHodge_ExtRobbaUntilt
import Definitions.hex_2e.hex_1b.Def_GroundTheory_PAdicHodge_ExtRobbaComplete
import Definitions.hex_68.hex_b4.Def_GroundTheory_PAdicHodge_ExtRobbaPointEval
import Theorems.hex_fd.hex_2b.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_sub
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1} (hr : T.ptRad ξ ≤ ρ0)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {W : Set (T.RobbaExt ρ0 × T.RobbaExt ρ0)}
    (hW : W ∈ uniformity (T.RobbaExt ρ0)) :
    ∃ I : Set (Set.Ioc (0 : ℝ) ρ0), I.Finite ∧ ∃ ε : Set.Ioc (0 : ℝ) ρ0 → ℝ, (∀ i, 0 < ε i) ∧
      ∀ u v : T.RobbaExt ρ0, (∀ i ∈ I, T.extNorm ρ0 i (u - v) < ε i) → (u, v) ∈ W := by
  classical
  obtain ⟨W', ⟨hW'u, hW'c⟩, hW'W⟩ := (uniformity_hasBasis_closed.mem_iff).1 hW
  have hU := Filter.mem_map.1 ((Completion.uniformContinuous_coe (α := T.Econ ρ0)) hW'u)
  have hiInf : uniformity (T.Econ ρ0) = ⨅ ρ, @uniformity _ (T.uniformAt ρ0 ρ) := iInf_uniformity
  rw [hiInf] at hU
  obtain ⟨I, hIfin, V', hV', hUeq⟩ := Filter.mem_iInf.1 hU
  have hε : ∀ i : I, ∃ ε > 0, ∀ {a b : T.Econ ρ0},
      @dist _ (T.gaussSeminorm ρ0 i).toSeminormedRing.toPseudoMetricSpace.toDist a b < ε →
        (a, b) ∈ V' i := fun i =>
    (@Metric.mem_uniformity_dist _ (T.gaussSeminorm ρ0 i).toSeminormedRing.toPseudoMetricSpace
      (V' i)).1 (hV' i)
  choose ε hεpos hεV using hε
  haveI : Finite I := hIfin.to_subtype
  refine ⟨I, hIfin, fun i => if h : i ∈ I then ε ⟨i, h⟩ else 1, fun i => ?_, fun u v huv => hW'W ?_⟩
  · dsimp only
    split_ifs with h
    · exact hεpos _
    · exact one_pos
  have huv' : ∀ i : I, T.extNorm ρ0 i (u - v) < ε i := fun i => by
    have := huv i i.2
    simp only [dif_pos i.2] at this
    exact this
  show (u, v) ∈ W'
  rw [← hW'c.closure_eq, mem_closure_iff_nhds]
  intro t ht
  obtain ⟨O1, hO1, O2, hO2, hO⟩ := mem_nhds_prod_iff.1 ht
  have hO1' : O1 ∩ ⋂ i : I, {a : T.RobbaExt ρ0 | T.extNorm ρ0 i (a - u) < ε i} ∈ 𝓝 u := by
    refine Filter.inter_mem hO1 (Filter.iInter_mem.2 fun i => IsOpen.mem_nhds ?_ ?_)
    · exact isOpen_lt ((T.continuous_extNorm _).comp (continuous_id.sub continuous_const))
        continuous_const
    · simp only [Set.mem_setOf_eq, sub_self, extNorm_zero]; exact hεpos i
  have hO2' : O2 ∩ ⋂ i : I, {b : T.RobbaExt ρ0 | T.extNorm ρ0 i (v - b) < ε i} ∈ 𝓝 v := by
    refine Filter.inter_mem hO2 (Filter.iInter_mem.2 fun i => IsOpen.mem_nhds ?_ ?_)
    · exact isOpen_lt ((T.continuous_extNorm _).comp (continuous_const.sub continuous_id))
        continuous_const
    · simp only [Set.mem_setOf_eq, sub_self, extNorm_zero]; exact hεpos i
  obtain ⟨a, ha⟩ := Completion.denseRange_coe.mem_nhds hO1'
  obtain ⟨b, hb⟩ := Completion.denseRange_coe.mem_nhds hO2'
  refine ⟨((a : T.RobbaExt ρ0), (b : T.RobbaExt ρ0)), hO ⟨ha.1, hb.1⟩, ?_⟩
  have hmem : (a, b) ∈ (fun q : T.Econ ρ0 × T.Econ ρ0 =>
      ((q.1 : T.RobbaExt ρ0), (q.2 : T.RobbaExt ρ0))) ⁻¹' W' := by
    rw [hUeq, Set.mem_iInter]
    intro i
    refine hεV i ?_
    rw [dist_uniformAt]
    have h1 := Set.mem_iInter.1 ha.2 i
    have h2 := Set.mem_iInter.1 hb.2 i
    simp only [Set.mem_setOf_eq] at h1 h2
    have e : (a : T.RobbaExt ρ0) - b = ((a : T.RobbaExt ρ0) - u) + (u - v) + (v - b) := by ring
    rw [e]
    refine (T.extNorm_add_le _ _ _).trans_lt (max_lt ?_ h2)
    exact (T.extNorm_add_le _ _ _).trans_lt (max_lt h1 (huv' i))
  exact hmem
end GroundTheory.PAdicHodge.TeichLift
