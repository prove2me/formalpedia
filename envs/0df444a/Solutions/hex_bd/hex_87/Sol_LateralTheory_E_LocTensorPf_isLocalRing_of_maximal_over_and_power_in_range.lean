-- Prove2me | solution 1 for LateralTheory.E.LocTensorPf.isLocalRing_of_maximal_over_and_power_in_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T09:43:31.578676+00:00
-- url     : https://prove2.me/submissions/0c186df6-eb42-4745-9c04-db73d96d5ba3

import Definitions.hex_a0.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_SHTensorPf
import Definitions.hex_24.hex_91.Def_Development_EtaleCohomology_EtaleSheaves_LocTensorPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LocTensorPf
namespace LateralTheory.E.LocTensorPf
theorem _root_.solution (Z X B : Type) [CommRing Z] [CommRing X] [CommRing B] [IsLocalRing X] [IsLocalRing B] [Nontrivial Z]
    (u : X →+* Z) (v : B →+* Z)
    (hM : ∀ M : Ideal Z, M.IsMaximal → IsLocalRing.maximalIdeal X ≤ M.comap u ∧ IsLocalRing.maximalIdeal B ≤ M.comap v)
    (hF : ∀ z : Z, ∃ N : ℕ, 0 < N ∧ ∃ y : X,
      z ^ N - u y ∈ Ideal.map u (IsLocalRing.maximalIdeal X) ⊔ Ideal.map v (IsLocalRing.maximalIdeal B)) :
    IsLocalRing Z := by
  have hJ : ∀ M : Ideal Z, M.IsMaximal →
      Ideal.map u (IsLocalRing.maximalIdeal X) ⊔ Ideal.map v (IsLocalRing.maximalIdeal B) ≤ M := by
    intro M hMm
    obtain ⟨h1, h2⟩ := hM M hMm
    exact sup_le (Ideal.map_le_iff_le_comap.mpr h1) (Ideal.map_le_iff_le_comap.mpr h2)
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun z => ?_
  obtain ⟨N, hN, y, hy⟩ := hF z
  by_cases hyu : IsUnit y
  · left
    by_contra hz
    obtain ⟨M, hMm, hzM⟩ := Ideal.exists_le_maximal (Ideal.span {z}) (by
      rwa [Ne, Ideal.span_singleton_eq_top])
    have hzM' : z ∈ M := hzM (Ideal.mem_span_singleton_self z)
    have h1 : z ^ N - u y ∈ M := hJ M hMm hy
    have h2 : z ^ N ∈ M := M.pow_mem_of_mem hzM' N hN
    have h3 : u y ∈ M := by
      have := M.sub_mem h2 h1; simpa using this
    exact hMm.ne_top (M.eq_top_of_isUnit_mem h3 (hyu.map u))
  · right
    by_contra hz
    obtain ⟨M, hMm, hzM⟩ := Ideal.exists_le_maximal (Ideal.span {1 - z}) (by
      rwa [Ne, Ideal.span_singleton_eq_top])
    have hzM' : 1 - z ∈ M := hzM (Ideal.mem_span_singleton_self _)
    have hyM : u y ∈ M := by
      have : y ∈ IsLocalRing.maximalIdeal X := hyu
      exact (hM M hMm).1 this
    have h2 : z ^ N ∈ M := by
      have := M.add_mem (hJ M hMm hy) hyM; simpa using this
    have hz' : z ∈ M := hMm.isPrime.mem_of_pow_mem N h2
    exact hMm.ne_top ((Ideal.eq_top_iff_one M).mpr (by simpa using M.add_mem hzM' hz'))
end LateralTheory.E.LocTensorPf
