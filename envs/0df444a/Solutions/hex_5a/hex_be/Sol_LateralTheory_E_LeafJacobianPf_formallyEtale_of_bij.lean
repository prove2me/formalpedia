-- Prove2me | solution 1 for LateralTheory.E.LeafJacobianPf.formallyEtale_of_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:32:45.878717+00:00
-- url     : https://prove2.me/submissions/b23c64a6-460d-45aa-acd7-ac615ba36fed

import Definitions.hex_26.hex_57.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRingPf
import Definitions.hex_c9.hex_92.Def_Development_EtaleCohomology_EtaleSheaves_LeafJacobianPf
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
open MvPolynomial TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.LeafJacobianPf
namespace LateralTheory.E.LeafJacobianPf
theorem _root_.solution (A R S : Type) [CommRing A] [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]
    [Algebra R S] [IsScalarTower A R S] [Algebra.FormallySmooth A S]
    (h : Function.Bijective (KaehlerDifferential.mapBaseChange A R S)) : Algebra.FormallyEtale R S := by
  have hD : ∀ s : S, KaehlerDifferential.D R S s = 0 := by
    intro s
    obtain ⟨y, hy⟩ := h.2 (KaehlerDifferential.D A S s)
    have h2 := (KaehlerDifferential.exact_mapBaseChange_map A R S).apply_apply_eq_zero y
    rw [hy, KaehlerDifferential.map_D] at h2
    simpa using h2
  have hK : Subsingleton (KaehlerDifferential R S) := by
    refine ⟨fun a b => ?_⟩
    have key : ∀ x : KaehlerDifferential R S, x = 0 := by
      intro x
      have hx : x ∈ Submodule.span S (Set.range (KaehlerDifferential.D R S)) := by
        rw [KaehlerDifferential.span_range_derivation]; exact Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem y hy => obtain ⟨s, rfl⟩ := hy; exact hD s
      | zero => rfl
      | add a b _ _ ha hb => rw [ha, hb, add_zero]
      | smul c a _ ha => rw [ha, smul_zero]
    rw [key a, key b]
  have hH : Subsingleton (Algebra.H1Cotangent R S) := by
    refine ⟨fun a b => ?_⟩
    have key : ∀ z : Algebra.H1Cotangent R S, z = 0 := by
      intro z
      have hz : Algebra.H1Cotangent.δ A R S z = 0 := by
        apply h.1
        rw [(Algebra.H1Cotangent.exact_δ_mapBaseChange A R S).apply_apply_eq_zero z, map_zero]
      obtain ⟨w, hw⟩ := (Algebra.H1Cotangent.exact_map_δ A R S z).mp hz
      rw [← hw, Subsingleton.elim w 0, map_zero]
    rw [key a, key b]
  exact ⟨hK, hH⟩
end LateralTheory.E.LeafJacobianPf
