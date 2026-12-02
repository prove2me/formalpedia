-- Prove2me | solution 1 for CrystallineSemistableComparison.exists_isSum_components
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:43:36.047939+00:00
-- url     : https://prove2.me/submissions/277ee7a8-2b5f-4dde-9720-4a45b2500fd1

import Mathlib
import Definitions.hex_a2.hex_7d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtProps
import Definitions.hex_1f.hex_2a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_IsOpenConnectedComponentOfNoetherianSpace
import Theorems.hex_91.hex_2c.Thm_CrystallineSemistableComparison_isOpen_connectedComponent_of_noetherianSpace
import Theorems.hex_ae.hex_96.Thm_CrystallineSemistableComparison_finite_connectedComponents_of_noetherianSpace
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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open CrystallineSemistableComparison
namespace CrystallineSemistableComparison
theorem _root_.solution (X : Scheme.{0}) [NoetherianSpace X] :
    ∃ (r : ℕ) (U : Fin r → X.Opens), IsSum (fun a ↦ (U a).ι) ∧ ∀ a, ConnectedSpace (U a).toScheme := by
  have := finite_connectedComponents_of_noetherianSpace X
  let e := Finite.equivFin (_root_.ConnectedComponents X)
  have hopen : ∀ c : _root_.ConnectedComponents X, IsOpen (_root_.ConnectedComponents.mk ⁻¹' {c} : Set X) := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [connectedComponents_preimage_singleton]
    exact isOpen_connectedComponent_of_noetherianSpace x
  let U : Fin (Nat.card (_root_.ConnectedComponents X)) → X.Opens := fun a ↦ ⟨_, hopen (e.symm a)⟩
  refine ⟨_, U, ⟨fun a ↦ inferInstance, fun x ↦ ⟨e (_root_.ConnectedComponents.mk x), ?_⟩, fun a b hab ↦ ?_⟩, fun a ↦ ?_⟩
  · rw [Scheme.Opens.range_ι]
    show _root_.ConnectedComponents.mk x = e.symm (e (_root_.ConnectedComponents.mk x))
    simp
  · rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    refine Set.disjoint_left.mpr fun y hy hy' ↦ hab (e.symm.injective ?_)
    exact (hy : _root_.ConnectedComponents.mk y = _).symm.trans hy'
  · obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (e.symm a)
    have hU : ((U a : X.Opens) : Set X) = connectedComponent x := by
      show _root_.ConnectedComponents.mk ⁻¹' {e.symm a} = _
      rw [← hx, connectedComponents_preimage_singleton]
    have : ConnectedSpace ((U a : X.Opens) : Set X) := by
      rw [hU]; exact isConnected_iff_connectedSpace.mp isConnected_connectedComponent
    exact this
end CrystallineSemistableComparison
