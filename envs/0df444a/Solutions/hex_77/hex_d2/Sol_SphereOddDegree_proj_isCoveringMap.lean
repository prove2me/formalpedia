-- Prove2me | solution 1 for SphereOddDegree.proj_isCoveringMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:31:20.888478+00:00
-- url     : https://prove2.me/submissions/91526486-cf04-4507-8842-ca8034342def

import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Mathlib.Topology.Covering.Quotient
import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Theorems.hex_a1.hex_51.Thm_SphereOddDegree_antipodalHomeomorph_apply
import Theorems.hex_a4.hex_29.Thm_SphereOddDegree_antipodalHomeomorph_symm
import Theorems.hex_3e.hex_37.Thm_SphereOddDegree_antipodal_comp_antipodal
import Theorems.hex_02.hex_11.Thm_SphereOddDegree_inducedOnRP_proj
import Theorems.hex_46.hex_6b.Thm_SphereOddDegree_mem_proj_fiber
import Theorems.hex_9c.hex_9d.Thm_SphereOddDegree_proj_antipodal
import Theorems.hex_11.hex_f1.Thm_SphereOddDegree_proj_apply
import Theorems.hex_e2.hex_b9.Thm_SphereOddDegree_proj_eq_iff_antipodalRel
import Theorems.hex_4f.hex_64.Thm_SphereOddDegree_proj_isQuotientMap
attribute [local simp] SphereOddDegree.antipodalHomeomorph_apply
attribute [local simp] SphereOddDegree.antipodalHomeomorph_symm
attribute [local simp] SphereOddDegree.antipodal_comp_antipodal
attribute [local simp] SphereOddDegree.inducedOnRP_proj
attribute [local simp] SphereOddDegree.mem_proj_fiber
attribute [local simp] SphereOddDegree.proj_antipodal
attribute [local simp] SphereOddDegree.proj_apply


section
noncomputable section
namespace SphereOddDegree
attribute [local instance] _root_.SphereOddDegree.antipodalSMul
attribute [local instance] _root_.SphereOddDegree.antipodalMulAction
attribute [local instance] _root_.SphereOddDegree.antipodalContinuousConstSMul
attribute [local instance] _root_.SphereOddDegree.antipodalIsCancelSMul
private theorem proj_eq_iff_mem_orbit {n : ℕ} {x y : Sphere n} :
    proj n x = proj n y ↔ x ∈ MulAction.orbit DeckGroup y := by
  rw [proj_eq_iff_antipodalRel]
  constructor <;> intro h
  · rcases h with rfl | rfl
    · exact ⟨1, antipodalSMul_one x⟩
    · refine ⟨Multiplicative.ofAdd (1 : ZMod 2), ?_⟩
      dsimp
      have h1 : Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 1 := rfl
      have hne : (1 : ZMod 2) ≠ 0 := by decide
      rw [antipodalSMul_def, h1]
      simp [hne]
  · obtain ⟨g, hg⟩ := h
    dsimp at hg
    have hg_cases : ∀ g : DeckGroup, g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by decide
    rcases hg_cases g with rfl | rfl
    · left
      rw [antipodalSMul_one] at hg
      exact hg.symm
    · right
      have h1 : Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 1 := rfl
      have hne : (1 : ZMod 2) ≠ 0 := by decide
      have : (Multiplicative.ofAdd (1 : ZMod 2)) • y = -y := by
        rw [antipodalSMul_def, h1]
        simp [hne]
      rw [this] at hg
      exact hg.symm
end SphereOddDegree
end
end

set_option autoImplicit true
noncomputable section
open SphereOddDegree
attribute [local instance] SphereOddDegree.antipodalSMul
attribute [local instance] SphereOddDegree.antipodalMulAction
attribute [local instance] SphereOddDegree.antipodalContinuousConstSMul
attribute [local instance] SphereOddDegree.antipodalIsCancelSMul
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) :
    IsCoveringMap (proj n : Sphere n → RP n) := by
  have h := (proj_isQuotientMap n).isQuotientCoveringMap_of_properlyDiscontinuousSMul
    (G := DeckGroup) (fun {e₁ e₂} => proj_eq_iff_mem_orbit)
  exact ((isQuotientCoveringMap_iff_isCoveringMap_and (proj n) DeckGroup).mp h).1
end SphereOddDegree
