-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.SupremumMembership.exists_mem_of_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:39:31.33311+00:00
-- url     : https://prove2.me/submissions/3f12f422-f250-4a5c-a583-ab2d6c9a70d9

import Mathlib
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_36.hex_31.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_SupremumMembership
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K
open PositivityTheory.Pf1.CLGD.K.SupremumMembership
namespace PositivityTheory.Pf1.CLGD.K.SupremumMembership
theorem _root_.solution {Γ : Type*} [Group Γ] (H N : Subgroup Γ) [N.Normal] (hHN : H ⊔ N = ⊤)
    (H₁ H₂ : Subgroup Γ) (h1 : H ≤ H₁) (h12 : H₁ < H₂) : ∃ n ∈ H₂, n ∉ H₁ ∧ n ∈ N := by
  obtain ⟨g, hg2, hg1⟩ := SetLike.exists_of_lt h12
  have hg : g ∈ ((H ⊔ N : Subgroup Γ) : Set Γ) := by rw [hHN]; exact Subgroup.mem_top g
  rw [Subgroup.mul_normal H N] at hg
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hg
  have hx1 : x ∈ H₁ := h1 hx
  refine ⟨y, ?_, ?_, hy⟩
  · have : y = x⁻¹ * (x * y) := by group
    rw [this]
    exact H₂.mul_mem (H₂.inv_mem (h12.le hx1)) hg2
  · intro hy1
    exact hg1 (H₁.mul_mem hx1 hy1)
end PositivityTheory.Pf1.CLGD.K.SupremumMembership
