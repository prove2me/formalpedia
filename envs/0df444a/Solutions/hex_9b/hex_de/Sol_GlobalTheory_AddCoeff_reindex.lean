-- Prove2me | solution 1 for GlobalTheory.AddCoeff.reindex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:58:09.339445+00:00
-- url     : https://prove2.me/submissions/fa31ab20-09f0-42ea-85e8-b5791dc6780e

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_bc.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PsiScal
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_72.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusCoordinateSumDifferenceAdditionFactor
import Definitions.hex_3d.hex_93.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecFinsum
import Definitions.hex_c0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RepSymInv
import Definitions.hex_f9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdditionFormulaCoefficientsAbelianSquare
import Theorems.hex_6e.hex_59.Thm_GlobalTheory_AddCoeff_sum_diff_inj
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open GlobalTheory GlobalTheory.AddCoeff
open ReciprocityTheory.ChartRestriction.G.DVR
namespace GlobalTheory.AddCoeff
theorem _root_.solution {X R : Type} [AddCommGroup X] [Module.Free ℤ X] [CommRing R] (s₀ s : Finset X)
    (hs : ∀ a ∈ s₀, ∀ b ∈ s₀, a + b ∈ s ∧ a - b ∈ s) (F g c : X → X → R)
    (hF : ∀ a b, a ∉ s₀ ∨ b ∉ s₀ → F a b = 0) (g₁ : ∀ a b, g (a + b) (a - b) = F a b)
    (g₀ : ∀ α β, (¬ ∃ a b, α = a + b ∧ β = a - b) → g α β = 0) :
    ∑ α ∈ s, ∑ β ∈ s, g α β * c α β = ∑ a ∈ s₀, ∑ b ∈ s₀, F a b * c (a + b) (a - b) := by
  classical
  rw [← Finset.sum_product', ← Finset.sum_product']
  symm
  refine Finset.sum_of_injOn (fun p : X × X => (p.1 + p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
  · intro p _ q _ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact Prod.ext (sum_diff_inj h₁ h₂).1 (sum_diff_inj h₁ h₂).2
  · intro p hp
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hp
    exact Finset.mem_product.2 (hs _ h₁ _ h₂)
  · rintro ⟨α, β⟩ _ hp
    by_cases h : ∃ a b, α = a + b ∧ β = a - b
    · obtain ⟨a, b, rfl, rfl⟩ := h
      have : a ∉ s₀ ∨ b ∉ s₀ := by
        by_contra hc
        push Not at hc
        exact hp ⟨(a, b), Finset.mem_coe.2 (Finset.mem_product.2 hc), rfl⟩
      simp only [g₁, hF a b this, zero_mul]
    · simp only [g₀ α β h, zero_mul]
  · intro p _
    simp only [g₁]
end GlobalTheory.AddCoeff
