-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.ICD.ktype_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:24:44.017128+00:00
-- url     : https://prove2.me/submissions/433b30d0-410f-4fbe-b253-677e26d6a2e0

import Definitions.hex_4a.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ExistsKhwGenSubOfKType
import Definitions.hex_f0.hex_a6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsLowK
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_ff.hex_4d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfCharDataA
import Theorems.hex_77.hex_a2.Thm_ReciprocityTheory_ChartRestriction_DS_mir_Kset_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
open ReciprocityTheory.ChartRestriction.DS.ICD
variable {ε : Fin n → Bool}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] {σ₁ : Matrix (Fin n) (Fin n) ℂ → (H₁ →L[ℂ] H₁)}
  {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] {σ₂ : Matrix (Fin n) (Fin n) ℂ → (H₂ →L[ℂ] H₂)}
namespace ReciprocityTheory.ChartRestriction.DS.ICD
theorem _root_.solution (C₁ : Submodule ℂ H₁) (Φ : H₁ →ₗ[ℂ] H₂)
    (hinj : ∀ x ∈ C₁, ∀ y ∈ C₁, Φ x = Φ y → x = y)
    (hint : ∀ g ∈ Kset ε, ∀ x ∈ C₁, Φ (σ₁ g x) = σ₂ g (Φ x))
    (hst : ∀ g ∈ Kset ε, ∀ x ∈ C₁, σ₁ g x ∈ C₁)
    {Λ : Fin n → ℝ} {S : Submodule ℂ H₁} (hS : S ≤ C₁) (h : Formalism.MainNotions.S.IsKTypeOf ε σ₁ Λ S) :
    Formalism.MainNotions.S.IsKTypeOf ε σ₂ Λ (S.map Φ) := by
  obtain ⟨hfd, hK, hirr, ⟨v, hvS, hv0, hvw⟩, hdom⟩ := h
  have := hfd
  have hK' : ∀ g, g ∈ Formalism.REAL.Kset ε → g ∈ Kset ε := fun g hg => by rwa [mir_Kset_eq] at hg
  have hne : ∀ x ∈ S, x ≠ 0 → Φ x ≠ 0 := by
    intro x hx hx0 h0
    exact hx0 (hinj x (hS hx) 0 (zero_mem _) (by rw [h0, map_zero]))
  refine ⟨inferInstance, ?_, ?_, ⟨Φ v, Submodule.mem_map_of_mem hvS, hne v hvS hv0, ?_⟩, ?_⟩
  · rintro g hg _ ⟨x, hx, rfl⟩
    exact ⟨σ₁ g x, hK g hg x hx, hint g (hK' g hg) x (hS hx)⟩
  · intro S' hS' hS'K
    have hT : ∀ g ∈ Formalism.REAL.Kset ε, ∀ x ∈ S ⊓ S'.comap Φ, σ₁ g x ∈ S ⊓ S'.comap Φ := by
      rintro g hg x ⟨hx, hx'⟩
      refine ⟨hK g hg x hx, ?_⟩
      show Φ (σ₁ g x) ∈ S'
      rw [hint g (hK' g hg) x (hS hx)]
      exact hS'K g hg _ hx'
    rcases hirr (S ⊓ S'.comap Φ) inf_le_left hT with h0 | h1
    · left
      refine (Submodule.eq_bot_iff _).2 fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := hS' hy
      have : x ∈ S ⊓ S'.comap Φ := ⟨hx, hy⟩
      rw [h0, Submodule.mem_bot] at this
      rw [this, map_zero]
    · right
      refine le_antisymm hS' ?_
      rintro _ ⟨x, hx, rfl⟩
      have : x ∈ S ⊓ S'.comap Φ := by rw [h1]; exact hx
      exact this.2
  · intro θ hθ
    rw [← hint _ (hK' _ hθ) v (hS hvS), hvw θ hθ, map_smul]
  · rintro μ _ ⟨x, hx, rfl⟩ hx0 hw
    refine hdom μ x hx (fun h0 => hx0 (by rw [h0, map_zero])) fun θ hθ => ?_
    refine hinj _ (hst _ (hK' _ hθ) x (hS hx)) _ (C₁.smul_mem _ (hS hx)) ?_
    rw [hint _ (hK' _ hθ) x (hS hx), hw θ hθ, map_smul]
end ReciprocityTheory.ChartRestriction.DS.ICD
