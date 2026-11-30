-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.isKTypeOf_map_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:56:31.075159+00:00
-- url     : https://prove2.me/submissions/7991cd82-da95-48f9-bd53-98d923488607

import Definitions.hex_22.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEab
import Definitions.hex_1a.hex_93.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumInj
import Definitions.hex_29.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumIrr
import Definitions.hex_c4.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsKfin
import Definitions.hex_f0.hex_a6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsLowK
import Definitions.hex_24.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsAdm
import Definitions.hex_0e.hex_3f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsSchur
import Definitions.hex_ec.hex_2e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsEquiv
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_12.hex_73.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_IrredA
import Definitions.hex_f0.hex_e6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_MultOneA
import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Theorems.hex_32.hex_0b.Thm_ReciprocityTheory_ChartRestriction_DS_kStableOn_map_iff
import Theorems.hex_90.hex_69.Thm_ReciprocityTheory_ChartRestriction_DS_isWtOn_map_iff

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
variable {n : ℕ} {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  {σ₁ : Matrix (Fin n) (Fin n) ℂ → (H₁ →L[ℂ] H₁)} {σ₂ : Matrix (Fin n) (Fin n) ℂ → (H₂ →L[ℂ] H₂)}
  {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (φ : H₁ →ₗ[ℂ] H₂) (hφ : Function.Injective φ)
    (hint : ∀ g ∈ Formalism.REAL.Kset ε, ∀ x, φ (σ₁ g x) = σ₂ g (φ x)) (μ : Fin n → ℝ) (S : Submodule ℂ H₁) :
    Formalism.MainNotions.S.IsKTypeOf ε σ₁ μ S ↔ Formalism.MainNotions.S.IsKTypeOf ε σ₂ μ (S.map φ) := by
  have hfd : FiniteDimensional ℂ S ↔ FiniteDimensional ℂ (S.map φ) :=
    ⟨fun _ => (Submodule.equivMapOfInjective φ hφ S).finiteDimensional,
     fun _ => (Submodule.equivMapOfInjective φ hφ S).symm.finiteDimensional⟩
  have hst := kStableOn_map_iff φ hφ hint
  have hwt := isWtOn_map_iff φ hφ hint
  unfold Formalism.MainNotions.S.IsKTypeOf
  refine and_congr hfd (and_congr (hst S) (and_congr ?_ (and_congr ?_ ?_)))
  · constructor
    · intro h S' hS' hst'
      have hle : S'.comap φ ≤ S := by
        intro x hx
        obtain ⟨w, hw, hwx⟩ := Submodule.mem_map.mp (hS' hx)
        rw [← hφ hwx]
        exact hw
      have hst'' : Formalism.MainNotions.S.IsKStableOn ε σ₁ (S'.comap φ) := by
        intro g hg x hx
        show φ (σ₁ g x) ∈ S'
        rw [hint g hg x]
        exact hst' g hg (φ x) hx
      have hS'eq : (S'.comap φ).map φ = S' := by
        refine le_antisymm (Submodule.map_comap_le _ _) fun y hy => ?_
        obtain ⟨w, -, rfl⟩ := Submodule.mem_map.mp (hS' hy)
        exact Submodule.mem_map_of_mem hy
      rcases h _ hle hst'' with h0 | h1
      · left
        rw [← hS'eq, h0, Submodule.map_bot]
      · right
        rw [← hS'eq, h1]
    · intro h S' hS' hst'
      rcases h (S'.map φ) (Submodule.map_mono hS') ((hst S').mp hst') with h0 | h1
      · left
        apply Submodule.map_injective_of_injective hφ
        rw [h0, Submodule.map_bot]
      · right
        exact Submodule.map_injective_of_injective hφ h1
  · constructor
    · rintro ⟨v, hv, hv0, hvw⟩
      exact ⟨φ v, Submodule.mem_map_of_mem hv, (map_ne_zero_iff φ hφ).mpr hv0, (hwt μ v).mp hvw⟩
    · rintro ⟨v, hv, hv0, hvw⟩
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
      exact ⟨w, hw, (map_ne_zero_iff φ hφ).mp hv0, (hwt μ w).mpr hvw⟩
  · constructor
    · intro h ν v hv hv0 hvw
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
      exact h ν w hw ((map_ne_zero_iff φ hφ).mp hv0) ((hwt ν w).mpr hvw)
    · intro h ν v hv hv0 hvw
      exact h ν (φ v) (Submodule.mem_map_of_mem hv) ((map_ne_zero_iff φ hφ).mpr hv0) ((hwt ν v).mp hvw)
end ReciprocityTheory.ChartRestriction.DS
