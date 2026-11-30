-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.QuotA.phi_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:33:43.352276+00:00
-- url     : https://prove2.me/submissions/bf2eb92f-6cbb-4b0a-b61a-e530cfe21773

import Definitions.hex_e2.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_ImageLeClosGen
import Definitions.hex_d3.hex_a8.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IntegrableComplexContinuousBoundedSupport
import Definitions.hex_17.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_IntOfBound
import Definitions.hex_c0.hex_9c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_ToL2CongrOnUnitaryBis
import Theorems.hex_e7.hex_1c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_QuotA_toL2_congr_on_unitary_bis
import Theorems.hex_9e.hex_5b.Thm_ReciprocityTheory_ChartRestriction_DS_rightDerivative_toL2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.QuotA
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.QuotA
theorem _root_.solution {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (A : Fin n → Fin n → Module.End ℂ Y)
    (T : Y →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ → ℂ)) (G : Submodule ℂ Y) (hsm : ∀ f ∈ G, IsSmoothL2 ε (T f))
    (hGA : ∀ a b, ∀ f ∈ G, A a b f ∈ G)
    (hder : ∀ a b, ∀ f ∈ G, ∀ g ∈ UJset ε, Formalism.REAL.Eab ε a b (T f) g = T (A a b f) g)
    (φ : Y →ₗ[ℂ] smD ε (rreg ε)) (hφ : ∀ f ∈ G, ((φ f : smD ε (rreg ε)) : L2 ε) = toL2 ε (T f)) :
    ∀ a b, ∀ f ∈ G, φ (A a b f) = smE ε (rreg ε) a b (φ f) := by
  intro a b f hf
  apply Subtype.ext
  have h1 : φ f = ⟨toL2 ε (T f), toL2_mem_smD_of_isSmoothL2 (hsm f hf)⟩ := Subtype.ext (hφ f hf)
  rw [hφ _ (hGA a b f hf), h1, rightDerivative_toL2 (hsm f hf)]
  exact (toL2_congr_on_unitary_bis (hder a b f hf)).symm
end ReciprocityTheory.ChartRestriction.DS.Lap.QuotA
