-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.dsu_lowKSub_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:49:55.692977+00:00
-- url     : https://prove2.me/submissions/1b204e82-f97d-4903-bd08-24cba48e22d0

import Definitions.hex_64.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EquivSigLamOfIsDS
import Definitions.hex_57.hex_1b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_NonvanishingHypotheses
import Definitions.hex_ae.hex_43.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_DSUniv
import Theorems.hex_46.hex_4e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_dsu_isKTypeOf_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] {ε : Fin n → Bool}
  {σ₁ : Matrix (Fin n) (Fin n) ℂ → (H₁ →L[ℂ] H₁)} {σ₂ : Matrix (Fin n) (Fin n) ℂ → (H₂ →L[ℂ] H₂)}
namespace ReciprocityTheory.ChartRestriction.DS.Lap
theorem _root_.solution (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (hU : ∀ g ∈ Formalism.REAL.Kset ε, ∀ x, U (σ₁ g x) = σ₂ g (U x)) (lam : Fin n → ℝ) {x : H₁}
    (hx : x ∈ Formalism.MainNotions.S.lowKSub ε lam σ₁) : U x ∈ Formalism.MainNotions.S.lowKSub ε lam σ₂ := by
  have hle : Formalism.MainNotions.S.lowKSub ε lam σ₁ ≤ (Formalism.MainNotions.S.lowKSub ε lam σ₂).comap (dsuL U) := by
    refine sSup_le fun S hS => ?_
    rw [← Submodule.map_le_iff_le_comap]
    exact le_sSup (dsu_isKTypeOf_map U hU hS)
  exact hle hx
end ReciprocityTheory.ChartRestriction.DS.Lap
