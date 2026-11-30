-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.CayleyIndepA.sqint_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:07:41.11347+00:00
-- url     : https://prove2.me/submissions/e53f896b-3fe6-49c2-b876-93cbfaefca6d

import Definitions.hex_57.hex_1b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_NonvanishingHypotheses
import Definitions.hex_52.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_CayleyIndepA
import Theorems.hex_88.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CayleyIndepA_coef_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.CayleyIndepA
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (σ₁ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) {a b : Matrix (Fin n) (Fin n) ℂ}
  (hrep : Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ₁)
  (hab : a * b = 1) (hba : b * a = 1) (ha : a ∈ Formalism.REAL.Kset ε) (hb : b ∈ Formalism.REAL.Kset ε)
include hrep hab ha hb
namespace ReciprocityTheory.ChartRestriction.DS.Lap.CayleyIndepA
theorem _root_.solution (hsq : Formalism.MainNotions.S.IsSqIntOn ε σ₁) : Formalism.MainNotions.S.IsSqIntOn ε (fun g => σ₁ (b * g * a)) := by
  intro v w
  rw [coef_conj σ₁ hrep hab ha hb v w]
  exact hsq (σ₁ a v) (σ₁ a w)
end ReciprocityTheory.ChartRestriction.DS.Lap.CayleyIndepA
