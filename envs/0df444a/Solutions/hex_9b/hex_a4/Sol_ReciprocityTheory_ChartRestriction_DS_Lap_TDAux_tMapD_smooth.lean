-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.TDAux.tMapD_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:26:38.197388+00:00
-- url     : https://prove2.me/submissions/5014a9e8-7337-4a51-a043-703e177d250f

import Definitions.hex_cb.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_CoefXHasDeriv
import Definitions.hex_7b.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_FrobTranslateLe
import Theorems.hex_1e.hex_33.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_cJd_smooth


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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
theorem _root_.solution {σ : Mat k r → (H →L[ℂ] H)} {x₀ : Mat k r} {w : H} {a : ℝ}
    (x₁ : Fin (2 * r + k + 1) → ℂ) {f : Fin (2 * r + k + 1) → H} (hf : ∀ c, Qp ε σ x₀ w a (f c)) :
    Formalism.REAL.SmoothOnG ε (tMapD σ x₁ x₀ w f) := by
  have := Formalism.REAL.smooth_on_group_sum (ε := ε) Finset.univ
    (fun c g => cJd x₁ (Pi.single c 1) g * coefX σ x₀ w (f c) g)
    (fun c _ => Formalism.REAL.smooth_on_group_mul (cJd_smooth x₁ _) (hf c).1)
  exact this
end ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
