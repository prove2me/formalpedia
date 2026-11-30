-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.TDAux.tMapD_Eword
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:32:56.318823+00:00
-- url     : https://prove2.me/submissions/7a844c77-12c0-4a8e-9fb6-637e8052661b

import Definitions.hex_cb.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_CoefXHasDeriv
import Definitions.hex_7b.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_FrobTranslateLe
import Theorems.hex_f0.hex_21.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_tMapD_Eab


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
theorem _root_.solution {σ : Mat k r → (H →L[ℂ] H)} {D : Submodule ℂ H}
    {E : Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → Module.End ℂ D}
    (hσ : IsURepOn (UJset ε) σ) (hE : IsDerivedOn ε σ D E) {x₀ : Mat k r}
    (hx₀ : Formalism.REAL.inUJ ε x₀) (x₁ : Fin (2 * r + k + 1) → ℂ) (w : H) (f : Fin (2 * r + k + 1) → D) :
    ∀ (wd : List (Fin (2 * r + k + 1) × Fin (2 * r + k + 1))) (g : Mat k r), Formalism.REAL.inUJ ε g →
      Formalism.REAL.Eword ε wd (tMapD σ x₁ x₀ w (fun c => (f c : H))) g =
        tMapD σ x₁ x₀ w (fun c => ((Fw E wd f c : D) : H)) g
  | [], _, _ => rfl
  | p :: wd, g, hg => by
      show Formalism.REAL.Eab ε p.1 p.2 (Formalism.REAL.Eword ε wd (tMapD σ x₁ x₀ w (fun c => (f c : H)))) g = _
      rw [Formalism.REAL.lie_derivative_congr p.1 p.2 (fun x hx => solution hσ hE hx₀ x₁ w f wd x hx) hg]
      exact tMapD_Eab hσ hE hx₀ hg x₁ w (Fw E wd f) p.1 p.2
end ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
