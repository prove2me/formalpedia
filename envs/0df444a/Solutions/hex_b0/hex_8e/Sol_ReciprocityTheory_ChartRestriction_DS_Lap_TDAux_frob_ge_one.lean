-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.TDAux.frob_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:24:14.797156+00:00
-- url     : https://prove2.me/submissions/9b1bfda0-de64-4882-b709-c5d74042bfae

import Definitions.hex_cb.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_CoefXHasDeriv
import Definitions.hex_7b.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_FrobTranslateLe
import Theorems.hex_c2.hex_87.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_frob_eq
import Theorems.hex_9f.hex_3c.Thm_Formalism_REAL_dim_le_frobenius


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
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
theorem _root_.solution {ε : Fin n → Bool} (hn : 1 ≤ n) {g : Matrix (Fin n) (Fin n) ℂ} (hg : Formalism.REAL.inUJ ε g) :
    1 ≤ frob g := by
  rw [frob_eq]
  have h := Formalism.REAL.dim_le_frobenius hg
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.one_le_sqrt]
  linarith
end ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
