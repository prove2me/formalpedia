-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.SmDerA.Tm_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T14:21:08.105023+00:00
-- url     : https://prove2.me/submissions/978bac7e-0de3-440d-b577-b9f0087e02b8

import Definitions.hex_dd.hex_d1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothDS
import Definitions.hex_67.hex_2c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothBr
import Definitions.hex_cd.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothA
import Theorems.hex_4e.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_SmDerA_inG_zero
import Theorems.hex_09.hex_6e.Thm_ReciprocityTheory_ChartRestriction_DS_SmDerA_dS_zero_mat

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
open ReciprocityTheory.ChartRestriction.DS.SmDerA
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace ReciprocityTheory.ChartRestriction.DS.SmDerA
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) : Tm hσ (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
  refine LinearMap.ext fun v => Subtype.ext ?_
  exact (Tm_apply hσ (inG_zero ε) v).trans (dS_zero_mat _)
end ReciprocityTheory.ChartRestriction.DS.SmDerA
