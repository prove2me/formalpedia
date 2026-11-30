-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.CapelliMinorRestriction.frameGl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:50:31.412547+00:00
-- url     : https://prove2.me/submissions/50549969-7303-4388-a105-4e28b7d27872

import Definitions.hex_33.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalPA
import Definitions.hex_29.hex_f4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_ListProdMemOfForall
import Definitions.hex_25.hex_4d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalMD
import Definitions.hex_4f.hex_fe.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalPB
import Theorems.hex_08.hex_31.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_frameE_glRep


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
noncomputable section
open Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.Lap.CapelliMinorRestriction
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.CapelliMinorRestriction
theorem _root_.solution {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] (Q : Matrix (Fin n) (Fin n) ℂ)
    (E : Fin n → Fin n → Module.End ℂ M) (hQ : Q * Q⁻¹ = 1) (hQ' : Q⁻¹ * Q = 1) (hE : IsGlRep E) :
    IsGlRep (frameE Q E) :=
  frameE_glRep Q hQ E hE
end ReciprocityTheory.ChartRestriction.DS.Lap.CapelliMinorRestriction
