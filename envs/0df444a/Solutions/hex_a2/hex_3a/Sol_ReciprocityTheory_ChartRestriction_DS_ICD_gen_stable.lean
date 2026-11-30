-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.ICD.gen_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:25:12.988896+00:00
-- url     : https://prove2.me/submissions/ca0b41dd-3140-4fdb-88a7-6a57439e5ad1

import Definitions.hex_4a.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ExistsKhwGenSubOfKType
import Definitions.hex_f0.hex_a6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsLowK
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_ff.hex_4d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfCharDataA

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
variable {M : Type*} [AddCommGroup M] [Module ℂ M]
namespace ReciprocityTheory.ChartRestriction.DS.ICD
theorem _root_.solution {E : Fin n → Fin n → Module.End ℂ M} {V : Submodule ℂ M} {x : M} (hx : x ∈ genSub E V)
    (a b : Fin n) : E a b x ∈ genSub E V :=
  Submodule.mem_sInf.2 fun T hT => hT.2 a b x (Submodule.mem_sInf.1 hx T hT)
end ReciprocityTheory.ChartRestriction.DS.ICD
