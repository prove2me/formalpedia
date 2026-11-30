-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism.coe_resE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T14:32:11.243233+00:00
-- url     : https://prove2.me/submissions/e41fe1df-76d3-48c1-92c8-56cb616dc91f

import Definitions.hex_5f.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeExpK
import Definitions.hex_60.hex_55.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_UniqueA
import Definitions.hex_95.hex_3e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Taylor
import Definitions.hex_f6.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsEquivB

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
open ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism
open Formalism.REAL
variable {n : ℕ}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
variable {E : Fin n → Fin n → Module.End ℂ M} {V : Submodule ℂ M} {hst : IsKStableSub ε E V}
namespace ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism
theorem _root_.solution {a b : Fin n} (h : ε a = ε b) (v : V) : ((resE E V hst a b v : V) : M) = E a b v := by
  rw [resE, dif_pos h]
  rfl
end ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism
