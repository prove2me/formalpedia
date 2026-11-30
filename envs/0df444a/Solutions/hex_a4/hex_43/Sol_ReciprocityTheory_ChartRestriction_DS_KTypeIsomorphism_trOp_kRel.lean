-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism.trOp_kRel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T14:32:27.048149+00:00
-- url     : https://prove2.me/submissions/5e06d134-d122-4bdb-84b3-5f22773dbe74

import Definitions.hex_5f.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeExpK
import Definitions.hex_60.hex_55.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_UniqueA
import Definitions.hex_95.hex_3e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Taylor
import Definitions.hex_f6.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsEquivB
import Theorems.hex_5d.hex_78.Thm_ReciprocityTheory_ChartRestriction_DS_HW_uq_kRel_map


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
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
namespace ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism
theorem _root_.solution (ε : Fin n → Bool) (F : Fin n → Fin n → Module.End ℂ V) (h : KRel ε F) :
    KRel ε (trOp F) :=
  HW.uq_kRel_map ε F (LinearEquiv.conjRingEquiv (eV V).toLinearEquiv).toRingHom h
end ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism
