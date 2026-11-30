-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.nuG_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:57:14.89349+00:00
-- url     : https://prove2.me/submissions/cd06734b-44f2-4324-ad9a-55187754054c

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_26.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSchurGA
import Theorems.hex_5a.hex_e7.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_isClosedEmbedding_psiG
import Theorems.hex_f9.hex_cb.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_measurableEmbedding_psiG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped ENNReal NNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
theorem _root_.solution {μ : Measure (Mt k r)} (hμ : IsHaarOn (GV k r) μ) : IsFiniteMeasureOnCompacts (nuG μ) := by
  constructor
  intro K hK
  have he := measurableEmbedding_psiG k r
  unfold nuG
  rw [he.comap_apply]
  exact hμ.finite_compact _ (hK.image (isClosedEmbedding_psiG k r).continuous)
end ReciprocityTheory.ChartRestriction.DS.Mult1
