-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.measurableEmbedding_toM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:06:31.002533+00:00
-- url     : https://prove2.me/submissions/68fa688a-eb1c-4244-af62-dc7fc1219b91

import Definitions.hex_c6.hex_bc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaPQ
import Definitions.hex_61.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_MeasurableEmbeddingUpqMat
import Theorems.hex_a3.hex_1b.Thm_UpperTheory_Reformulated_B_Qk16_isClosedEmbedding_toM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Topology Filter
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ} {P Q : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (ε : Fin n → Bool) :
    @MeasurableEmbedding (UJ ε) (Fin n → Fin n → ℂ) _ _ (fun g : UJ ε => toM g) :=
  Topology.IsClosedEmbedding.measurableEmbedding (β := Fin n → Fin n → ℂ) (isClosedEmbedding_toM ε)
end ReciprocityTheory.ChartRestriction.DS
