-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet.continuous_rmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:15:01.816409+00:00
-- url     : https://prove2.me/submissions/ab295dcd-ab20-4074-8ffd-e099a23769e6

import Definitions.hex_a8.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriHaar
import Definitions.hex_92.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriUniq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}
open ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet
namespace ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet
theorem _root_.solution (g : TriCo N) : Continuous fun t : TriCo N => triCoOf (upMat t * upMat g) :=
  continuous_triCoOf.comp (continuous_upMat.matrix_mul continuous_const)
end ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet
