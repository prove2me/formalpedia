-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.DecInf.coef_cons
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T14:32:06.184326+00:00
-- url     : https://prove2.me/submissions/ff0967e3-b228-4174-a9b9-2d5a884135c3

import Definitions.hex_2a.hex_34.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundJ
import Definitions.hex_dd.hex_d1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothDS
import Definitions.hex_cd.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothA
import Definitions.hex_c0.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_SumFlatMapMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.DecInf
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace ReciprocityTheory.ChartRestriction.DS.DecInf
theorem _root_.solution (p : Fin n × Fin n) (w : List (Fin n × Fin n)) (b : Bool) (s : Fin w.length → Bool) :
    coefOf (p :: w) (Fin.cons b s : Fin (w.length + 1) → Bool) = (if b then Complex.I else 1) * coefOf w s := by
  unfold coefOf
  exact Fin.prod_univ_succ _
end ReciprocityTheory.ChartRestriction.DS.DecInf
