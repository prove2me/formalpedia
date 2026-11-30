-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.torep_exp_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:02:39.522051+00:00
-- url     : https://prove2.me/submissions/98320385-2fc1-4a71-b38b-aac9a755dcd8

import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d0.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousTorepK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution (d : Fin n → ℂ) :
    NormedSpace.exp (Matrix.diagonal d) = Matrix.diagonal (fun a => Complex.exp (d a)) := by
  rw [Matrix.exp_diagonal]
  congr 1
  funext a
  have e1 : NormedSpace.exp d a = NormedSpace.exp (d a) := by
    first
    | exact NormedSpace.map_exp (Pi.evalRingHom (fun _ : Fin n => ℂ) a) (continuous_apply a) d
    | exact NormedSpace.Pi.exp_apply d a
    | exact NormedSpace.exp_apply d a
  rw [e1, Complex.exp_eq_exp_ℂ]
end ReciprocityTheory.ChartRestriction.DS.HW
