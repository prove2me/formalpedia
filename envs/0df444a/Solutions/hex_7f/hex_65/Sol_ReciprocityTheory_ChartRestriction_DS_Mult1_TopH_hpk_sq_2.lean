-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.hpk_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:50:11.946538+00:00
-- url     : https://prove2.me/submissions/57f4bfc6-0a25-43de-bdb0-b90bbdca06d4

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_bc.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSchurW
import Definitions.hex_e4.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HpkMulVecMulVec
import Theorems.hex_a4.hex_be.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_hpk_mulVec_mulVec
import Theorems.hex_ef.hex_3b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_mat_eq_of_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
theorem _root_.solution : Hpk k r * Hpk k r = 1 := mat_eq_of_mulVec (fun v => by
  rw [← Matrix.mulVec_mulVec, hpk_mulVec_mulVec, Matrix.one_mulVec])
end ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
