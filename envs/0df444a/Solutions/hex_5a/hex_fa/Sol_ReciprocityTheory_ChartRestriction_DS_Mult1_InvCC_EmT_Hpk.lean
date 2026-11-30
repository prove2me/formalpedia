-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.EmT_Hpk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:14:42.520139+00:00
-- url     : https://prove2.me/submissions/a8cc15f1-e506-4c7d-aeb9-e6a8110c1094

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_0d.hex_20.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCCA
import Theorems.hex_d0.hex_b1.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_hpk_conjT
import Theorems.hex_55.hex_ba.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_Em_conjT
import Theorems.hex_35.hex_3b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_Hb_conjT
import Theorems.hex_9b.hex_22.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_Hpk_Em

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
open scoped ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
theorem _root_.solution : (Em k r)ᵀ * Hpk k r = Hb k * (Em k r)ᵀ := by
  have h := congrArg Matrix.conjTranspose (Hpk_Em (k := k) (r := r))
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Em_conjT, hpk_conjT, Hb_conjT] at h
  exact h
end ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
