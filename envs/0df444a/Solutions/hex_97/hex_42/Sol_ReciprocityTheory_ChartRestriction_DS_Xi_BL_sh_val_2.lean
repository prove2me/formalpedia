-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.Xi.BL.sh_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:20:49.510846+00:00
-- url     : https://prove2.me/submissions/7cb95ced-6ac3-429f-81ae-10b38f416824

import Definitions.hex_84.hex_93.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_InductiveHeisenbergInputs
import Definitions.hex_62.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_MatExtBvec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Xi
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
open ReciprocityTheory.ChartRestriction.DS.Xi.BL
variable {k r' : ℕ}
theorem solution (q : Fin (2 * r' + k + 1)) : (sh q).val = q.val + 1 := by 
  rfl
