-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.Xi.BL.wp_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:20:49.427106+00:00
-- url     : https://prove2.me/submissions/fb794f26-e202-4137-b874-1d12f9d242af

import Definitions.hex_c2.hex_97.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_HermitianFormLiftVecFirstVector
import Definitions.hex_81.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_HermExpand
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
variable (k n : ℕ)
theorem solution (i : Fin (k - 1)) : (wp k n i).val = n + (i.val + 1) := by 
  rfl
