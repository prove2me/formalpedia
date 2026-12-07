-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.L1.anIso_constantCoeff_dblInt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:31:17.71349+00:00
-- url     : https://prove2.me/submissions/1de00fca-1d18-4ff1-aa42-27bdcbde4304

import Mathlib
import Definitions.hex_fa.hex_90.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgAnWp
import Definitions.hex_4e.hex_0a.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgAnIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open PowerSeries Formalism.G Formalism.LT Formalism.L2.Th1.CM
open Formalism.L2.Th1
variable {K K' : Type} [Field K] [Field K'] (φ : K →+* K')
theorem solution (e : PowerSeries K) :
    PowerSeries.constantCoeff (C.dblInt e) = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
