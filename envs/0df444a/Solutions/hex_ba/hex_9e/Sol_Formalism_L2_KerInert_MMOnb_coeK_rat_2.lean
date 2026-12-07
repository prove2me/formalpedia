-- Prove2me | solution 2 for Formalism.L2.KerInert.MMOnb.coeK_rat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:33:06.060407+00:00
-- url     : https://prove2.me/submissions/060eff36-9278-4f56-940c-8c6b4c02f207

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MMOnb
variable {D : D7}
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.FrobeniusOrbits
theorem solution (D : D7) (r : ℚ) : (((r : D.host.K)) : D.host.E) = (r : D.host.E) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
