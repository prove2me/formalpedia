-- Prove2me | solution 2 for Formalism.L2.KerInert.MMOnb.tE_mul_l
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T18:46:04.050677+00:00
-- url     : https://prove2.me/submissions/6f47fb56-c60a-4655-9a2e-1240495e026a

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_e4.hex_64.Thm_Formalism_L2_KerInert_MMOnb_trace_K_mul
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj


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
variable (D : D7)
namespace Formalism.L2.KerInert.MMOnb
theorem _root_.solution (κ : D.host.K) (y z : D.host.E) :
    ((Algebra.trace D.host.K D.host.E ((κ : D.host.E) * y * D.host.conj z) : D.host.K) : D.host.E) =
      (κ : D.host.E) * (Algebra.trace D.host.K D.host.E (y * D.host.conj z) : D.host.E) := by
  rw [mul_assoc, trace_K_mul, IntermediateField.coe_mul]
end Formalism.L2.KerInert.MMOnb
