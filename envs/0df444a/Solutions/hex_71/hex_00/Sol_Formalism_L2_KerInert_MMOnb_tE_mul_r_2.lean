-- Prove2me | solution 2 for Formalism.L2.KerInert.MMOnb.tE_mul_r
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T18:46:07.907513+00:00
-- url     : https://prove2.me/submissions/137d7b57-b0bc-48ef-9387-6279346932a9

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_e4.hex_64.Thm_Formalism_L2_KerInert_MMOnb_trace_K_mul
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul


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
    ((Algebra.trace D.host.K D.host.E (y * D.host.conj ((κ : D.host.E) * z)) : D.host.K) : D.host.E) =
      D.host.conj (κ : D.host.E) * (Algebra.trace D.host.K D.host.E (y * D.host.conj z) : D.host.E) := by
  have e : y * D.host.conj ((κ : D.host.E) * z) = ((G0.cK D κ : D.host.K) : D.host.E) * (y * D.host.conj z) := by
    rw [map_mul]; show _ = D.host.conj (κ : D.host.E) * _; ring
  rw [e, trace_K_mul, IntermediateField.coe_mul]
  rfl
end Formalism.L2.KerInert.MMOnb
