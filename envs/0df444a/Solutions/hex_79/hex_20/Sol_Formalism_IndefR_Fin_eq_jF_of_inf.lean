-- Prove2me | solution 1 for Formalism.IndefR.Fin.eq_jF_of_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:09:50.645129+00:00
-- url     : https://prove2.me/submissions/458bb856-7009-484d-a340-5ecb067f4dd7

import Definitions.hex_66.hex_f6.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatAnn
import Definitions.hex_cb.hex_44.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FiniteIdempotentMulEq
import Theorems.hex_c6.hex_d0.Thm_Formalism_IndefR_Fin_inf_mul
import Theorems.hex_fd.hex_fd.Thm_Formalism_IndefR_Fin_finite_idempotent_mul_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Datum
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
namespace Formalism.IndefR.Fin
theorem _root_.solution (z : AE D) (hz : infPart D z = 0) : z = jF D (finPart D z) := by
  have h1 : pairA D.host.F 1 0 + pairA D.host.F 0 1 = (1 : AF D.host.F) := Prod.ext (add_zero _) (zero_add _)
  calc z = algebraMap (AF D.host.F) (AE D) (pairA D.host.F 1 0 + pairA D.host.F 0 1) * z := by rw [h1, map_one, one_mul]
    _ = jF D (finPart D z) := by rw [map_add, add_mul, inf_mul, hz, map_zero, zero_add, finite_idempotent_mul_eq]
end Formalism.IndefR.Fin
