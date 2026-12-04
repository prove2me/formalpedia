-- Prove2me | solution 1 for Formalism.IndefR.Fin.finPart_jF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:37:12.77757+00:00
-- url     : https://prove2.me/submissions/5dcfa5e7-4cc4-44af-b687-953302581b79

import Definitions.hex_66.hex_f6.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatAnn
import Definitions.hex_cb.hex_44.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FiniteIdempotentMulEq
import Theorems.hex_a4.hex_1f.Thm_Formalism_IndefR_Fin_finPart_tmul
import Theorems.hex_3a.hex_d2.Thm_Formalism_IndefR_Fin_jF_tmul
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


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
theorem _root_.solution (y : Af D.host.F ⊗[D.host.F] D.host.E) : finPart D (jF D y) = y := by
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul a e => rw [jF_tmul, finPart_tmul]; rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]
end Formalism.IndefR.Fin
