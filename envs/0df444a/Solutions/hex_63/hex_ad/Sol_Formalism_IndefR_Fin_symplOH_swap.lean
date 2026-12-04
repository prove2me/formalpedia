-- Prove2me | solution 1 for Formalism.IndefR.Fin.symplOH_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:02:04.491154+00:00
-- url     : https://prove2.me/submissions/95c3f61a-256a-4c3b-8c75-9162f13f35b8

import Definitions.hex_27.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
import Definitions.hex_6d.hex_17.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisThA
import Definitions.hex_61.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_StdCharExists
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Theorems.hex_7d.hex_08.Thm_Formalism_IndefR_Fin_symplO_swap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (S T : HSp D)
namespace Formalism.IndefR.Fin
theorem _root_.solution (x y : WO S T) : symplOH S T y x = -symplOH S T x y := by
  unfold symplOH
  rw [symplO_swap, mul_neg]
end Formalism.IndefR.Fin
