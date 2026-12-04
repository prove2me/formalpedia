-- Prove2me | solution 1 for Formalism.IndefR.Fin.symplO_sum_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:07:26.353201+00:00
-- url     : https://prove2.me/submissions/f1ecfead-15aa-4852-8620-363fb5088459

import Definitions.hex_76.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceInst
import Definitions.hex_fe.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceSum
import Theorems.hex_4e.hex_00.Thm_Formalism_IndefR_Fin_symplO_add_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D)
namespace Formalism.IndefR.Fin
theorem _root_.solution {ι : Type*} (x : WO S T) (s : Finset ι) (y : ι → WO S T) :
    symplO S T x (∑ i ∈ s, y i) = ∑ i ∈ s, symplO S T x (y i) :=
  map_sum (AddMonoidHom.mk' (fun y => symplO S T x y) (fun y y' => symplO_add_right S T x y y')) y s
end Formalism.IndefR.Fin
