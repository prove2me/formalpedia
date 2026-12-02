-- Prove2me | solution 1 for Formalism.IndefR.Fin.PDB.supp_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T12:07:38.086608+00:00
-- url     : https://prove2.me/submissions/25c5d289-8934-4ce1-bb6c-dbf1495be1fb

import Definitions.hex_f4.hex_39.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualB
import Definitions.hex_5c.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsNatIntFMat
import Theorems.hex_0c.hex_24.Thm_Formalism_IndefR_Fin_PDB_splitIdem_eps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.PDB
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fin.PDB
theorem _root_.solution {e' : AE D} (he : IsSplitIdem D e') {V : HSp D} {g : GA D V} (hg : SuppAt e' V g) (i j : Fin V.rank) :
    (mt V g - 1) i j * fI D = (mt V g - 1) i j := by
  unfold SuppAt at hg
  conv_lhs => rw [← hg i j]
  rw [mul_right_comm, splitIdem_eps he, hg i j]
end Formalism.IndefR.Fin.PDB
