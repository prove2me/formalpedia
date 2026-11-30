-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.Lat.isIntM_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:59:15.332158+00:00
-- url     : https://prove2.me/submissions/08698af2-0165-4f9c-a7b2-d11962d88014

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas Formalism.IndefR.Fin.LevelGroupLemmas.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fin.LevelGroupLemmas.Lat
theorem _root_.solution {a b c : ℕ} {N : Matrix (Fin c) (Fin b) (EAf D)} {M : Matrix (Fin b) (Fin a) (EAf D)}
    (hN : IsIntM N) (hM : IsIntM M) : IsIntM (N * M) := fun i j => by
  rw [Matrix.mul_apply]
  exact sum_mem (fun k _ => mul_mem (hN i k) (hM k j))
end Formalism.IndefR.Fin.LevelGroupLemmas.Lat
