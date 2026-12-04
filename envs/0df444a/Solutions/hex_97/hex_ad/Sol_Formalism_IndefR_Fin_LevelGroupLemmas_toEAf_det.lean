-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.toEAf_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:56:58.785061+00:00
-- url     : https://prove2.me/submissions/25ead90d-526a-47fa-a936-4d83512fdfad

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_fe.hex_1a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TameAtOne
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Mathlib.NumberTheory.NumberField.ClassNumber
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
import Theorems.hex_88.hex_6f.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_finE_val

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
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
set_option maxHeartbeats 1000000
namespace Formalism.IndefR.Fin.LevelGroupLemmas
theorem _root_.solution {V : HSp D} {g : GA D V} {β : GL (Fin V.rank) (Lev.EAf D)}
    {y : GL (Fin V.rank) (Formalism.L2.Herm.intAf D.host.F D.host.E)} (hy : Formalism.L2.DIV.frGL β y = Lev.finE V g) :
    toEAf D (mt V g).det =
      (((Matrix.GeneralLinearGroup.det y : (Formalism.L2.Herm.intAf D.host.F D.host.E)ˣ) :
        Formalism.L2.Herm.intAf D.host.F D.host.E) : Lev.EAf D) := by
  obtain ⟨d, hd⟩ : ∃ d : (Formalism.L2.Herm.intAf D.host.F D.host.E)ˣ, d = Matrix.GeneralLinearGroup.det y := ⟨_, rfl⟩
  rw [← hd]
  have h1 : toEAf D (mt V g).det =
      ((Lev.finE V g : GL (Fin V.rank) (Lev.EAf D)) : Matrix (Fin V.rank) (Fin V.rank) (Lev.EAf D)).det := by
    rw [finE_val, RingHom.map_det]; rfl
  rw [h1, ← hy]
  show ((β : Matrix (Fin V.rank) (Fin V.rank) (Lev.EAf D)) *
    (y : Matrix (Fin V.rank) (Fin V.rank) (Formalism.L2.Herm.intAf D.host.F D.host.E)).map
      (Formalism.L2.Herm.intAf D.host.F D.host.E).subtype *
    ((β⁻¹ : GL (Fin V.rank) (Lev.EAf D)) : Matrix (Fin V.rank) (Fin V.rank) (Lev.EAf D))).det = _
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Matrix.det_one, one_mul, hd]
  exact (RingHom.map_det (Formalism.L2.Herm.intAf D.host.F D.host.E).subtype _).symm
end Formalism.IndefR.Fin.LevelGroupLemmas
