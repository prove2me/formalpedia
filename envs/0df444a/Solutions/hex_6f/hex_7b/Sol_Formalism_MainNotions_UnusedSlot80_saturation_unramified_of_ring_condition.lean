-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.saturation_unramified_of_ring_condition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:53:28.024535+00:00
-- url     : https://prove2.me/submissions/880d876c-a331-4207-b696-96f517985587

import Mathlib
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Theorems.hex_be.hex_bb.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW_finrank_one_of_bij__a57de72e7ded
import Theorems.hex_07.hex_30.Thm_Formalism_MainNotions_UnusedSlot80_SatW_sat_of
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.UnusedSlot80
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9 D HW F) : SaturationEtale D HW F := by
  intro l _ K LL h h5
  have hbij : Function.Bijective (algebraMap ↥(K0 K) ↥K.1) :=
    ⟨(algebraMap ↥(K0 K) ↥K.1).injective,
      fun y => ⟨⟨y.1, IntermediateField.mem_inf.mpr ⟨y.2, h.1 y.2⟩⟩, Subtype.ext rfl⟩⟩
  exact SatW.sat_of _ (fun a b hab => Subtype.ext hab) ((HW l).W_s K 1 LL h.2.2)
    (fun e => h.2.1 (((D.loc l).PD_p K).symm.trans e)) (SatW.finrank_one_of_bij' hbij) (h9 l K 1 LL h.2.2)
end Formalism.MainNotions.UnusedSlot80
