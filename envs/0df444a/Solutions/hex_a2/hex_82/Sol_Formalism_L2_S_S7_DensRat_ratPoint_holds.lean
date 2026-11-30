-- Prove2me | solution 1 for Formalism.L2.S.S7.DensRat.ratPoint_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:55:20.759478+00:00
-- url     : https://prove2.me/submissions/911816a2-4b93-4cfc-a695-5d6fa24451a3

import Definitions.hex_10.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_DensDefs
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_5d.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_DensRat
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_44.hex_e7.Thm_Formalism_UG_Final_RatPtsLe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.S7 Formalism.L2.S.S7.DensRat
open NumberField
open scoped Matrix
open Formalism.MainNotions.S Formalism.L2.S.S7.DensDefs
namespace Formalism.L2.S.S7.DensRat
theorem _root_.solution (I : AutInst) : RatPoint I := by
  intro g hg
  have hf : Formalism.UG.bc (Formalism.UG.inclE (F := I.F) (Af I.F)) g ∈ Formalism.UG.UPts I.cm.sig I.J (Af I.F) :=
    Formalism.UG.Final.RatPtsLe I.F I.E (Fin I.n) I.cm.sig I.J (Af I.F) (Subgroup.mem_map_of_mem _ hg)
  let x : I.GA := (fun v => ratReal I g hg v, ⟨_, hf⟩)
  have hx : x ∈ I.GFset := ⟨g, hg, fun v => rfl, rfl⟩
  exact ⟨x, hx, ratM_eq I hx g rfl⟩
end Formalism.L2.S.S7.DensRat
