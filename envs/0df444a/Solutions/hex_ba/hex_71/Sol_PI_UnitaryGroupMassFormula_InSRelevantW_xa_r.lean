-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.InSRelevantW.xa_r
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:37:23.930112+00:00
-- url     : https://prove2.me/submissions/1f801b2a-37c4-4087-81d5-ec8bb736a03b

import Mathlib
import Definitions.hex_6f.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_FourParts
import Definitions.hex_aa.hex_4c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelevantCarrierNonempty_InSCarrierNonempty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.InSRelevantW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.FourParts
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.UnitaryGroupMassFormula.InSRelevantW
theorem _root_.solution {T : E} (G : FlagG S r T) : G.Xa r = G.X := by
  have hset : {i : Fin r | i.1 < r} = Set.univ := Set.eq_univ_of_forall fun i => i.2
  unfold FlagG.Xa FlagG.X
  rw [hset, Set.image_univ]
end PI.UnitaryGroupMassFormula.InSRelevantW
