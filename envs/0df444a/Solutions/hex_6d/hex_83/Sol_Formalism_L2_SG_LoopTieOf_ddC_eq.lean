-- Prove2me | solution 1 for Formalism.L2.SG.LoopTieOf.ddC_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:38:57.055657+00:00
-- url     : https://prove2.me/submissions/dd77df9a-ce44-4595-95e8-16e879b9d268

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_52.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LoopsCut
import Definitions.hex_d1.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTieOf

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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LoopTieOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Full X} {hF : FinX Y} {hI : SIso D.s (sOf hF)}
namespace Formalism.L2.SG.LoopTieOf
theorem _root_.solution (hCT : Formalism.L2.SG.RowsConc.ConcTie X Y) (u u' : D.what₂.Word) :
    Formalism.L2.SG.RowsConc.ddC X Y u u' = (D.duS u : ℝ) * Formalism.MainNotions.BridgeLemma.rDD D u' := by
  obtain ⟨-, -, h3, h4, -⟩ := hCT
  unfold Formalism.L2.SG.RowsConc.ddC Formalism.MainNotions.BridgeLemma.rDD
  rw [h3, h3, h4]
  ring
end Formalism.L2.SG.LoopTieOf
