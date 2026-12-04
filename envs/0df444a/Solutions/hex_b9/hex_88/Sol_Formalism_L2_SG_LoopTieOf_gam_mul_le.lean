-- Prove2me | solution 1 for Formalism.L2.SG.LoopTieOf.gam_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:43:45.873639+00:00
-- url     : https://prove2.me/submissions/575be12c-4a46-4219-a570-08c97b722b1c

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_52.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LoopsCut
import Definitions.hex_d1.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTieOf
import Theorems.hex_d4.hex_c6.Thm_Formalism_MainNotions_BridgeLemma_gaG_nonneg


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
theorem _root_.solution (hG : GamPin Y) {large₂ : SizeData₂ D} {T : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ}
    (L : LoopTie D large₂ T u u' C1) (hFo : UnitaryVolumeMass.FormAt D u) {a B : ℝ}
    (h : a ≤ massRows D L.F0 L.what₂ * dimPi (hc := D.hcW) u * B) :
    (Y.tO u u').Gam1 * a ≤ (D.duS u : ℝ) * B := by
  rw [hG u u', ← hFo L.F0 L.flag_e_eq_hyperbolic L.formsAtZero L.what₂ L.isRows]
  calc gaG D * a ≤ gaG D * (massRows D L.F0 L.what₂ * dimPi (hc := D.hcW) u * B) :=
        mul_le_mul_of_nonneg_left h (Formalism.MainNotions.BridgeLemma.gaG_nonneg D)
    _ = gaG D * massRows D L.F0 L.what₂ * dimPi (hc := D.hcW) u * B := by ring
end Formalism.L2.SG.LoopTieOf
