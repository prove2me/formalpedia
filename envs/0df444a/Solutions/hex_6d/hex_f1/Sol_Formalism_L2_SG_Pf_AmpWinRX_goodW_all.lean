-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AmpWinRX.goodW_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T20:44:50.840488+00:00
-- url     : https://prove2.me/submissions/2eb3b68b-79d1-47cb-b6c2-c73f8f335c57

import Mathlib
import Definitions.hex_ac.hex_6d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalDoubleCoset
import Definitions.hex_39.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RMeasP
import Definitions.hex_8b.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpWinRX
import Theorems.hex_24.hex_0c.Thm_Formalism_L2_SG_LocWSOf_goodW_of
import Theorems.hex_ae.hex_be.Thm_Formalism_L2_SG_Pf_colsTypeTr
import Theorems.hex_e3.hex_94.Thm_Formalism_L2_SG_Pf_haarTr
import Theorems.hex_14.hex_df.Thm_Formalism_L2_SG_Pf_zTr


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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.LocWSOf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AmpWinRX
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Full X} {hF : FinX Y} (hI : SIso D.s (sOf hF)) {θ : ℝ} (C : Choice X θ)
  (u u' : D.what₂.Word)
namespace Formalism.L2.SG.Pf.AmpWinRX
theorem _root_.solution (τ : D.what₂.Tau) : GoodW D τ u u' θ (locW C u u' τ) :=
  goodW_of C u u' τ (Formalism.L2.SG.Pf.colsTypeTr C u τ) (Formalism.L2.SG.Pf.colsTypeTr C u' τ) (Formalism.L2.SG.Pf.zTr C u τ)
    (Formalism.L2.SG.Pf.zTr C u' τ) (Formalism.L2.SG.Pf.haarTr C τ)
end Formalism.L2.SG.Pf.AmpWinRX
