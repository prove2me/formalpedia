-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AmpWinLoc.sf_muNl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:29:54.754834+00:00
-- url     : https://prove2.me/submissions/a7abede6-dc3f-4257-857e-23ec6b6b9d75

import Mathlib
import Definitions.hex_1d.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocFactorAll
import Definitions.hex_ce.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BaseOfCore
import Definitions.hex_90.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_L2SGPhiOfNeZeroAndLtInfty
import Definitions.hex_9b.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpWinLoc
import Theorems.hex_c5.hex_fc.Thm_Formalism_L2_SG_Pf_AmpWinLoc_eT_emb
import Theorems.hex_6e.hex_c3.Thm_Formalism_L2_SG_Pf_AmpWinLoc_muNB_haar
import Theorems.hex_fe.hex_05.Thm_Formalism_L2_SG_Pf_AmpWinLoc_map_muNl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.QuantumDeterminants
  Formalism.L2.SG.Pf.Choice
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AmpWinLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {θ : ℝ} (C : Choice X θ) (u : D.what₂.Word) (τ : D.what₂.Tau)
namespace Formalism.L2.SG.Pf.AmpWinLoc
theorem _root_.solution (hθ : 0 < θ) : SigmaFinite (muNl C τ (vOf X τ)) := by
  refine SigmaFinite.of_map _ (eT_emb C τ (vOf X τ)).measurable.aemeasurable ?_
  rw [map_muNl C τ hθ]
  exact (muNB_haar (D := D) hθ).1
end Formalism.L2.SG.Pf.AmpWinLoc
