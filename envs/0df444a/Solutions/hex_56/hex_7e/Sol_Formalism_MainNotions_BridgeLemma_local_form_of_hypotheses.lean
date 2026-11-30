-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.local_form_of_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:12:37.307045+00:00
-- url     : https://prove2.me/submissions/3fbf692f-12c5-43e8-a09a-c3adf89d9fc4

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_f3.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LocalFormOfHypotheses
import Theorems.hex_f5.hex_67.Thm_Formalism_MainNotions_BridgeLemma_formAt_of
import Theorems.hex_a0.hex_c5.Thm_Formalism_MainNotions_BridgeLemma_three_le_Tu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) {C' Cl Cg cb Cu cT CT C0 : ℝ}
    (h : Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0) (hR : LocalBesselAndTopKernel.FamilyMidVolume D) (hL : ∀ u, UnitaryVolumeMass.stLem3L0 D u)
    (hW : VanishingOnXAndXPlus.PlaneWaveIsometry D large₂ C' Cl Cg cb Cu cT CT C0) (u : D.what₂.Word) : UnitaryVolumeMass.FormAt D u :=
  formAt_of D u hR (hL u) (fun τ => hW h u τ) (three_le_Tu D large₂ h u) (h.2.1.2.2.2.2.2.2.2.2.1 u).1
end Formalism.MainNotions.BridgeLemma
