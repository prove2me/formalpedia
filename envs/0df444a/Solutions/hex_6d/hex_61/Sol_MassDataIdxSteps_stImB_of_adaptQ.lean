-- Prove2me | solution 1 for MassDataIdxSteps.stImB_of_adaptQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T09:37:03.065169+00:00
-- url     : https://prove2.me/submissions/a80724e4-3585-4fca-a7b2-fe7d1855b0f6

import Definitions.hex_64.hex_30.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ParabolicImageOfBasisAdapted
import Definitions.hex_67.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StRedOfSplitLat
import Definitions.hex_a9.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ParabolicImageOfFrameBasis
import Theorems.hex_c2.hex_e8.Thm_MassDataIdxSteps_parabolic_image_of_frame_basis
import Theorems.hex_f2.hex_0f.Thm_MassDataIdxSteps_stImB_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm MassDataIdxRed Matrix
namespace MassDataIdxSteps
theorem _root_.solution {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (p : TypX X) (h : StAdaptQ X u p) :
    StImB X u p :=
  stImB_of X u p (parabolic_image_of_frame_basis X u p h)
end MassDataIdxSteps
