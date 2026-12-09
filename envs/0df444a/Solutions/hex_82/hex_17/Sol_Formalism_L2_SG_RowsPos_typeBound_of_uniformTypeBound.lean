-- Prove2me | solution 1 for Formalism.L2.SG.RowsPos.typeBound_of_uniformTypeBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T18:42:45.762561+00:00
-- url     : https://prove2.me/submissions/1dbd536a-b87b-42f2-8b25-f3d7aced26c0

import Mathlib
import Definitions.hex_b1.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KloostermanDiagonalOfType
import Definitions.hex_14.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DiagCLC
import Definitions.hex_3a.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PairsDegCutCOfSteps
import Definitions.hex_88.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowsPos
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.MainNotions.S.Cnt Formalism.MainNotions.KappaEndpoints Formalism.L2.SG.KappaOffDiagonal Formalism.L2.SG.RowsConc Formalism.FourierDecayAlt
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RowsPos
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.RowsPos
theorem _root_.solution (h : TypeC) : TypeP := by
  intro Cg cb Cw cT CT C0 _ _
  obtain ⟨CH, Ch, Cp, h1, h2, h3, h4⟩ := h Cg cb Cw cT CT C0
  refine ⟨CH, Ch, Cp, h1, h2, h3, fun Cs hCs => ?_⟩
  obtain ⟨C₀, h5⟩ := h4 Cs hCs
  refine ⟨C₀, fun C hC => ?_⟩
  obtain ⟨C'₀, Cl₀, h6⟩ := h5 C hC
  exact ⟨C'₀, Cl₀, fun C' Cl hC' hCl D large₂ X Y u _ hK hT => h6 C' Cl hC' hCl D large₂ X Y u hK hT⟩
end Formalism.L2.SG.RowsPos
