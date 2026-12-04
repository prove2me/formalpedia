-- Prove2me | solution 1 for Formalism.L2.SG.RowsConc.rowLoopsC_of_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:44:04.149708+00:00
-- url     : https://prove2.me/submissions/b15426f2-4cc5-4f1e-9608-b416c93ad46b

import Mathlib
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsOther
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
import Definitions.hex_4b.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataConc
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Theorems.hex_f6.hex_36.Thm_Formalism_L2_SG_RowsConc_dd_nonneg
import Theorems.hex_66.hex_9c.Thm_Formalism_L2_SG_RowsOther_loopsInput_of_amp
import Theorems.hex_ef.hex_af.Thm_Formalism_L2_SG_RowsOther_rowLoops_of_input
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RowsConc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.RowsConc
theorem _root_.solution (hL : PN.LoopCores) (hSub : PB.SubFamily) (hc : LoopsCutC) :
    RowLoopsC := by
  intro Cg cb Cw cT CT C0 A
  obtain ⟨C, hC, hK⟩ := hc Cg cb Cw cT CT C0 A
  obtain ⟨K₀, hJ⟩ := Formalism.L2.SG.RowsOther.rowLoops_of_input hL hSub C hC
  obtain ⟨C'₀, Cl₀, h⟩ := hK K₀
  refine ⟨C'₀, Cl₀, fun C' Cl h1 h2 D large₂ X Y u u' hH hT ha => ?_⟩
  obtain ⟨Al, NT, Gam, Xi, hA1, hP, hX, h6, hAmp⟩ := h C' Cl h1 h2 D large₂ X Y u u' hH hT
  exact hJ _ _ _ _ _ (Y.tO u u') D.R.k D.R.rS D.R.f Al large₂.sc.b (X.B.g : ℝ) D.host.v NT Gam Xi (ddC X Y u u')
    hA1 hP hX h6 (dd_nonneg hT u u') ha
    (Formalism.L2.SG.RowsOther.loopsInput_of_amp _ ha.2.2.le _ _ _ _ _ _ _ _ _ _ _ hAmp)
end Formalism.L2.SG.RowsConc
