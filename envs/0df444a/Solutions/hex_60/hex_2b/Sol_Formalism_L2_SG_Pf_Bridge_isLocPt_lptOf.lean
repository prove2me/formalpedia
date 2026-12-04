-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Bridge.isLocPt_lptOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:39:26.900671+00:00
-- url     : https://prove2.me/submissions/0955131a-4830-46cb-8635-5b095c1a7023

import Mathlib
import Definitions.hex_c7.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgePlace
import Definitions.hex_80.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierTop
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_43.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WittOrthonormalBasis
import Definitions.hex_a0.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFourthCondition
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_94.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgeNC
import Theorems.hex_4e.hex_14.Thm_Formalism_L2_SG_Pf_Bridge_lptOf_fst
import Theorems.hex_a3.hex_27.Thm_Formalism_L2_SG_Pf_Bridge_lptOf_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Bridge
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism.L2.SG.RealObj.InfCut
variable {K : Type} [Field K] (σ : K →+* ℂ) (κ : ℂ) (r : ℕ)
namespace Formalism.L2.SG.Pf.Bridge
theorem _root_.solution (hκ0 : κ ≠ 0) (w : Formalism.MainNotions.S.Point K (r + 1)) :
    Formalism.FourierDecayAlt.D.IsLocPt (lptOf σ κ r 0 w.1) (r + 1) :=
  ⟨lptOf_mem σ κ r hκ0 w.1 0 w.2.1, by unfold Formalism.FourierDecayAlt.D.ptSize; rw [lptOf_fst]; exact w.2.2⟩
end Formalism.L2.SG.Pf.Bridge
