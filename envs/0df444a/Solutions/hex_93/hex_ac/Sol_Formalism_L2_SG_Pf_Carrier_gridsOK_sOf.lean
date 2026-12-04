-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.gridsOK_sOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:18:53.003099+00:00
-- url     : https://prove2.me/submissions/d0cab62f-3da4-44ef-97ea-8a6a5727e7bf

import Mathlib
import Definitions.hex_a0.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierInOf
import Definitions.hex_80.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierTop
import Definitions.hex_e5.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierSizes
import Definitions.hex_61.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierBase
import Definitions.hex_ec.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierTopOf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_3d.hex_6c.Thm_Formalism_L2_SG_Pf_CarrierSz_gridsOK_hyp
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier
attribute [local instance] Formalism.BasicNotions.Host.cmStar instCM
open Formalism.L2.SG.RealObj
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
variable {X} {u u' : D.what₂.Word}
namespace Formalism.L2.SG.Pf.Carrier
theorem _root_.solution (I : CarrierIn X u u') (large₂ : SizeData₂ D) {C' Cl Cg cb Cu cT CT : ℝ}
    (h : Formalism.MainNotions.S.StandingHypotheses D large₂ C' Cl Cg cb Cu cT CT) (hCl : Formalism.L2.SG.Pf.CarrierSz.ClCut 0 ≤ Cl)
    (hr : I.G.r = D.R.rS) (hDel : I.G.Del = (D.s.Del : ℝ))
    (hg : ∀ j, I.grid j = Formalism.L2.SG.Pf.CarrierSz.gridOf (I.G.place (I.pl j)) I.l (4 * Formalism.FourierDecayAlt.C.Kst * (I.G.r + 1)))
    (hg1 : ∀ j, I.grid1 j =
      Formalism.L2.SG.Pf.CarrierSz.grid1Of (I.G.place (I.pl j)) I.l (4 * Formalism.FourierDecayAlt.C.Kst * (I.G.r + 1))) :
    Formalism.FourierDecayAlt.C.GridsOK (sOf I) :=
  Formalism.L2.SG.Pf.CarrierSz.gridsOK_hyp D large₂ h hCl (sOf I) hr hDel hg hg1
end Formalism.L2.SG.Pf.Carrier
