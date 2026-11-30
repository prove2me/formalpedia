-- Prove2me | solution 1 for P2M_PIW_MassDataColumns_colsDimStep_of__7f83ece10b74
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:52:27.055251+00:00
-- url     : https://prove2.me/submissions/b383151a-03ac-454d-9c2e-79469a96dd3b

import Definitions.hex_87.hex_0e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_Development
import Definitions.hex_0c.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_ColsDimStepOf
import Theorems.hex_da.hex_ab.Thm_Formalism_L2_SG_ColsDim_columns_dimension


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.PoincareInHH
namespace PIW.MassDataColumns
theorem _root_.solution (hGF : ∀ I : Formalism.MainNotions.S.AutInst, AdBridgeGF I) (hN : NeatKuStep) (hF : ClassFinStep)
    (hC : ClassCountStep') : ColsDimStep := by
  intro D X hb hK u hMT hL
  have hS := hN X u hK
  have hFin := hF X u hK
  have hcount := hC X hb hK u (hGF _) hMT hL hS hFin
  have hdim := (Formalism.L2.SG.ColsDim.columns_dimension _ _ _ ℂ _ (PoincareSetting.iotaI X u) (PoincareSetting.iotaF X u)
    (PoincareSetting.Ku X u hK) (PoincareSetting.Ku X u hK) (PoincareSetting.psiK X u hK) (PoincareSetting.piRep X u) le_rfl hS hFin
    inferInstance).2
  have hdim' : Module.finrank ℂ (PoincareSetting.Cu X u hK) = Module.finrank ℂ (X.Vpi u) *
      Nat.card (Formalism.L2.SG.ColsDim.Classes (PoincareSetting.iotaF X u) (PoincareSetting.Ku X u hK)) := hdim
  rw [hdim', Nat.cast_mul, hcount]
end PIW.MassDataColumns
