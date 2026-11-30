-- Prove2me | solution 1 for PIW.MassDataColumns.class_sets_equal_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:14:09.571592+00:00
-- url     : https://prove2.me/submissions/f08b36c8-b0bc-4d26-8cce-05fa97e8461e

import Definitions.hex_7d.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_ClassCount
import Definitions.hex_08.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Bridge
import Definitions.hex_e8.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxGroup
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_f4.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_Transfer
import Theorems.hex_2d.hex_00.Thm_PIW_MassDataColumns_card_dc_congr
import Theorems.hex_72.hex_7f.Thm_PIW_MassDataColumns_map_Ku
import Theorems.hex_84.hex_00.Thm_PIW_MassDataColumns_map_iotaF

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
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.PoincareInHH PI.MassDataKppVolLemmas
open scoped TensorProduct
open Matrix
namespace PIW.MassDataColumns
theorem _root_.solution : ClassBijStep := by
  intro D X hb hK u hGF _hL
  exact card_dc_congr (hE X hb u) _ _ _ _ (map_iotaF X hb u hGF) (map_Ku X hb hK u)
end PIW.MassDataColumns
