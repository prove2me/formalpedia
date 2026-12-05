-- Prove2me | solution 1 for P2M_Formalism_L2_SG_PoincareAmplitudeLowerBounds_rowsSumC_of__3e56c60573fb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:53:55.311021+00:00
-- url     : https://prove2.me/submissions/d65e2c81-2a42-4ff6-aa8b-00f2a062c742

import Definitions.hex_db.hex_6b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowFormAllOf
import Definitions.hex_a3.hex_ab.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_UnipotentInLevelSubgroup
import Definitions.hex_e9.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ColDictPf
import Definitions.hex_7f.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowsSumCPf
import Definitions.hex_c9.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpValAll
import Theorems.hex_a0.hex_da.Thm_Formalism_L2_SG_PoincareAmplitudeLowerBounds_ampValLowerAll_of
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_6c.hex_cf.Thm_Formalism_L2_SG_PoincareAmplitudeLowerBounds_rowsSumC_of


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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareAmplitudeLowerBounds
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.SpectralTiesReal Formalism.L2.SG.RowsConc Formalism.L2.SG.RealObj
namespace Formalism.L2.SG.PoincareAmplitudeLowerBounds
theorem _root_.solution (hFC : FormulaC) (hVP : Formalism.L2.SG.VolPin.VolPinGC) : RowsSumC :=
  rowsSumC_of hFC (ampValLowerAll_of hVP)
end Formalism.L2.SG.PoincareAmplitudeLowerBounds
