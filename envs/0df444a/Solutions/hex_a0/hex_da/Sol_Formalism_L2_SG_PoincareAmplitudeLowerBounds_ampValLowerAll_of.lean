-- Prove2me | solution 1 for Formalism.L2.SG.PoincareAmplitudeLowerBounds.ampValLowerAll_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:29:31.324436+00:00
-- url     : https://prove2.me/submissions/fe8390f4-cd5e-4914-8f8f-8f656f73a9f3

import Definitions.hex_db.hex_6b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowFormAllOf
import Definitions.hex_a3.hex_ab.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_UnipotentInLevelSubgroup
import Definitions.hex_e9.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ColDictPf
import Definitions.hex_7f.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowsSumCPf
import Definitions.hex_c9.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpValAll
import Theorems.hex_59.hex_1b.Thm_Formalism_L2_SG_Pf_ampValLowerC_vR
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2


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
theorem _root_.solution (hVP : Formalism.L2.SG.VolPin.VolPinGC) : AmpValLowerAll := by
  intro D T u u' i0 i0' νq _ hSt _ hi _ hNuP
  exact Formalism.L2.SG.Pf.ampValLowerC_vR T.X T.Y u u' i0 i0' νq hSt hi hNuP hVP
end Formalism.L2.SG.PoincareAmplitudeLowerBounds
