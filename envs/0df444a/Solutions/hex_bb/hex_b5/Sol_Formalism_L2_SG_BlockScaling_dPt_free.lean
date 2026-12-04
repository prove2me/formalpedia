-- Prove2me | solution 1 for Formalism.L2.SG.BlockScaling.dPt_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:31:48.546352+00:00
-- url     : https://prove2.me/submissions/62281363-803b-4384-bb74-6cf472dcbf8a

import Definitions.hex_d6.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgeOrbVecFin
import Definitions.hex_1d.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ModelMeasure
import Definitions.hex_f9.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_StandardCoordinates
import Definitions.hex_93.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PiMeasureScaling
import Definitions.hex_79.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_TriangularProducts
import Definitions.hex_be.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_QuotientSpan
import Definitions.hex_7b.hex_52.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealConjugatorData
import Definitions.hex_50.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RootPatterns
import Definitions.hex_79.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BlockScaling
import Theorems.hex_c8.hex_89.Thm_Formalism_L2_SG_BlockScaling_scal_of_bD
import Theorems.hex_68.hex_87.Thm_Formalism_L2_SG_BlockScaling_scal_partner
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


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
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.BlockScaling
namespace Formalism.L2.SG.BlockScaling
theorem _root_.solution {r : ℕ} (γ : Formalism.MainNotions.S.Point ℂ (r + 1)) (q : Formalism.FourierDecayAlt.C2.Lstidx (Formalism.MainNotions.BigCellDensity.wPt γ)) :
    Formalism.MainNotions.BigCellDensity.dPt γ (Formalism.MainNotions.BigCellDensity.wPt γ q.1.1) = Formalism.MainNotions.BigCellDensity.dPt γ (Formalism.MainNotions.BigCellDensity.wPt γ q.1.2) := by
  have hb := (Formalism.MainNotions.BigCellDensity.root_iff γ q.1.2 q.1.1 q.2.1).2 q.2.2
  rw [Formalism.MainNotions.BigCellDensity.blockIdx_bD, Formalism.MainNotions.BigCellDensity.blockIdx_bD] at hb
  unfold Formalism.MainNotions.BigCellDensity.dPt
  rw [Formalism.MainNotions.BigCellDensity.wPt_val, Formalism.MainNotions.BigCellDensity.wPt_val, scal_partner, scal_partner]
  exact scal_of_bD _ _ _ hb.symm
end Formalism.L2.SG.BlockScaling
