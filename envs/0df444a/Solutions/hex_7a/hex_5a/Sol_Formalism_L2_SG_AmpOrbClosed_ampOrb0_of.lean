-- Prove2me | solution 1 for Formalism.L2.SG.AmpOrbClosed.ampOrb0_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:15:28.920642+00:00
-- url     : https://prove2.me/submissions/9b4b3233-be4c-48a7-91eb-46911059c078

import Definitions.hex_48.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpOrbPf
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DoubleCosetBesselBoundOfBesselUniq
import Definitions.hex_6f.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_DecInfPf
import Definitions.hex_3b.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HzOfInWb
import Definitions.hex_93.hex_a3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_GapOfHypotheses
import Definitions.hex_35.hex_e8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_NonzeroKFinite
import Definitions.hex_48.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCellConvergence_CellConvergence
import Definitions.hex_3f.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselFunctionalOfSigmaContinuity
import Definitions.hex_c7.hex_48.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_FlipOneThree
import Definitions.hex_de.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_TableLineDegreeFive
import Definitions.hex_b5.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_RStabInv
import Definitions.hex_a1.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpOrbClosed
import Theorems.hex_3c.hex_2e.Thm_Formalism_FourierDecayAlt_P_admissible_atomic_form_one
import Theorems.hex_c3.hex_5b.Thm_Formalism_FourierDecayAlt_P_discrete_series_form_one
import Theorems.hex_92.hex_5c.Thm_Formalism_L2_SG_AmpOrbPf_amplitudeOrbit_of_local
import Theorems.hex_ae.hex_54.Thm_Formalism_L2_SG_BesselDiscreteSeries_decInf
import Theorems.hex_fd.hex_1e.Thm_Formalism_L2_S_Pv_NonVacuity_nvHyp0
import Theorems.hex_1e.hex_9f.Thm_Formalism_MainNotions_BridgeCS3dClosed_inputs_of
import Theorems.hex_2a.hex_7c.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_CC_cell_convergence
import Theorems.hex_46.hex_bb.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_cell_convergence
import Theorems.hex_67.hex_23.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_gap_of_hypotheses
import Theorems.hex_1d.hex_6f.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_nonzero_K_finite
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.AmpOrbClosed
open Formalism.BasicNotions Formalism.MainNotions.S
variable [Fact Formalism.FourierDecayAlt.ThreeDimData.DecLow] [Fact Formalism.L2.SG.LitS.PfNVG.BesselNVG]
namespace Formalism.L2.SG.AmpOrbClosed
theorem _root_.solution (hJ : PI.BesselMapUniq.BesselMapUniq) (hKD : Formalism.MainNotions.S.Pv.AmpDD.KDense)
    (hKF : Formalism.MainNotions.S.Pv.AmpDD.AmpKF) (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 : ℝ) (hCl : 1000 ≤ Cl) :
    Formalism.MainNotions.S.Pv.LemmaJ.AmpOrb D large₂ C' Cl Cg cb Cu cT CT C0 0 :=
  Formalism.L2.SG.AmpOrbPf.amplitudeOrbit_of_local D large₂ C' Cl Cg cb Cu cT CT C0 0
    (Formalism.MainNotions.BridgeCS3dClosed.inputs_of Formalism.L2.SG.BesselDiscreteSeries.decInf hJ) Formalism.FourierDecayAlt.P.discrete_series_form_one
    Formalism.FourierDecayAlt.P.admissible_atomic_form_one hKD Formalism.MainNotions.S.Pv.AmpDDPf.nonzero_K_finite hKF Formalism.MainNotions.S.Pv.AmpDDPf.cell_convergence
    (fun h1 h2 => Formalism.MainNotions.S.Pv.AmpDDPf.gap_of_hypotheses D large₂ C' Cl Cg cb Cu cT CT C0 0 h1 h2)
    (Formalism.L2.S.Pv.NonVacuity.nvHyp0 D large₂ C' Cl Cg cb Cu cT CT C0 (by linarith))
end Formalism.L2.SG.AmpOrbClosed
