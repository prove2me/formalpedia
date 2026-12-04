-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.LemmaJ.amplitude_uniform_of_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:31:32.200509+00:00
-- url     : https://prove2.me/submissions/723db29d-af53-4443-83f4-fb4ce0d52ffa

import Definitions.hex_57.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_AmpNZTie
import Definitions.hex_6a.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_AmpFinal
import Definitions.hex_b0.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomTie
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_76.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CoefDecay
import Definitions.hex_0a.hex_fd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_AmpNZFinal
import Theorems.hex_ef.hex_be.Thm_Formalism_MainNotions_S_Pv_LemmaJ_ampNZ_of_parts
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_dc.hex_eb.Thm_Formalism_L2_S_Pv_AmpFinal_amplitude_uniform_of_orbit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.LemmaJ
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.Bridge Formalism.MainNotions.S.ThB
variable [Fact Formalism.FourierDecayAlt.ThreeDimData.DecLow] [Fact Formalism.L2.SG.LitS.PfNVG.BesselNVG]
namespace Formalism.MainNotions.S.Pv.LemmaJ
theorem _root_.solution (hJ : PI.BesselMapUniq.BesselMapUniq) (hKD : Formalism.MainNotions.S.Pv.AmpDD.KDense)
    (hRJ : RootJac) (hRH : RootHaar) (hOQ : OrbQuotEx) (hRA : RelAtPt) (hE : AmpOrbCoefDD)
    (hBI : Formalism.MainNotions.S.Pv.BetaCut.BetaInfCoefNZ) : AmpUnif :=
  Formalism.L2.S.Pv.AmpFinal.amplitude_uniform_of_orbit hJ hKD hRJ hRH hOQ hRA (ampNZ_of_parts hE hBI)
end Formalism.MainNotions.S.Pv.LemmaJ
