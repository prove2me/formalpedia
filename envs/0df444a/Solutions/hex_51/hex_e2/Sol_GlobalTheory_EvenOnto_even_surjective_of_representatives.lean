-- Prove2me | solution 1 for GlobalTheory.EvenOnto.even_surjective_of_representatives
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:48:15.155046+00:00
-- url     : https://prove2.me/submissions/461ec850-3c47-4668-82fb-2e38323f42a9

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_0a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSurjectiveAllData
import Definitions.hex_c1.hex_17.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_HeckeFormOfDoubling
import Definitions.hex_3a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSurjectiveAllDataStatement
import Definitions.hex_a2.hex_f4.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_TwistEvenSurjectiveOfRepresentatives
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_41.hex_6c.Thm_GlobalTheory_T_evenRankChain_params_trivialBound_rapidDecay
import Theorems.hex_71.hex_e0.Thm_GlobalTheory_T_evenRankThetaChainLift_surjective_of_adjoint_nonzero
import Theorems.hex_1c.hex_ad.Thm_GlobalTheory_T_evenThetaChainUpwardLift_heckeParam_transferred
import Theorems.hex_c7.hex_c6.Thm_GlobalTheory_T_evenThetaChain_finiteDimensional_and_peterssonProducts
import Theorems.hex_13.hex_d7.Thm_GlobalTheory_T_evenThetaStep_realZeta_nonvanishing
import Theorems.hex_f2.hex_df.Thm_GlobalTheory_T_evenThetaStep_semilocalZeta_ne_zero_of_real
import Theorems.hex_28.hex_00.Thm_GlobalTheory_T_even_theta_chain_spanned_params_of_value_independent
import Theorems.hex_9b.hex_64.Thm_GlobalTheory_T_even_theta_step_adjoint_nonzero_transferred_params
import Theorems.hex_70.hex_75.Thm_GlobalTheory_T_thetaLiftUpward_cuspSpan_and_adjoint
import Theorems.hex_ce.hex_25.Thm_GlobalTheory_T_upwardThetaLift_ne_zero_of_lValue_ne_zero
import Theorems.hex_ce.hex_71.Thm_P2M_GlobalTheory_Core_Rk_IP_heckeForm_of_doubling__e7079b580362


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.EvenOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.EvenOnto
namespace GlobalTheory.EvenOnto
theorem _root_.solution : GlobalTheory.Published.HarishChandraFinite → GlobalTheory.Published.CuspRapidDecay → GlobalTheory.Published.DiscreteSeriesCover → GlobalTheory.Published.HarishChandraModules → GlobalTheory.Published.CasselmanWallach → GlobalTheory.Hk3.HoweUnram → GlobalTheory.Published.WeilRepresentationUnitaryPair → GlobalTheory.Published.WeilSiegelFormulaUnitary → GlobalTheory.Published.SiegelWeilUnitaryConvergent → _root_.GlobalTheory.Published.DoublingMethodLocalZetaIntegrals → GlobalTheory.Published.UnramifiedDoublingGL → ∀ D : D7, OntoAll D := by
  intro hHC hCusp hDS hHCM hCW hHowe hWeil hSW hSWc hDoub hUnr D
  have hHecke := _root_.GlobalTheory.Core.Rk.IP.heckeForm_of_doubling' hWeil hCusp hSW hSWc hDoub hUnr D
  obtain ⟨hFin, hMet⟩ := GlobalTheory.T.evenThetaChain_finiteDimensional_and_peterssonProducts hHC hCusp D
  obtain ⟨hEig, hPoV, hInd⟩ := GlobalTheory.T.even_theta_chain_spanned_params_of_value_independent hCusp D hFin hMet
  have hBd := GlobalTheory.T.evenRankChain_params_trivialBound_rapidDecay hCusp D
  obtain ⟨hSpan, hAdj⟩ := GlobalTheory.T.thetaLiftUpward_cuspSpan_and_adjoint hDS hHCM hCusp hCW D
  have hPar := GlobalTheory.T.evenThetaChainUpwardLift_heckeParam_transferred hCusp hHowe D
  have hRZ := GlobalTheory.T.evenThetaStep_realZeta_nonvanishing hDS hHCM D
  have hZN := GlobalTheory.T.evenThetaStep_semilocalZeta_ne_zero_of_real D hMet hRZ
  have hNe := GlobalTheory.T.upwardThetaLift_ne_zero_of_lValue_ne_zero D hHecke hMet hZN
  have hStep := GlobalTheory.T.even_theta_step_adjoint_nonzero_transferred_params D hFin hPoV hSpan hAdj hPar hNe
  exact GlobalTheory.T.evenRankThetaChainLift_surjective_of_adjoint_nonzero D hFin hMet hEig hInd hBd hStep
end GlobalTheory.EvenOnto
