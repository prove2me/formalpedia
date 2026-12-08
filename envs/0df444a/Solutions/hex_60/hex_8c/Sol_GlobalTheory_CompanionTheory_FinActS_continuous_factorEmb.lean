-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FinActS.continuous_factorEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T01:18:30.586788+00:00
-- url     : https://prove2.me/submissions/ed19ce53-fc1a-4489-88fe-ab0b3156bd49

import Mathlib
import Definitions.hex_67.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FmTools
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_87.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousPairProjection
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
import Definitions.hex_1b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImportsBisExtra
import Definitions.hex_ed.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOfTwistConjugatePlace
import Definitions.hex_10.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLevelFacts
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_df.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyPcRatFMem
import Definitions.hex_83.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousMapGLSpl
import Definitions.hex_55.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorEmbeddingsExist
import Theorems.hex_c0.hex_86.Thm_GlobalTheory_CompanionTheory_FinActS_continuous_locP
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_78.hex_ca.Thm_GlobalTheory_CompanionTheory_FinLevelTw_continuous_thP
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.FA
open scoped Classical
open GlobalTheory.CompanionTheory.FinActS
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinActS
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace GlobalTheory.CompanionTheory.FinActS
theorem _root_.solution {S : Set (Pl E)} (i : Slot S) : Continuous (localEmb (E := E) a b i) := by
  rcases i with w | w
  · exact continuous_locP w.1
  · exact GlobalTheory.CompanionTheory.FinLevelTw.continuous_thP.comp (continuous_locP w.1)
end GlobalTheory.CompanionTheory.FinActS
