-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.FA.MatrixConvolutionPowers.thL_cont_invol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:10:37.140619+00:00
-- url     : https://prove2.me/submissions/52c80ffd-61e0-4980-8fb8-a830d2eb7527

import Definitions.hex_67.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FmTools
import Definitions.hex_51.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCj
import Definitions.hex_98.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousInvolutiveLocalTransposeInverse
import Definitions.hex_d6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBallSubset
import Definitions.hex_53.hex_8b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LocalActionPowers_PfmpowLev
import Theorems.hex_20.hex_6c.Thm_Formalism_MainNotions_StandardLattice_cj_cj
import Theorems.hex_48.hex_0d.Thm_GlobalTheory_BCT_ClsFin_cj_cj
import Theorems.hex_d9.hex_cf.Thm_GlobalTheory_BCT_TwistInvol_cj_cj
import Theorems.hex_1d.hex_33.Thm_GlobalTheory_CompanionTheory_IwUFacts_continuous_cj
import Theorems.hex_45.hex_80.Thm_GlobalTheory_KapLat_ExModel_cj_cj
import Theorems.hex_3e.hex_f6.Thm_GlobalTheory_KapOrb_CptInt_continuous_cj
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_KapOrb_SDual_cj_cj
import Theorems.hex_03.hex_f4.Thm_GlobalTheory_LocTwist_continuous_thetaGL
import Theorems.hex_c6.hex_49.Thm_GlobalTheory_LocTwist_thetaGL_thetaGL
import Theorems.hex_87.hex_84.Thm_GlobalTheory_PrincCong_cj_cj
import Theorems.hex_f5.hex_ba.Thm_GlobalTheory_SumWCompare_cj_cj
import Theorems.hex_7a.hex_14.Thm_GlobalTheory_TwLatInj_cj_cj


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
open PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.Tail
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FA PositivityTheory.Rg.BcB.F.FA.MatrixConvolutionPowers
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace PositivityTheory.Rg.BcB.F.FA.MatrixConvolutionPowers
theorem _root_.solution (n : ℕ) (w : Pl E) : Continuous (thL n w) ∧ ∀ g : GLw n w, thL n w (thL n w g) = g := by
  unfold thL
  split_ifs
  · exact ⟨continuous_id, fun g => rfl⟩
  · exact ⟨GlobalTheory.LocTwist.continuous_thetaGL n (cj w) (GlobalTheory.CompanionTheory.IwUFacts.continuous_cj w),
      GlobalTheory.LocTwist.thetaGL_thetaGL n (cj w) (GlobalTheory.PrincCong.cj_cj w)⟩
end PositivityTheory.Rg.BcB.F.FA.MatrixConvolutionPowers
