-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnfoldCut.unfold_of_absUnfold_mahler_kerFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:58:21.745218+00:00
-- url     : https://prove2.me/submissions/70d96233-7579-4078-8bb0-bd605e1c557f

import Mathlib
import Definitions.hex_6f.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_OnlyIsotropic
import Definitions.hex_0f.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotVanish
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_35.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAdelicFourierSeparatingCharsVanish
import Definitions.hex_39.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTwConjOfIsTest
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
import Definitions.hex_2a.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OnlyStableSubspaces
import Definitions.hex_fa.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_T2SpaceAdelicGLCmField
import Theorems.hex_e8.hex_eb.Thm_GlobalTheory_CompanionTheory_UnfoldCut_unfold_of_mahler

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB
open scoped Pointwise ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldCut
namespace GlobalTheory.CompanionTheory.UnfoldCut
theorem _root_.solution : PositivityTheory.Rg.BcB.D4.AbsUnfold → Mahler → PositivityTheory.Rg.BcB.D4.KerFin → Unfold :=
  fun _ hM _ => unfold_of_mahler hM
end GlobalTheory.CompanionTheory.UnfoldCut
