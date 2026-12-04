-- Prove2me | solution 1 for GlobalTheory.NormalFramesLevels.agree_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:07:06.662859+00:00
-- url     : https://prove2.me/submissions/3f0d5285-1571-4e7d-82ee-944f60d02ac3

import Mathlib
import Definitions.hex_1a.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalFrameClauses
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Definitions.hex_94.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompChainSpaceDefiniteAddNormalFrame
import Definitions.hex_90.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAuxiliaryHyperbolicVectors
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_f3.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulOfResSNeOne
import Definitions.hex_f3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesExistG2OfStandardLattices
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_66.hex_71.Thm_GlobalTheory_StdFrames_cpt_ext
import Theorems.hex_e0.hex_86.Thm_GlobalTheory_StdFrames_cpt_of_isIdemAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.NormalFramesLevels
open GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices GlobalTheory.StdFrames Formalism.IndefR.Mi
variable {D : D7}
namespace GlobalTheory.NormalFramesLevels
theorem _root_.solution {PP : Pl D.host.E} {a b : ℕ} {M M' : Matrix (Fin a) (Fin b) (Ef D)} (h : AgreeAt PP M M')
    {ei : AE D} (hei : Formalism.L2.NTheta.IsIdemAt ei PP) (i : Fin a) (j : Fin b) :
    toEAf D ei * M i j = toEAf D ei * M' i j := by
  obtain ⟨e, he, hM⟩ := h
  have h1 := congrArg (cpt PP) (hM i j)
  rw [map_mul, map_mul, (cpt_of_isIdemAt he).1, one_mul, one_mul] at h1
  refine cpt_ext fun Q => ?_
  rw [map_mul, map_mul]
  by_cases hQ : Q = PP
  · subst hQ
    rw [h1]
  · rw [(cpt_of_isIdemAt hei).2 Q hQ, zero_mul, zero_mul]
end GlobalTheory.NormalFramesLevels
