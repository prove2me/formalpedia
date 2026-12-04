-- Prove2me | solution 1 for GlobalTheory.NormalFramesLevels.even_iff_odd_c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:06:56.13411+00:00
-- url     : https://prove2.me/submissions/ce0ebb5e-5d2c-40cb-965f-6cec09e9c635

import Mathlib
import Definitions.hex_1a.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalFrameClauses
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Definitions.hex_94.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompChainSpaceDefiniteAddNormalFrame
import Definitions.hex_90.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAuxiliaryHyperbolicVectors
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_f3.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulOfResSNeOne
import Definitions.hex_f3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesExistG2OfStandardLattices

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
theorem _root_.solution {j : ℕ} (hj : j < D.R.m) : Even j ↔ (D.R.m - 1 - j) % 2 = 1 := by
  obtain ⟨a, ha⟩ := D.R.m_even
  rw [Nat.even_iff]
  omega
end GlobalTheory.NormalFramesLevels
