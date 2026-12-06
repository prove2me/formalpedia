-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CasFamily.conjTranspose_sgl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T20:47:31.544373+00:00
-- url     : https://prove2.me/submissions/08cb213e-9172-427f-91ad-2e52a5027e15

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_ef.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirMemCenterEnveloping
import Definitions.hex_d3.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirSignatureMemCenter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CasFamily
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CompanionTheory.CasFamily
theorem _root_.solution (i j : Fin a) (x : Cinf E) :
    (Matrix.of (sgl i j x))ᴴ = Matrix.of (sgl j i (star x)) :=
  Matrix.conjTranspose_single i j x
end GlobalTheory.CompanionTheory.CasFamily
