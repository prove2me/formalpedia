-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwGLV.iO_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:51:12.155763+00:00
-- url     : https://prove2.me/submissions/a7856b8f-9443-4b89-a74c-52dfaf481e23

import Mathlib
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_d5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdInvOfBlockTriangular
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Theorems.hex_a9.hex_26.Thm_GlobalTheory_CompanionTheory_IwGLV_mem_IwGL_iff_isIw
import Theorems.hex_30.hex_ae.Thm_GlobalTheory_CompanionTheory_IwGLV_isIw_of_shape
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct GlobalTheory.IwahoriFactor
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwGLV
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
variable {ϖ : L}
  (hϖ : Valued.v ϖ = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)))
include hϖ
namespace GlobalTheory.CompanionTheory.IwGLV
theorem _root_.solution {g : GL (Fin n) (OL L)}
    (hs : Shape 1 (piO hϖ) (g : Matrix (Fin n) (Fin n) (OL L))) : iO L n g ∈ IwGL L n :=
  mem_IwGL_iff_isIw.2 ⟨isIw_of_shape hϖ hs, by
    rw [← map_inv]
    exact isIw_of_shape hϖ (Shape.inv hs)⟩
end GlobalTheory.CompanionTheory.IwGLV
