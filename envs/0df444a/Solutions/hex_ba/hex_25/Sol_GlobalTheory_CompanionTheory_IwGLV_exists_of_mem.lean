-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwGLV.exists_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:19:23.981773+00:00
-- url     : https://prove2.me/submissions/c5bcddbc-3c9d-4eb8-b906-ec72e4b77455

import Mathlib
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_d5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdInvOfBlockTriangular
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Theorems.hex_3b.hex_af.Thm_GlobalTheory_CompanionTheory_IwGLV_exists_lift
import Theorems.hex_29.hex_26.Thm_GlobalTheory_CompanionTheory_IwGLV_shape_of_isIw
import Theorems.hex_d5.hex_7a.Thm_GlobalTheory_CompanionTheory_IwGLV_mem_IwGL_iff
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift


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
theorem _root_.solution {g : GL (Fin n) L} (hg : g ∈ IwGL L n) :
    ∃ g' : GL (Fin n) (OL L), iO L n g' = g ∧
      Shape 1 (piO hϖ) (g' : Matrix (Fin n) (Fin n) (OL L)) := by
  obtain ⟨h1, h2, h3⟩ := (mem_IwGL_iff hϖ).1 hg
  obtain ⟨g', rfl⟩ := exists_lift h1 h2
  exact ⟨g', rfl, shape_of_isIw hϖ ⟨h1, h3⟩⟩
end GlobalTheory.CompanionTheory.IwGLV
