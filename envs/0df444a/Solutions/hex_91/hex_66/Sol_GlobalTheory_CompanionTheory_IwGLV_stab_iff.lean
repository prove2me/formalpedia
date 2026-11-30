-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwGLV.stab_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:42:19.323134+00:00
-- url     : https://prove2.me/submissions/21553a01-2ad8-4c76-9c01-d67ec65dc32f

import Mathlib
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_d5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdInvOfBlockTriangular
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum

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
namespace GlobalTheory.CompanionTheory.IwGLV
theorem _root_.solution {G X : Type*} [Group G] [MulAction G X] (f : G) (S : Set X) :
    f ∈ MulAction.stabilizer G S ↔ ∀ x, f • x ∈ S ↔ x ∈ S := by
  rw [MulAction.mem_stabilizer_iff]
  constructor
  · intro h x
    conv_lhs => rw [← h]
    exact Set.smul_mem_smul_set_iff
  · intro h
    ext y
    rw [Set.mem_smul_set_iff_inv_smul_mem, ← h, smul_inv_smul]
end GlobalTheory.CompanionTheory.IwGLV
