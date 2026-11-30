-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwGLV.mem_IwGL_iff_isIw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:37:35.17991+00:00
-- url     : https://prove2.me/submissions/3a8cfda2-f25c-41e4-811a-fa9c132815e3

import Mathlib
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_d5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdInvOfBlockTriangular
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Theorems.hex_3d.hex_ce.Thm_GlobalTheory_CompanionTheory_IwGLV_isIw_mulVec
import Theorems.hex_90.hex_a3.Thm_GlobalTheory_CompanionTheory_IwGLV_isIw_of_pres
import Theorems.hex_db.hex_f9.Thm_GlobalTheory_CompanionTheory_IwGLV_mem_IwGL_iff_pres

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
theorem _root_.solution {g : GL (Fin n) L} : g ∈ IwGL L n ↔
    IsIw (g : Matrix (Fin n) (Fin n) L) ∧ IsIw ((g⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) := by
  constructor
  · intro h
    have h' := (IwGL L n).inv_mem h
    rw [mem_IwGL_iff_pres] at h h'
    exact ⟨isIw_of_pres fun k x hx => (h k x).2 hx, isIw_of_pres fun k x hx => (h' k x).2 hx⟩
  · rintro ⟨h1, h2⟩
    rw [mem_IwGL_iff_pres]
    intro k x
    refine ⟨fun hx => ?_, isIw_mulVec h1⟩
    have := isIw_mulVec h2 hx
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec] at this
end GlobalTheory.CompanionTheory.IwGLV
