-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LengthGL.lg_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:51:50.978214+00:00
-- url     : https://prove2.me/submissions/f5514e43-5462-41f4-9948-9dda047eabf8

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_d0.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_RightHolRightHolEq
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Theorems.hex_01.hex_c5.Thm_GlobalTheory_CompanionTheory_LengthGL_lg_eq
import Theorems.hex_50.hex_6f.Thm_GlobalTheory_CompanionTheory_LengthGL_hs_left_unitary
import Theorems.hex_d4.hex_f5.Thm_GlobalTheory_CompanionTheory_LengthGL_hs_right_unitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff ComplexConjugate Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LengthGL
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.LengthGL
theorem _root_.solution (x : Mat n) (k₁ k₂ : Matrix.unitaryGroup (Fin n) ℂ) : lg (k₁.1 * x * k₂.1) = lg x := by
  have u₁ : k₁.1 * star k₁.1 = 1 := Matrix.mem_unitaryGroup_iff.1 k₁.2
  have u₂ : k₂.1 * star k₂.1 = 1 := Matrix.mem_unitaryGroup_iff.1 k₂.2
  have v₁ : star k₁.1 * k₁.1 = 1 := Matrix.mem_unitaryGroup_iff'.1 k₁.2
  have v₂ : star k₂.1 * k₂.1 = 1 := Matrix.mem_unitaryGroup_iff'.1 k₂.2
  have i₁ : k₁.1⁻¹ = star k₁.1 := Matrix.inv_eq_right_inv u₁
  have i₂ : k₂.1⁻¹ = star k₂.1 := Matrix.inv_eq_right_inv u₂
  have s₁ : (star k₁.1)ᴴ = k₁.1 := conjTranspose_conjTranspose _
  have s₂ : (star k₂.1)ᴴ = k₂.1 := conjTranspose_conjTranspose _
  rw [lg_eq, lg_eq, Matrix.mul_inv_rev, Matrix.mul_inv_rev, i₁, i₂,
    hs_right_unitary (k := k₂.1) u₂, hs_left_unitary (k := k₁.1) v₁,
    hs_left_unitary (k := star k₂.1) (by rw [s₂]; exact u₂),
    hs_right_unitary (k := star k₁.1) (by rw [s₁]; exact v₁)]
end GlobalTheory.CompanionTheory.LengthGL
