-- Prove2me | solution 1 for GlobalTheory.Bergman.sum_norm_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:09:22.941566+00:00
-- url     : https://prove2.me/submissions/57313901-936b-48f5-a6c0-6a6cd7f19934

import Mathlib
import Definitions.hex_10.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FiniteAndFinrankLeOfPointwise
import Theorems.hex_03.hex_6d.Thm_GlobalTheory_Bergman_sum_norm_sq_eq_adjoint
import Theorems.hex_fe.hex_c8.Thm_GlobalTheory_Bergman_adjoint_sq_sq_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Module
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.Bergman
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
namespace GlobalTheory.Bergman
theorem _root_.solution [FiniteDimensional ℂ E] (b : OrthonormalBasis ι ℂ V) (l : V →ₗ[ℂ] E)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ f, ‖l f‖ ^ 2 ≤ C * ‖f‖ ^ 2) :
    ∑ i, ‖l (b i)‖ ^ 2 ≤ finrank ℂ E * C := by
  haveI : FiniteDimensional ℂ V := Module.Finite.of_basis b.toBasis
  rw [sum_norm_sq_eq_adjoint b (stdOrthonormalBasis ℂ E) l]
  have : ∀ k, ‖LinearMap.adjoint l (stdOrthonormalBasis ℂ E k)‖ ^ 2 ≤ C := by
    intro k
    have h1 := adjoint_sq_sq_le l ((stdOrthonormalBasis ℂ E).orthonormal.1 k)
    set u := LinearMap.adjoint l (stdOrthonormalBasis ℂ E k)
    have h2 := h u
    by_contra hlt
    push_neg at hlt
    have hpos : 0 < ‖u‖ ^ 2 := lt_of_le_of_lt hC hlt
    have h3 : (‖u‖ ^ 2) ^ 2 ≤ ‖l u‖ ^ 2 := by gcongr
    nlinarith
  calc _ ≤ ∑ _k : Fin (finrank ℂ E), C := Finset.sum_le_sum fun k _ => this k
    _ = _ := by simp
end GlobalTheory.Bergman
