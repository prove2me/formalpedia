-- Prove2me | solution 1 for SVD.OrthonormalOrZero.smul_inner_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T04:13:07.641358+00:00
-- url     : https://prove2.me/submissions/aa3af3d0-1376-485a-806e-047465d24b17

module
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Definitions.hex_73.hex_48.Def_SNumbers_Approximation
public import Definitions.hex_ab.hex_cb.Def_SNumbers_Bernstein
public import Definitions.hex_b7.hex_ce.Def_BasicResults_Spectral_Representation
public import Definitions.hex_87.hex_55.Def_BasicResults_SVD
public import Theorems.hex_4a.hex_6f.Thm_ContinuousLinearMap_rank_zero
public import Theorems.hex_cb.hex_a9.Thm_SNumbers_Complexification_adjoint_complexify
public import Theorems.hex_20.hex_bb.Thm_SNumbers_Complexification_complexify_conj
public import Theorems.hex_a7.hex_c1.Thm_SNumbers_Complexification_complexify_fst
public import Theorems.hex_34.hex_14.Thm_SNumbers_Complexification_complexify_ofReal
public import Theorems.hex_55.hex_f1.Thm_SNumbers_Complexification_complexify_snd
public import Theorems.hex_e4.hex_9e.Thm_SNumbers_Complexification_norm_complexify
public import Theorems.hex_d1.hex_fc.Thm_SNumbers_approximationNumber_zero_eq_norm
public import Theorems.hex_ea.hex_47.Thm_SNumbers_bernsteinNumber_zero_eq_norm
public import Theorems.hex_0d.hex_3b.Thm_Submodule_liftQL_mkQL
attribute [local simp] ContinuousLinearMap.rank_zero
attribute [local simp] SNumbers.Complexification.adjoint_complexify
attribute [local simp] SNumbers.Complexification.complexify_conj
attribute [local simp] SNumbers.Complexification.complexify_fst
attribute [local simp] SNumbers.Complexification.complexify_ofReal
attribute [local simp] SNumbers.Complexification.complexify_snd
attribute [local simp] SNumbers.Complexification.norm_complexify
attribute [local simp] SNumbers.approximationNumber_zero_eq_norm
attribute [local simp] SNumbers.bernsteinNumber_zero_eq_norm
attribute [local simp] Submodule.liftQL_mkQL



set_option autoImplicit true
@[expose] public section
public section
universe u
open Filter Topology
open scoped Cardinal
open SVD
variable {𝕜 : Type u} [RCLike 𝕜]
variable {H₁ H₂ : Type u}
variable [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
namespace SVD
namespace OrthonormalOrZero
theorem _root_.solution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {u : ℕ → H} (h : OrthonormalOrZero 𝕜 u) {σ : ℕ → ℝ}
    (htie : ∀ k, σ k ≠ 0 → u k ≠ 0) (j k : ℕ) :
    (σ j : 𝕜) * inner 𝕜 (u j) (u k) = if j = k then (σ k : 𝕜) else 0 := by
  rw [h.inner_eq j k]
  split_ifs with hjk
  · subst hjk
    rcases h.1 j with h1 | h0
    · rw [h1]; push_cast; ring
    · have hσj : σ j = 0 := by by_contra hσ; exact htie j hσ h0
      rw [hσj]; simp
  · ring
end OrthonormalOrZero
end SVD
