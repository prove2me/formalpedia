-- Prove2me | solution 1 for P2M_UnitaryProducts_eigenvalues__sub_le_4729fbe85892
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:19:47.275278+00:00
-- url     : https://prove2.me/submissions/604bdb85-b35d-489c-a330-d354902175a4

module
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Theorems.hex_f9.hex_25.Thm_UnitaryProducts_norm_sq_sum_smul_eq
public import Theorems.hex_77.hex_3b.Thm_UnitaryProducts_re_inner_sum_smul_eq
public import Theorems.hex_ee.hex_5e.Thm_UnitaryProducts_toEuclideanCLM_eigenvectorBasis
public import Theorems.hex_41.hex_c4.Thm_UnitaryProducts_eigenvalues_sortIdx

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator InnerProductSpace
open Finset Matrix Module
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
local notation "𝔼" => EuclideanSpace ℂ (Fin d)
namespace UnitaryProducts
theorem _root_.solution {A B : 𝕄} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (k : Fin (Fintype.card (Fin d))) :
    hA.eigenvalues₀ k - hB.eigenvalues₀ k ≤ ‖A - B‖ := by
  classical
  -- the span of the first `k+1` eigenvectors of `A` and of the last `d−k` eigenvectors of `B`
  let wU : Finset.Iic k → 𝔼 := fun j ↦ hA.eigenvectorBasis (sortIdx d j)
  let wW : Finset.Ici k → 𝔼 := fun j ↦ hB.eigenvectorBasis (sortIdx d j)
  have hwU : Orthonormal ℂ wU :=
    hA.eigenvectorBasis.orthonormal.comp _ ((sortIdx d).injective.comp Subtype.val_injective)
  have hwW : Orthonormal ℂ wW :=
    hB.eigenvectorBasis.orthonormal.comp _ ((sortIdx d).injective.comp Subtype.val_injective)
  let U : Submodule ℂ 𝔼 := Submodule.span ℂ (Set.range wU)
  let W : Submodule ℂ 𝔼 := Submodule.span ℂ (Set.range wW)
  have hU : finrank ℂ U = k + 1 := by
    rw [finrank_span_eq_card hwU.linearIndependent, Fintype.card_coe, Fin.card_Iic]
  have hW : finrank ℂ W = Fintype.card (Fin d) - k := by
    rw [finrank_span_eq_card hwW.linearIndependent, Fintype.card_coe, Fin.card_Ici]
  -- they meet nontrivially
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hle : finrank ℂ ↥(U ⊔ W) ≤ finrank ℂ 𝔼 := Submodule.finrank_le _
  rw [finrank_euclideanSpace] at hle
  have hne : U ⊓ W ≠ ⊥ := fun h0 ↦ by
    rw [h0, finrank_bot, hU, hW] at hsum; have := k.isLt; omega
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hne
  obtain ⟨cU, hcU⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (Submodule.mem_inf.mp hx).1
  obtain ⟨cW, hcW⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (Submodule.mem_inf.mp hx).2
  -- the two Rayleigh bounds
  have hTU : ∀ j : Finset.Iic k, 𝒯 A (wU j) = ((hA.eigenvalues₀ j : ℝ) : ℂ) • wU j := fun j ↦ by
    rw [← eigenvalues_sortIdx hA]; exact toEuclideanCLM_eigenvectorBasis hA (sortIdx d j)
  have hTW : ∀ j : Finset.Ici k, 𝒯 B (wW j) = ((hB.eigenvalues₀ j : ℝ) : ℂ) • wW j := fun j ↦ by
    rw [← eigenvalues_sortIdx hB]
    exact toEuclideanCLM_eigenvectorBasis hB (sortIdx d j)
  have h1 : hA.eigenvalues₀ k * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, 𝒯 A x⟫_ℂ := by
    rw [← hcU, re_inner_sum_smul_eq hwU hTU, norm_sq_sum_smul_eq hwU, mul_sum]
    exact sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone (Finset.mem_Iic.mp j.2)) (sq_nonneg _)
  have h2 : RCLike.re ⟪x, 𝒯 B x⟫_ℂ ≤ hB.eigenvalues₀ k * ‖x‖ ^ 2 := by
    rw [← hcW, re_inner_sum_smul_eq hwW hTW, norm_sq_sum_smul_eq hwW, mul_sum]
    exact sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (hB.eigenvalues₀_antitone (Finset.mem_Ici.mp j.2)) (sq_nonneg _)
  -- the difference is controlled by the operator norm
  have h3 : RCLike.re ⟪x, 𝒯 A x⟫_ℂ - RCLike.re ⟪x, 𝒯 B x⟫_ℂ ≤ ‖A - B‖ * ‖x‖ ^ 2 := by
    rw [← map_sub, ← inner_sub_right, show 𝒯 A x - 𝒯 B x = 𝒯 (A - B) x by
      rw [map_sub, ContinuousLinearMap.sub_apply]]
    calc RCLike.re ⟪x, 𝒯 (A - B) x⟫_ℂ ≤ ‖⟪x, 𝒯 (A - B) x⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖x‖ * ‖𝒯 (A - B) x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖𝒯 (A - B)‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left ((𝒯 (A - B)).le_opNorm x) (norm_nonneg x)
      _ = ‖A - B‖ * ‖x‖ ^ 2 := by rw [Matrix.l2_opNorm_toEuclideanCLM]; ring
  exact le_of_mul_le_mul_right (by rw [sub_mul]; linarith) (pow_pos (norm_pos_iff.mpr hx0) 2)
end UnitaryProducts
