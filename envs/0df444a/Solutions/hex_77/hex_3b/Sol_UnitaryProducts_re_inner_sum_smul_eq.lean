-- Prove2me | solution 1 for UnitaryProducts.re_inner_sum_smul_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:18:51.088676+00:00
-- url     : https://prove2.me/submissions/2fc2e1a9-2931-404b-9f68-c442c338f90e

module
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl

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
variable {ι : Type*} [Fintype ι]
namespace UnitaryProducts
theorem _root_.solution {w : ι → 𝔼} (hw : Orthonormal ℂ w) {μ : ι → ℝ} {T : 𝔼 →L[ℂ] 𝔼}
    (hT : ∀ i, T (w i) = ((μ i : ℝ) : ℂ) • w i) (c : ι → ℂ) :
    RCLike.re ⟪∑ i, c i • w i, T (∑ i, c i • w i)⟫_ℂ = ∑ i, μ i * ‖c i‖ ^ 2 := by
  have hTx : T (∑ i, c i • w i) = ∑ i, (c i * ((μ i : ℝ) : ℂ)) • w i := by
    rw [map_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hT i, smul_smul]
  rw [hTx, hw.inner_sum c (fun i ↦ c i * ((μ i : ℝ) : ℂ)) univ, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.re_to_complex, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sq_norm, Complex.normSq_apply]
  ring
end UnitaryProducts
