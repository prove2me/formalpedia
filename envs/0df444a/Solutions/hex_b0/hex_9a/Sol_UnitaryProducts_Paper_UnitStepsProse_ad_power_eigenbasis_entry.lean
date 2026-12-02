-- Prove2me | solution 1 for UnitaryProducts.Paper.UnitStepsProse.ad_power_eigenbasis_entry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:09:14.187149+00:00
-- url     : https://prove2.me/submissions/e97289b9-e52a-43aa-870a-19eadb429503

module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Theorems.hex_2b.hex_c4.Thm_UnitaryProducts_adL_apply


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real
noncomputable section
open UnitaryProducts
open UnitaryProducts.Corrector Complex Matrix Set
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
namespace UnitaryProducts.Paper.UnitStepsProse
theorem _root_.solution (Ω : 𝕄) (hΩ : Ω.IsHermitian) (D : 𝕄)
    (n : ℕ) (p q : Fin d) :
    let U : 𝕄 := hΩ.eigenvectorUnitary
    (star U * ((adL Ω) ^ n) D * U) p q =
      ((hΩ.eigenvalues p - hΩ.eigenvalues q : ℝ) : ℂ) ^ n * (star U * D * U) p q := by
  intro U
  let e := Unitary.conjStarAlgAut ℂ 𝕄 (star hΩ.eigenvectorUnitary)
  have he (X : 𝕄) : e X = star U * X * U := by
    simp only [e, U, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star]
  have hΩe := hΩ.conjStarAlgAut_star_eigenvectorUnitary
  change e Ω = Matrix.diagonal (fun p ↦ (hΩ.eigenvalues p : ℂ)) at hΩe
  simp only [← he]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, adL_apply, map_sub, map_mul, map_mul,
      hΩe]
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [ih, pow_succ]
    push_cast
    ring
end UnitaryProducts.Paper.UnitStepsProse
