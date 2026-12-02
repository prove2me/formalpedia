-- Prove2me | solution 1 for UnitaryProducts.Paper.charpoly_evol_roots
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:40:50.693902+00:00
-- url     : https://prove2.me/submissions/5a39f3bf-a8c7-4467-b4c6-12a4a4d108b4

module
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_9b.hex_c5.Def_UnitaryProducts_Walks_TrackedBandMultiplicity

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Pointwise
open Complex Set Real Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution (Λ : 𝕄) (hΛ : Λ.IsHermitian) :
    (UnitaryProducts.evol Λ 1).charpoly.roots =
      Multiset.map (fun i ↦ Complex.exp (-I*(hΛ.eigenvalues i:ℂ))) Finset.univ.val := by
  let u : 𝕄ˣ := Unitary.toUnits hΛ.eigenvectorUnitary
  let D : 𝕄 := Matrix.diagonal (RCLike.ofReal ∘ hΛ.eigenvalues)
  have hs : Λ = (u:𝕄) * D * ((u⁻¹ : 𝕄ˣ) : 𝕄) := by
    have h := hΛ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    rw [Unitary.val_toUnits_apply, Unitary.val_inv_toUnits_apply]
    exact h
  have hD : (-I) • D = Matrix.diagonal (fun i ↦ -I*(hΛ.eigenvalues i:ℂ)) := by
    rw [← Matrix.diagonal_smul]
    rfl
  have hexp : NormedSpace.exp (Matrix.diagonal (fun i ↦ -I*(hΛ.eigenvalues i:ℂ))) =
      Matrix.diagonal (fun i ↦ Complex.exp (-I*(hΛ.eigenvalues i:ℂ))) := by
    rw [Matrix.exp_diagonal, Pi.exp_def, Complex.exp_eq_exp_ℂ]
  have hev : UnitaryProducts.evol Λ 1 =
      (u:𝕄) * Matrix.diagonal (fun i ↦ Complex.exp (-I*(hΛ.eigenvalues i:ℂ))) *
      ((u⁻¹ : 𝕄ˣ) : 𝕄) := by
    have hc : (-I) • Λ = (u:𝕄) * ((-I) • D) * ((u⁻¹ : 𝕄ˣ) : 𝕄) := by
      rw [mul_smul_comm, smul_mul_assoc, ← hs]
    rw [UnitaryProducts.evol, one_smul, hc, hD, Matrix.exp_units_conj, hexp]
  have hr := Polynomial.roots_multiset_prod_X_sub_C
    (Multiset.map (fun i ↦ Complex.exp (-I*(hΛ.eigenvalues i:ℂ))) Finset.univ.val)
  rw [Multiset.map_map] at hr
  have hchar : ((u:𝕄) * Matrix.diagonal (fun i ↦ Complex.exp (-I*(hΛ.eigenvalues i:ℂ))) *
      ((u⁻¹ : 𝕄ˣ) : 𝕄)).charpoly =
      (Matrix.diagonal (fun i ↦ Complex.exp (-I*(hΛ.eigenvalues i:ℂ)))).charpoly := by
    rw [Matrix.charpoly_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
  rw [hev, hchar, Matrix.charpoly_diagonal, Finset.prod_eq_multiset_prod]
  exact hr
end UnitaryProducts.Paper
