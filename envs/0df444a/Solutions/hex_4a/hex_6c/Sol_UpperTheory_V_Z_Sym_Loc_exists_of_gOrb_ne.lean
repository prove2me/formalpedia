-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.exists_of_gOrb_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:30:34.90613+00:00
-- url     : https://prove2.me/submissions/683c8b92-38ad-454f-b392-343d749174e6

import Definitions.hex_0f.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_FzkLaw
import Definitions.hex_17.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_ExistsOfGOrbNe
import Theorems.hex_da.hex_8b.Thm_UpperTheory_V_Z_Sym_Loc_j_trace
import Theorems.hex_5b.hex_14.Thm_UpperTheory_V_Z_Sym_Loc_j_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {τ : K}
namespace UpperTheory.V.Z.Sym.Loc
theorem _root_.solution {j : Etau K τ →ₐ[K] Matrix (Fin 2) (Fin 2) K} (hj : (j ω).trace = τ) {χ : Kˣ →* ℂˣ} {z : (Etau K τ)ˣ} (h : gOrb O j χ z ≠ 0) :
    ∃ (s : Kˣ) (u : Oˣ) (t : O), QuadraticAlgebra.norm (z : Etau K τ) = algebraMap O K u * (s : K) ^ 2 ∧
      QuadraticAlgebra.trace (z : Etau K τ) = s * algebraMap O K t := by
  have core : ∀ (g : GL (Fin 2) K) (w : Kˣ),
      (Matrix.GeneralLinearGroup.scalar (Fin 2) w)⁻¹ * (g⁻¹ * jU j z * g) ∈ KG O K →
      ∃ (s : Kˣ) (u : Oˣ) (t : O), QuadraticAlgebra.norm (z : Etau K τ) = algebraMap O K u * (s : K) ^ 2 ∧
        QuadraticAlgebra.trace (z : Etau K τ) = s * algebraMap O K t := by
    intro g w hw
    obtain ⟨k, hk⟩ := hw
    have hM : g⁻¹ * jU j z * g
        = Matrix.GeneralLinearGroup.scalar (Fin 2) w * Matrix.GeneralLinearGroup.map (algebraMap O K) k := by
      rw [hk, mul_inv_cancel_left]
    have hMat := congrArg Units.val hM
    simp only [jU, Units.val_mul, Units.coe_map, MonoidHom.coe_coe,
      AlgHom.coe_toRingHom, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, Matrix.GeneralLinearGroup.val_map_apply] at hMat
    have htr : (j z).trace = (((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * j z * (g : Matrix (Fin 2) (Fin 2) K)).trace := by
      rw [Matrix.trace_mul_comm, ← mul_assoc, Units.mul_inv, one_mul]
    have hdt : (j z).det = (((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * j z * (g : Matrix (Fin 2) (Fin 2) K)).det := by
      rw [Matrix.det_mul, Matrix.det_mul, mul_comm (Matrix.det ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)),
        mul_assoc, ← Matrix.det_mul, Units.inv_mul, Matrix.det_one, mul_one]
    refine ⟨w, Matrix.GeneralLinearGroup.det k, (k : Matrix (Fin 2) (Fin 2) O).trace, ?_, ?_⟩
    · rw [← j_det j hj, hdt, hMat]
      simp [Matrix.det_fin_two, Matrix.diagonal_mul, Matrix.GeneralLinearGroup.val_det_apply] <;> ring
    · rw [← j_trace j hj, htr, hMat]
      simp [Matrix.trace_fin_two, Matrix.diagonal_mul] <;> ring
  by_contra hcon
  apply h
  unfold gOrb orb wcount
  apply finsum_eq_zero_of_forall_eq_zero
  intro o
  apply mul_eq_zero_of_right
  unfold fZK
  dsimp only
  rw [dif_neg]
  rintro ⟨w, hw⟩
  exact hcon (core _ w hw)
end UpperTheory.V.Z.Sym.Loc
