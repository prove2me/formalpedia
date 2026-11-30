-- Prove2me | solution 1 for GlobalTheory.DetInv.ScalarEx.exists_iotaScalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:51:50.379869+00:00
-- url     : https://prove2.me/submissions/8f2ed3d7-6dbd-4505-b111-5f590a569759

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_6d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIotaScalarExactPair
import Theorems.hex_d1.hex_32.Thm_GlobalTheory_DetInv_ScalarEx_det_add_rows
import Theorems.hex_86.hex_82.Thm_GlobalTheory_DetInv_ScalarEx_exists_ginv
import Theorems.hex_4b.hex_02.Thm_GlobalTheory_DetInv_ScalarEx_card_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv GlobalTheory.DetInv.ScalarEx
namespace GlobalTheory.DetInv.ScalarEx
theorem _root_.solution (C : Type) [Field C] (N : ℕ) (α β : Matrix (Fin N) (Fin N) C)
    (hab : α * β = 0) (hba : β * α = 0) (hex : ∀ x, α *ᵥ x = 0 → ∃ y, x = β *ᵥ y) :
    ∃ lam : C, lam ≠ 0 ∧ IotaScalar α β β.rank lam := by
  classical
  set U : Submodule C (Fin N → C) := LinearMap.range β.mulVecLin with hUdef
  have hU : Module.finrank C U = β.rank := rfl
  have haN : β.rank ≤ N := by simpa using Matrix.rank_le_width β
  have hUker : ∀ z, z ∈ U ↔ α *ᵥ z = 0 := by
    intro z
    constructor
    · rintro ⟨y, rfl⟩
      simp [Matrix.mulVec_mulVec, hab]
    · intro h
      obtain ⟨y, rfl⟩ := hex z h
      exact ⟨y, rfl⟩
  have hker : LinearMap.ker α.mulVecLin = U := by
    ext z
    rw [hUker]; simp
  have hkerβ : LinearMap.range α.mulVecLin = LinearMap.ker β.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨y, rfl⟩
      simp [Matrix.mulVec_mulVec, hba]
    · have h1 := LinearMap.finrank_range_add_finrank_ker α.mulVecLin
      have h2 := LinearMap.finrank_range_add_finrank_ker β.mulVecLin
      rw [hker] at h1
      rw [← hUdef] at h2
      omega
  obtain ⟨F, hF⟩ := Submodule.exists_isCompl U
  have hFr : Module.finrank C F = Fintype.card {i : Fin N // ¬ (i : ℕ) < β.rank} := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hF
    rw [Fintype.card_subtype_compl, card_lt haN]
    simp only [Module.finrank_fintype_fun_eq_card] at h1
    omega
  obtain ⟨q, hqF, hqU⟩ : ∃ q : (Fin N → C) →ₗ[C] (Fin N → C),
      (∀ z, q z ∈ F) ∧ ∀ z, z - q z ∈ U := by
    refine ⟨F.subtype ∘ₗ F.projectionOnto U hF.symm, fun z => Subtype.prop _, fun z => ?_⟩
    refine (Submodule.ker_projectionOnto hF.symm).le ?_
    rw [LinearMap.mem_ker, map_sub, LinearMap.comp_apply, Submodule.subtype_apply,
      Submodule.projectionOnto_apply_left, sub_self]
  obtain ⟨g, hg⟩ := exists_ginv α.mulVecLin
  simp only [Matrix.mulVecLin_apply] at hg
  let Θ : (Fin N → C) →ₗ[C] (Fin N → C) := β.mulVecLin + q ∘ₗ g
  have hΘ : ∀ z, Θ z = β *ᵥ z + q (g z) := fun z => rfl
  have hq : ∀ z, α *ᵥ q z = α *ᵥ z := by
    intro z
    have h1 := (hUker _).1 (hqU z)
    rw [Matrix.mulVec_sub, sub_eq_zero] at h1
    exact h1.symm
  have hΘα : ∀ z, Θ (α *ᵥ z) = q (g (α *ᵥ z)) := by
    intro z
    rw [hΘ, Matrix.mulVec_mulVec, hba, Matrix.zero_mulVec, zero_add]
  let M := LinearMap.toMatrix' Θ
  have hM : ∀ z, M *ᵥ z = Θ z := fun z => LinearMap.toMatrix'_mulVec Θ z
  have hdet : M.det ≠ 0 := by
    intro h
    obtain ⟨z, hz, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    apply hz
    rw [hM] at h0
    have h1 : β *ᵥ z ∈ F := by
      have h2 : β *ᵥ z = - q (g z) := eq_neg_of_add_eq_zero_left (by rw [← hΘ, h0])
      rw [h2]; exact F.neg_mem (hqF _)
    have h2 : β *ᵥ z = 0 := (Submodule.disjoint_def.1 hF.disjoint) _ ⟨z, rfl⟩ h1
    have h3 : z ∈ LinearMap.range α.mulVecLin := by rw [hkerβ]; exact h2
    obtain ⟨w, rfl⟩ := h3
    simp only [Matrix.mulVecLin_apply] at h0 ⊢
    rw [← hg, ← hq, ← hΘα, h0, Matrix.mulVec_zero]
  refine ⟨M.det⁻¹, inv_ne_zero hdet, fun x y hx hy => ?_⟩
  let m : Fin N → Fin N → C := fun i => if (i : ℕ) < β.rank then x i else Θ (y i)
  have h1 : (Matrix.of x).det = (Matrix.of m).det := by
    refine det_add_rows (fun i => (i : ℕ) < β.rank) U (by rw [card_lt haN, hU]) m x ?_ ?_ ?_
    · intro i hi
      simp only [m, if_pos hi]
      exact ⟨y i, (hx i hi).symm⟩
    · intro i hi
      simp only [m, if_pos hi]
    · intro i hi
      simp only [m, if_neg hi]
      rw [hUker, hy i (not_lt.1 hi), hΘα, Matrix.mulVec_sub, hq, hg, sub_self]
  have h2 : (Matrix.of fun i => Θ (y i)).det = (Matrix.of m).det := by
    refine det_add_rows (fun i => ¬ (i : ℕ) < β.rank) F hFr m _ ?_ ?_ ?_
    · intro i hi
      simp only [m, if_neg hi]
      rw [hy i (not_lt.1 hi), hΘα]
      exact hqF _
    · intro i hi
      simp only [m, if_neg hi]
    · intro i hi
      have hi' := not_not.1 hi
      simp only [m, if_pos hi']
      rw [hΘ, hx i hi', add_sub_cancel_left]
      exact hqF _
  have h3 : (Matrix.of fun i => Θ (y i)) = Matrix.of y * Mᵀ := by
    ext i k
    rw [Matrix.of_apply, ← hM]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [h3, Matrix.det_mul, Matrix.det_transpose, ← h1] at h2
  rw [← h2]
  field_simp
end GlobalTheory.DetInv.ScalarEx
