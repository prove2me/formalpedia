-- Prove2me | solution 1 for Golovanov2026ParallelSum.zmod_two_rank_one_not_realizable
-- status  : ACCEPTED   (prove)
-- author  : @intro_user0204
-- created : 2026-12-11T13:35:44.694692+00:00
-- url     : https://prove2.me/submissions/34bd3f5c-ceca-419c-ab4b-d6cad92703e1

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib

open Matrix Golovanov2026ParallelSum

namespace Golovanov2026ParallelSum.RKI

variable {F : Type*} [Field F] {m : ℕ}

/-- The parallel sum is symmetric: `N S⁻¹ C = C S⁻¹ N` for `S = N + C`. -/
theorem par_comm (N C S Si : Matrix (Fin m) (Fin m) F) (hS : S = N + C) (h1 : S * Si = 1)
    (h2 : Si * S = 1) : N * Si * C = C * Si * N := by
  have hC : C = S - N := by rw [hS]; abel
  calc N * Si * C = N * Si * (S - N) := by rw [← hC]
    _ = N * (Si * S) - N * Si * N := by noncomm_ring
    _ = N - N * Si * N := by rw [h2, mul_one]
    _ = (S * Si) * N - N * Si * N := by rw [h1, one_mul]
    _ = (S - N) * Si * N := by noncomm_ring
    _ = C * Si * N := by rw [← hC]

/-- Kernel, image and rank of `N Si C`, where `Si` is a two-sided inverse of `N + C`. -/
theorem main_aux (N C Si : Matrix (Fin m) (Fin m) F) (h1 : (N + C) * Si = 1)
    (h2 : Si * (N + C) = 1) :
    LinearMap.ker (N * Si * C).mulVecLin = LinearMap.ker N.mulVecLin ⊔ LinearMap.ker C.mulVecLin ∧
      Disjoint (LinearMap.ker N.mulVecLin) (LinearMap.ker C.mulVecLin) ∧
      LinearMap.range (N * Si * C).mulVecLin =
        LinearMap.range N.mulVecLin ⊓ LinearMap.range C.mulVecLin ∧
      (N * Si * C).rank + m = N.rank + C.rank := by
  have hcomm : N * Si * C = C * Si * N := par_comm N C (N + C) Si rfl h1 h2
  have hker : LinearMap.ker (N * Si * C).mulVecLin
      = LinearMap.ker N.mulVecLin ⊔ LinearMap.ker C.mulVecLin := by
    apply le_antisymm
    · intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      rw [Submodule.mem_sup]
      refine ⟨(Si * C) *ᵥ v, ?_, (Si * N) *ᵥ v, ?_, ?_⟩
      · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← mul_assoc]
        exact hv
      · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← mul_assoc,
          ← hcomm]
        exact hv
      · rw [← Matrix.add_mulVec, ← mul_add, add_comm C N, h2, Matrix.one_mulVec]
    · rw [sup_le_iff]
      constructor
      · intro v hv
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
        rw [hcomm, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
      · intro v hv
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
        rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hdisj : Disjoint (LinearMap.ker N.mulVecLin) (LinearMap.ker C.mulVecLin) := by
    rw [Submodule.disjoint_def]
    intro v hN hC
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hN hC
    have h0 : (N + C) *ᵥ v = 0 := by rw [Matrix.add_mulVec, hN, hC, add_zero]
    calc v = (Si * (N + C)) *ᵥ v := by rw [h2, Matrix.one_mulVec]
      _ = Si *ᵥ ((N + C) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  refine ⟨hker, hdisj, ?_, ?_⟩
  · apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      refine ⟨⟨(Si * C) *ᵥ v, ?_⟩, ⟨(Si * N) *ᵥ v, ?_⟩⟩
      · simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, mul_assoc]
      · simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
        rw [hcomm, mul_assoc]
    · rintro y ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      refine ⟨a + b, ?_⟩
      simp only [Matrix.mulVecLin_apply] at ha hb ⊢
      have e1 : (N * Si * C) *ᵥ a = (C * Si) *ᵥ y := by
        rw [hcomm, ← ha, Matrix.mulVec_mulVec]
      have e2 : (N * Si * C) *ᵥ b = (N * Si) *ᵥ y := by
        rw [← hb, Matrix.mulVec_mulVec]
      rw [Matrix.mulVec_add, e1, e2, ← Matrix.add_mulVec, ← add_mul, add_comm C N, h1,
        Matrix.one_mulVec]
  · have r1 := LinearMap.finrank_range_add_finrank_ker (N * Si * C).mulVecLin
    have r2 := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
    have r3 := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
    have r4 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker N.mulVecLin)
      (LinearMap.ker C.mulVecLin)
    rw [disjoint_iff.1 hdisj, finrank_bot, ← hker] at r4
    rw [Module.finrank_fin_fun] at r1 r2 r3
    have d1 : (N * Si * C).rank = Module.finrank F (LinearMap.range (N * Si * C).mulVecLin) := rfl
    have d2 : N.rank = Module.finrank F (LinearMap.range N.mulVecLin) := rfl
    have d3 : C.rank = Module.finrank F (LinearMap.range C.mulVecLin) := rfl
    omega

/-- A nilpotent matrix of positive size has a nontrivial kernel. -/
theorem ker_pos_of_nilpotent (hm : 0 < m) (N : Matrix (Fin m) (Fin m) F) (hN : IsNilpotent N) :
    0 < Module.finrank F (LinearMap.ker N.mulVecLin) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨k, hk⟩ := hN
  have hdet : N.det = 0 := by
    have h : N.det ^ k = 0 := by rw [← Matrix.det_pow, hk, Matrix.det_zero]
    exact isNilpotent_iff_eq_zero.1 ⟨k, h⟩
  obtain ⟨v, hv, hNv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  rw [Module.finrank_pos_iff_exists_ne_zero]
  refine ⟨⟨v, ?_⟩, ?_⟩
  · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hNv
  · intro h
    exact hv (congrArg Subtype.val h)

end Golovanov2026ParallelSum.RKI

open Golovanov2026ParallelSum.RKI

theorem rank_kernel_image_aux {F : Type*} [Field F] {m : ℕ} (N C : Matrix (Fin m) (Fin m) F) (hS : IsUnit (N + C)) :
    LinearMap.ker (parallelSum N C).mulVecLin =
        LinearMap.ker N.mulVecLin ⊔ LinearMap.ker C.mulVecLin ∧
      Disjoint (LinearMap.ker N.mulVecLin) (LinearMap.ker C.mulVecLin) ∧
      LinearMap.range (parallelSum N C).mulVecLin =
        LinearMap.range N.mulVecLin ⊓ LinearMap.range C.mulVecLin ∧
      (parallelSum N C).rank + m = N.rank + C.rank ∧
      (IsNilpotent N → IsNilpotent C → (parallelSum N C).rank ≤ m - 2) := by
  have hdet : IsUnit (N + C).det := (Matrix.isUnit_iff_isUnit_det _).1 hS
  have h1 : (N + C) * (N + C)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have h2 : (N + C)⁻¹ * (N + C) = 1 := Matrix.nonsing_inv_mul _ hdet
  obtain ⟨hker, hdisj, hrange, hrank⟩ := main_aux N C (N + C)⁻¹ h1 h2
  have hpar : parallelSum N C = N * (N + C)⁻¹ * C := rfl
  rw [hpar]
  refine ⟨hker, hdisj, hrange, hrank, fun hN hC => ?_⟩
  rcases Nat.eq_zero_or_pos m with hm | hm
  · have := Matrix.rank_le_width (N * (N + C)⁻¹ * C)
    omega
  · have k1 := ker_pos_of_nilpotent hm N hN
    have k2 := ker_pos_of_nilpotent hm C hC
    have r2 := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
    have r3 := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
    rw [Module.finrank_fin_fun] at r2 r3
    have d2 : N.rank = Module.finrank F (LinearMap.range N.mulVecLin) := rfl
    have d3 : C.rank = Module.finrank F (LinearMap.range C.mulVecLin) := rfl
    omega

namespace GoloAux

lemma isNilpotent_cube_zero {F : Type*} [Field F] (M : Matrix (Fin 3) (Fin 3) F)
    (h : IsNilpotent M) : M ^ 3 = 0 := by
  have hφ : IsNilpotent (Matrix.toLin' M) := by
    obtain ⟨n, hn⟩ := h
    exact ⟨n, by rw [← Matrix.toLin'_pow, hn]; simp⟩
  have hchar : LinearMap.charpoly (Matrix.toLin' M) = Polynomial.X ^ 3 := by
    simpa using IsNilpotent.charpoly_eq_X_pow_finrank hφ
  have h3 : (Matrix.toLin' M) ^ 3 = 0 := by
    have h := LinearMap.aeval_self_charpoly (Matrix.toLin' M)
    rw [hchar] at h
    simpa using h
  apply (Matrix.toLin' (n := Fin 3) (m := Fin 3) (R := F)).injective
  rw [Matrix.toLin'_pow, h3]
  simp

lemma rank_le_two_of_nilpotent {F : Type*} [Field F] (M : Matrix (Fin 3) (Fin 3) F)
    (hM : IsNilpotent M) : M.rank ≤ 2 := by
  have hk : 0 < Module.finrank F (LinearMap.ker M.mulVecLin) :=
    Golovanov2026ParallelSum.RKI.ker_pos_of_nilpotent (by norm_num : 0 < 3) M hM
  have r := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fin_fun] at r
  have hd : M.rank = Module.finrank F (LinearMap.range M.mulVecLin) := rfl
  omega

lemma rank_le_one_of_sq_zero {F : Type*} [Field F] (M : Matrix (Fin 3) (Fin 3) F)
    (h : M ^ 2 = 0) : M.rank ≤ 1 := by
  have hh : M * M = 0 := by simpa [pow_two] using h
  have hle := Matrix.rank_add_rank_le_card_of_mul_eq_zero (A := M) (B := M) hh
  simp at hle
  omega

lemma zmod2_forall : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by
  decide

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := zmod2_forall x

lemma det_eq_one_of_isUnit (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) (h : IsUnit A) :
    A.det = 1 := by
  have hd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp h
  have hne : A.det ≠ 0 := hd.ne_zero
  rcases zmod2_eq_zero_or_one A.det with h0 | h1
  · exact absurd h0 hne
  · exact h1

lemma inv_eq_adjugate_of_det_eq_one (S : Matrix (Fin 3) (Fin 3) (ZMod 2)) (h : S.det = 1) :
    S⁻¹ = S.adjugate := by
  apply Matrix.inv_eq_right_inv
  have := S.mul_adjugate
  rwa [h, one_smul] at this

lemma par_eq_parAdj (N C : Matrix (Fin 3) (Fin 3) (ZMod 2)) (h : (N + C).det = 1) :
    Golovanov2026ParallelSum.parallelSum N C = N * (N + C).adjugate * C := by
  unfold Golovanov2026ParallelSum.parallelSum
  rw [inv_eq_adjugate_of_det_eq_one (N + C) h]

end GoloAux

namespace GoloAux

lemma conj_mul (Q Qi A B : Matrix (Fin 3) (Fin 3) (ZMod 2)) (hQi : Qi * Q = 1) :
    (Q * A * Qi) * (Q * B * Qi) = Q * (A * B) * Qi := by
  calc (Q * A * Qi) * (Q * B * Qi)
      = Q * A * (Qi * Q) * B * Qi := by noncomm_ring
    _ = Q * A * 1 * B * Qi := by rw [hQi]
    _ = Q * (A * B) * Qi := by simp [Matrix.mul_assoc]

lemma conj_pow (Q Qi A : Matrix (Fin 3) (Fin 3) (ZMod 2)) (hQ : Q * Qi = 1) (hQi : Qi * Q = 1)
    (n : ℕ) : (Q * A * Qi) ^ n = Q * A ^ n * Qi := by
  induction n with
  | zero => simp [hQ]
  | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      calc (Q * A ^ n * Qi) * (Q * A * Qi)
          = Q * A ^ n * (Qi * Q) * A * Qi := by noncomm_ring
        _ = Q * A ^ n * 1 * A * Qi := by rw [hQi]
        _ = Q * A ^ n * A * Qi := by simp
        _ = Q * (A ^ n * A) * Qi := by noncomm_ring

lemma conj_eq_zero_iff (Q Qi A : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (_hQ : Q * Qi = 1) (hQi : Qi * Q = 1) :
    Q * A * Qi = 0 ↔ A = 0 := by
  constructor
  · intro h
    calc A = Qi * (Q * A * Qi) * Q := by
            calc A = (Qi * Q) * A * (Qi * Q) := by rw [hQi]; simp
              _ = Qi * (Q * A * Qi) * Q := by noncomm_ring
      _ = 0 := by rw [h]; simp
  · intro h
    rw [h]; simp

lemma par_conj_aux (Q Qi N C S Si : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (h1 : S * Si = 1) (hQ : Q * Qi = 1) (hQi : Qi * Q = 1) :
    (Q * N * Qi) * (Q * S * Qi)⁻¹ * (Q * C * Qi) = Q * (N * Si * C) * Qi := by
  have hinv : (Q * S * Qi)⁻¹ = Q * Si * Qi := by
    apply Matrix.inv_eq_right_inv
    rw [conj_mul Q Qi S Si hQi, h1]
    simpa using hQ
  rw [hinv, conj_mul Q Qi N Si hQi, conj_mul Q Qi (N * Si) C hQi]

lemma par_conj (Q N C : Matrix (Fin 3) (Fin 3) (ZMod 2)) (hQ : Q * Q⁻¹ = 1)
    (hQi : Q⁻¹ * Q = 1) (hS : IsUnit (N + C)) :
    (Q * N * Q⁻¹) * (Q * N * Q⁻¹ + Q * C * Q⁻¹)⁻¹ * (Q * C * Q⁻¹) =
      Q * (N * (N + C)⁻¹ * C) * Q⁻¹ := by
  have hdetS : IsUnit (N + C).det := (Matrix.isUnit_iff_isUnit_det _).mp hS
  have h1 : (N + C) * (N + C)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdetS
  have hsum : Q * N * Q⁻¹ + Q * C * Q⁻¹ = Q * (N + C) * Q⁻¹ := by noncomm_ring
  rw [hsum]
  exact par_conj_aux Q Q⁻¹ N C (N + C) (N + C)⁻¹ h1 hQ hQi

end GoloAux


open Matrix Golovanov2026ParallelSum

def J3 : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0,1,0; 0,0,1; 0,0,0]

def parAdj (N C : Matrix (Fin 3) (Fin 3) (ZMod 2)) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  N * (N + C).adjugate * C

def regList : List (Matrix (Fin 3) (Fin 3) (ZMod 2)) := [
  !![0,0,0; 0,0,1; 1,0,0],
  !![0,0,0; 0,1,1; 1,1,1],
  !![0,0,0; 1,0,0; 0,1,0],
  !![0,0,0; 1,0,0; 1,1,0],
  !![0,0,0; 1,0,1; 1,0,0],
  !![0,0,0; 1,1,1; 0,1,1],
  !![0,0,1; 0,0,0; 0,1,0],
  !![0,0,1; 0,0,1; 1,1,0],
  !![0,0,1; 0,1,1; 0,1,1],
  !![0,0,1; 1,0,0; 0,0,0],
  !![0,0,1; 1,0,1; 0,0,0],
  !![0,0,1; 1,1,0; 1,1,1],
  !![0,1,0; 0,0,0; 1,0,0],
  !![0,1,0; 0,0,0; 1,1,0],
  !![0,1,0; 0,0,1; 0,0,0],
  !![0,1,0; 0,1,1; 0,1,1],
  !![0,1,0; 1,0,1; 0,1,0],
  !![0,1,0; 1,1,1; 1,0,1],
  !![0,1,1; 0,0,0; 0,1,0],
  !![0,1,1; 0,0,1; 0,0,0],
  !![0,1,1; 0,1,1; 1,0,1],
  !![0,1,1; 1,0,0; 1,0,0],
  !![0,1,1; 1,1,0; 0,1,1],
  !![0,1,1; 1,1,1; 1,1,1],
  !![1,0,1; 0,0,0; 1,1,1],
  !![1,0,1; 0,0,1; 1,0,1],
  !![1,0,1; 1,0,0; 1,0,1],
  !![1,0,1; 1,0,1; 0,1,1],
  !![1,0,1; 1,1,0; 1,1,0],
  !![1,0,1; 1,1,1; 0,1,0],
  !![1,1,0; 0,0,1; 1,1,1],
  !![1,1,0; 0,1,1; 1,1,0],
  !![1,1,0; 1,0,1; 1,0,1],
  !![1,1,0; 1,1,0; 0,1,0],
  !![1,1,0; 1,1,0; 1,0,0],
  !![1,1,0; 1,1,1; 0,0,0],
  !![1,1,1; 0,0,0; 1,0,1],
  !![1,1,1; 0,1,1; 1,0,0],
  !![1,1,1; 1,0,0; 0,1,1],
  !![1,1,1; 1,0,1; 1,1,1],
  !![1,1,1; 1,1,0; 0,0,0],
  !![1,1,1; 1,1,1; 1,1,0],
]

def conjPairs : List (Matrix (Fin 3) (Fin 3) (ZMod 2) × Matrix (Fin 3) (Fin 3) (ZMod 2)) := [
  (!![0,0,0; 0,0,1; 1,0,0], !![0,1,0; 0,0,1; 1,0,0]),
  (!![0,0,0; 0,1,1; 1,1,1], !![0,1,0; 0,1,1; 1,0,0]),
  (!![0,0,0; 1,0,0; 0,1,0], !![0,0,1; 0,1,0; 1,0,0]),
  (!![0,0,0; 1,0,0; 1,1,0], !![0,1,1; 0,1,0; 1,0,0]),
  (!![0,0,0; 1,0,1; 1,0,0], !![0,1,1; 0,0,1; 1,0,0]),
  (!![0,0,0; 1,1,1; 0,1,1], !![0,0,1; 0,1,1; 1,0,0]),
  (!![0,0,1; 0,0,0; 0,1,0], !![1,0,0; 0,0,1; 0,1,0]),
  (!![0,0,1; 0,0,1; 1,1,0], !![1,0,0; 0,0,1; 1,1,0]),
  (!![0,0,1; 0,1,1; 0,1,1], !![1,1,0; 0,1,0; 0,1,1]),
  (!![0,0,1; 1,0,0; 0,0,0], !![0,1,0; 1,0,0; 0,0,1]),
  (!![0,0,1; 1,0,1; 0,0,0], !![1,1,0; 1,0,0; 0,0,1]),
  (!![0,0,1; 1,1,0; 1,1,1], !![0,1,0; 1,1,0; 1,1,1]),
  (!![0,1,0; 0,0,0; 1,0,0], !![0,0,1; 1,0,0; 0,1,0]),
  (!![0,1,0; 0,0,0; 1,1,0], !![1,0,1; 1,0,0; 0,1,0]),
  (!![0,1,0; 0,0,1; 0,0,0], !![1,0,0; 0,1,0; 0,0,1]),
  (!![0,1,0; 0,1,1; 0,1,1], !![1,0,0; 0,1,0; 0,1,1]),
  (!![0,1,0; 1,0,1; 0,1,0], !![1,0,0; 0,1,0; 1,0,1]),
  (!![0,1,0; 1,1,1; 1,0,1], !![1,0,0; 0,1,0; 1,1,1]),
  (!![0,1,1; 0,0,0; 0,1,0], !![1,0,1; 0,0,1; 0,1,0]),
  (!![0,1,1; 0,0,1; 0,0,0], !![1,1,0; 0,1,0; 0,0,1]),
  (!![0,1,1; 0,1,1; 1,0,1], !![0,0,1; 1,0,1; 1,1,0]),
  (!![0,1,1; 1,0,0; 1,0,0], !![0,1,0; 1,0,0; 0,1,1]),
  (!![0,1,1; 1,1,0; 0,1,1], !![0,1,0; 1,1,0; 1,0,1]),
  (!![0,1,1; 1,1,1; 1,1,1], !![1,1,0; 1,0,0; 0,1,1]),
  (!![1,0,1; 0,0,0; 1,1,1], !![1,0,0; 1,0,1; 0,1,0]),
  (!![1,0,1; 0,0,1; 1,0,1], !![1,1,0; 1,0,0; 1,0,1]),
  (!![1,0,1; 1,0,0; 1,0,1], !![0,1,0; 1,0,0; 1,0,1]),
  (!![1,0,1; 1,0,1; 0,1,1], !![1,0,0; 1,0,1; 1,1,0]),
  (!![1,0,1; 1,1,0; 1,1,0], !![0,1,0; 1,1,0; 0,1,1]),
  (!![1,0,1; 1,1,1; 0,1,0], !![1,1,0; 0,1,0; 1,1,1]),
  (!![1,1,0; 0,0,1; 1,1,1], !![1,0,0; 1,1,0; 1,1,1]),
  (!![1,1,0; 0,1,1; 1,1,0], !![1,0,0; 1,1,0; 1,0,1]),
  (!![1,1,0; 1,0,1; 1,0,1], !![1,0,0; 1,1,0; 0,1,1]),
  (!![1,1,0; 1,1,0; 0,1,0], !![1,0,1; 1,0,0; 1,1,0]),
  (!![1,1,0; 1,1,0; 1,0,0], !![0,0,1; 1,0,0; 1,1,0]),
  (!![1,1,0; 1,1,1; 0,0,0], !![1,0,0; 1,1,0; 0,0,1]),
  (!![1,1,1; 0,0,0; 1,0,1], !![0,0,1; 1,0,1; 0,1,0]),
  (!![1,1,1; 0,1,1; 1,0,0], !![1,1,0; 1,0,0; 1,1,1]),
  (!![1,1,1; 1,0,0; 0,1,1], !![0,1,0; 1,0,0; 1,1,1]),
  (!![1,1,1; 1,0,1; 1,1,1], !![1,1,0; 0,1,0; 1,0,1]),
  (!![1,1,1; 1,1,0; 0,0,0], !![0,1,0; 1,1,0; 0,0,1]),
  (!![1,1,1; 1,1,1; 1,1,0], !![1,0,1; 0,0,1; 1,1,0]),
]

def conjQ (N : Matrix (Fin 3) (Fin 3) (ZMod 2)) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  ((conjPairs.find? (fun p => decide (p.1 = N))).map Prod.snd).getD J3


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
lemma regList_complete (N : Matrix (Fin 3) (Fin 3) (ZMod 2)) (h3 : N ^ 3 = 0) (h2 : N ^ 2 ≠ 0) :
    N ∈ regList := by
  revert N
  decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
lemma conjQ_spec (N : Matrix (Fin 3) (Fin 3) (ZMod 2)) (hN : N ∈ regList) :
    (conjQ N).det = 1 ∧ conjQ N * N = J3 * conjQ N := by
  revert N
  decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
lemma fixed_check (C : Matrix (Fin 3) (Fin 3) (ZMod 2)) (hC : C ^ 3 = 0) :
    (J3 + C).det = 1 → (parAdj J3 C) ^ 3 = 0 → parAdj J3 C = 0 := by
  revert C
  decide

theorem solution (T : Matrix (Fin 3) (Fin 3) (ZMod 2)) (hT : T ≠ 0)
    (hnil : IsNilpotent T) (hrank : T.rank = 1) : ¬ IsNilpotentResidue T := by
  rintro ⟨N, C, hN, hC, hS, hTPar⟩
  have hN3 : N ^ 3 = 0 := GoloAux.isNilpotent_cube_zero N hN
  have hC3 : C ^ 3 = 0 := GoloAux.isNilpotent_cube_zero C hC
  have hT3 : T ^ 3 = 0 := GoloAux.isNilpotent_cube_zero T hnil
  have hformula := rank_kernel_image_aux N C hS
  have hrankEq : (parallelSum N C).rank + 3 = N.rank + C.rank := by
    simpa using hformula.2.2.2.1
  have hParRank : (parallelSum N C).rank = 1 := by
    rw [← hTPar]
    exact hrank
  have hNle : N.rank ≤ 2 := GoloAux.rank_le_two_of_nilpotent N hN
  have hCle : C.rank ≤ 2 := GoloAux.rank_le_two_of_nilpotent C hC
  have hNrank : N.rank = 2 := by omega
  have hCrank : C.rank = 2 := by omega
  have hNsq : N ^ 2 ≠ 0 := by
    intro h
    have hle : N.rank ≤ 1 := GoloAux.rank_le_one_of_sq_zero N h
    omega
  have hCsq : C ^ 2 ≠ 0 := by
    intro h
    have hle : C.rank ≤ 1 := GoloAux.rank_le_one_of_sq_zero C h
    omega
  have hNmem : N ∈ regList := regList_complete N hN3 hNsq
  let Q : Matrix (Fin 3) (Fin 3) (ZMod 2) := conjQ N
  have hQspec := conjQ_spec N hNmem
  have hQdet : Q.det = 1 := hQspec.1
  have hQN : Q * N = J3 * Q := hQspec.2
  have hQunitdet : IsUnit Q.det := by rw [hQdet]; exact isUnit_one
  have hQmul : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQunitdet
  have hQimul : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQunitdet
  have hJ3 : Q * N * Q⁻¹ = J3 := by
    calc Q * N * Q⁻¹ = (J3 * Q) * Q⁻¹ := by rw [hQN]
      _ = J3 * (Q * Q⁻¹) := by rw [Matrix.mul_assoc]
      _ = J3 := by rw [hQmul, mul_one]
  let C' : Matrix (Fin 3) (Fin 3) (ZMod 2) := Q * C * Q⁻¹
  have hC'3 : C' ^ 3 = 0 := by
    dsimp [C']
    rw [GoloAux.conj_pow Q Q⁻¹ C hQmul hQimul 3, hC3]
    simp
  have hSdet : (N + C).det = 1 := GoloAux.det_eq_one_of_isUnit (N + C) hS
  have hQidet : Q⁻¹.det = 1 := by
    rw [Matrix.det_nonsing_inv, hQdet]
    simp
  have hsum : J3 + C' = Q * (N + C) * Q⁻¹ := by
    dsimp [C']
    rw [← hJ3, ← Matrix.add_mul, ← Matrix.mul_add]
  have hdetC' : (J3 + C').det = 1 := by
    rw [hsum, Matrix.det_mul, Matrix.det_mul, hQdet, hQidet, hSdet]
    ring
  have hparConj : parallelSum J3 C' = Q * parallelSum N C * Q⁻¹ := by
    rw [← hJ3]
    dsimp [C']
    unfold parallelSum
    exact GoloAux.par_conj Q N C hQmul hQimul hS
  have hP3 : (parallelSum N C) ^ 3 = 0 := by
    rw [← hTPar]
    exact hT3
  have hcubePar : (parallelSum J3 C') ^ 3 = 0 := by
    rw [hparConj, GoloAux.conj_pow Q Q⁻¹ (parallelSum N C) hQmul hQimul 3, hP3]
    simp
  have hparAdj : parallelSum J3 C' = parAdj J3 C' := GoloAux.par_eq_parAdj J3 C' hdetC'
  have hcubeAdj : (parAdj J3 C') ^ 3 = 0 := by
    rw [← hparAdj]
    exact hcubePar
  have hzeroAdj : parAdj J3 C' = 0 := fixed_check C' hC'3 hdetC' hcubeAdj
  have hzeroPar : parallelSum J3 C' = 0 := by rw [hparAdj, hzeroAdj]
  have hzeroN : parallelSum N C = 0 := by
    have hconjzero : Q * parallelSum N C * Q⁻¹ = 0 := by rw [← hparConj, hzeroPar]
    exact (GoloAux.conj_eq_zero_iff Q Q⁻¹ (parallelSum N C) hQmul hQimul).mp hconjzero
  have hTzero : T = 0 := by rw [hTPar, hzeroN]
  exact hT hTzero

