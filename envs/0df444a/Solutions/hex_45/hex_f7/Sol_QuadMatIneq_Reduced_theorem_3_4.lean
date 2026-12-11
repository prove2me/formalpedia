-- Prove2me | solution 1 for QuadMatIneq.Reduced.theorem_3_4
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T16:50:43.153183+00:00
-- url     : https://prove2.me/submissions/bb627a24-8279-4e5a-987d-4adaab259fbf

import Mathlib
import Definitions.hex_b4.hex_79.Def_QuadMatIneq_Reduced_QMI

open Matrix
open scoped MatrixOrder

namespace QuadMatIneq.Reduced

variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ]

omit [Fintype ι] [DecidableEq ι] in
private theorem factor_of_kernel_inclusion {σ : Type*} [Fintype σ] [DecidableEq σ] (D : Matrix σ κ ℝ) (B : Matrix ι κ ℝ)
    (h : ∀ v, D *ᵥ v = 0 → B *ᵥ v = 0) : ∃ F : Matrix ι σ ℝ, F * D = B := by
  let d := D.mulVecLin
  let b := B.mulVecLin
  have hk : d.ker ≤ b.ker := fun _ hv => LinearMap.mem_ker.mpr (h _ (LinearMap.mem_ker.mp hv))
  obtain ⟨r, hr⟩ := (LinearMap.range d).subtype.exists_leftInverse_of_injective
    (LinearMap.range d).ker_subtype
  let f := (d.ker.liftQ b hk).comp (d.quotKerEquivRange.symm.toLinearMap.comp r)
  refine ⟨LinearMap.toMatrix' f, Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro v
  have hv : r (d v) = d.rangeRestrict v := LinearMap.congr_fun hr (d.rangeRestrict v)
  change d.ker.liftQ b hk (d.quotKerEquivRange.symm (r (d v))) = b v
  rw [hv]
  change d.ker.liftQ b hk (d.quotKerEquivRange.symm ⟨d v, _⟩) = b v
  rw [LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]

omit [DecidableEq ι] in
private theorem compressed_form (P : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
    (W : Matrix ι ρ ℝ) (Y : Matrix κ ρ ℝ) :
    qmiForm (PiW P W) Y = (fromRows W Y)ᵀ * P * fromRows W Y := by
  let T := fromBlocks W 0 0 (1 : Matrix κ κ ℝ)
  have hT : T * fromRows (1 : Matrix ρ ρ ℝ) Y = fromRows W Y := by
    simp [T, fromBlocks_mul_fromRows]
  have hTt : Tᵀ = fromBlocks Wᵀ 0 0 (1 : Matrix κ κ ℝ) := by
    simp [T, fromBlocks_transpose]
  unfold qmiForm PiW
  rw [← hTt, ← hT, transpose_mul]
  simp only [T, Matrix.mul_assoc]

omit [Fintype ρ] [DecidableEq ρ] in
private theorem centered_form (P : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
    (C : Matrix κ ι ℝ) (hC : P.toBlocks₂₂ * C = -P.toBlocks₂₁)
    (hC' : Cᵀ * P.toBlocks₂₂ = -P.toBlocks₁₂)
    (X : Matrix ι ρ ℝ) (E : Matrix κ ρ ℝ) :
    (fromRows X (C * X + E))ᵀ * P * fromRows X (C * X + E) =
      Xᵀ * (P.toBlocks₁₁ + P.toBlocks₁₂ * C) * X + Eᵀ * P.toBlocks₂₂ * E := by
  let T : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := fromBlocks 1 0 C 1
  have hTX : T * fromRows X E = fromRows X (C * X + E) := by
    simp [T, fromBlocks_mul_fromRows]
  have hPT : P * T = fromBlocks (P.toBlocks₁₁ + P.toBlocks₁₂ * C) P.toBlocks₁₂
      0 P.toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks P]
    simp [T, fromBlocks_multiply, hC]
  have hTPT : Tᵀ * (P * T) = fromBlocks (P.toBlocks₁₁ + P.toBlocks₁₂ * C)
      0 0 P.toBlocks₂₂ := by
    rw [hPT]
    simp [T, fromBlocks_transpose, fromBlocks_multiply, hC']
  rw [← hTX, transpose_mul]
  calc
    _ = (fromRows X E)ᵀ * (Tᵀ * (P * T)) * fromRows X E := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      simp only [hTPT, Matrix.mul_assoc, transpose_fromRows, fromBlocks_mul_fromRows,
        Matrix.zero_mul, add_zero, zero_add, fromCols_mul_fromRows]

omit [DecidableEq ι] [DecidableEq ρ] in
private theorem quadratic_congruence (M : Matrix ρ ρ ℝ) (K : Matrix ρ ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ ((Kᵀ * M * K) *ᵥ x) = (K *ᵥ x) ⬝ᵥ (M *ᵥ (K *ᵥ x)) := by
  simp only [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private theorem congruence_psd {n m : Type*} [Fintype n] [Fintype m]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (X : Matrix n m ℝ) :
    (Xᵀ * A * X).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same X

private theorem kernel_of_congruence {n m : Type*} [Fintype n] [Fintype m]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (X : Matrix n m ℝ) (v : m → ℝ)
    (hv : (Xᵀ * A * X) *ᵥ v = 0) : A *ᵥ (X *ᵥ v) = 0 := by
  apply (hA.dotProduct_mulVec_zero_iff _).mp
  rw [star_trivial, ← quadratic_congruence, hv, dotProduct_zero]

omit [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ] in
private theorem pinv_penrose {D : Matrix κ κ ℝ} (hD : D.IsHermitian) :
    IsMoorePenrose D (pinv D) := by
  unfold pinv
  apply Classical.epsilon_spec
  let e := hD.eigenvalues
  let U := Unitary.conjStarAlgAut ℝ (Matrix κ κ ℝ) hD.eigenvectorUnitary
  let A := diagonal e
  let B := diagonal (fun i => (e i)⁻¹)
  have hD' : D = U A := by simpa only [U, A, e, RCLike.ofReal_real_eq_id, Function.id_comp]
    using hD.spectral_theorem
  have hABA : A * B * A = A := by
    simp only [A, B, diagonal_mul_diagonal]
    congr 1
    ext i
    by_cases hi : e i = 0 <;> simp [hi]
  have hBAB : B * A * B = B := by
    simp only [A, B, diagonal_mul_diagonal]
    congr 1
    ext i
    by_cases hi : e i = 0 <;> simp [hi]
  have hdStar (d : κ → ℝ) : star (diagonal d) = diagonal d := by
    rw [star_eq_conjTranspose, diagonal_conjTranspose]
    simp only [star_trivial]
  refine ⟨U B, ?_⟩
  rw [hD']
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [map_mul] using congrArg U hABA
  · simpa only [map_mul] using congrArg U hBAB
  · simp only [← map_mul, ← conjTranspose_eq_transpose_of_trivial,
      ← star_eq_conjTranspose, ← map_star, A, B, diagonal_mul_diagonal, hdStar]
  · simp only [← map_mul, ← conjTranspose_eq_transpose_of_trivial,
      ← star_eq_conjTranspose, ← map_star, A, B, diagonal_mul_diagonal, hdStar]

omit [DecidableEq ρ] in
private theorem split_form (S : Matrix ι ι ℝ) (hS : S.IsHermitian)
    (W : Matrix ι ρ ℝ) (L : Matrix ρ ι ℝ) (hL : (Wᵀ * S * W) * L = Wᵀ * S) :
    S = (1 - W * L)ᵀ * S * (1 - W * L) + Lᵀ * (Wᵀ * S * W) * L := by
  let R := 1 - W * L
  have horth : Wᵀ * S * R = 0 := by
    simp only [R, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hL, sub_self]
  have horth' : Rᵀ * S * W = 0 := by
    have hs : Sᵀ = S := by simpa only [conjTranspose_eq_transpose_of_trivial] using hS.eq
    simpa only [transpose_mul, transpose_transpose, transpose_zero, hs, Matrix.mul_assoc]
      using congrArg Matrix.transpose horth
  have hRW : R + W * L = 1 := sub_add_cancel _ _
  calc
    S = (R + W * L)ᵀ * S * (R + W * L) := by simp [hRW]
    _ = Rᵀ * S * R + Lᵀ * (Wᵀ * S * W) * L := by
      simp only [transpose_add, transpose_mul, Matrix.add_mul, Matrix.mul_add]
      have leftCross : (Lᵀ * Wᵀ) * S * R = 0 := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ S R, horth, Matrix.mul_zero]
      have rightCross : Rᵀ * S * (W * L) = 0 := by
        rw [← Matrix.mul_assoc, horth', Matrix.zero_mul]
      rw [leftCross, rightCross, add_zero, zero_add]
      simp only [Matrix.mul_assoc]

private theorem compatible_lift (S : Matrix ι ι ℝ) (hS : S.PosSemidef)
    (D : Matrix κ κ ℝ) (hD : (-D).PosSemidef) (W : Matrix ι ρ ℝ) (E : Matrix κ ρ ℝ)
    (hE : (Wᵀ * S * W + Eᵀ * D * E).PosSemidef)
    (hreg : W.rank = Fintype.card ρ ∨ IsUnit D) :
    ∃ F : Matrix κ ι ℝ, F * W = E ∧ (S + Fᵀ * D * F).PosSemidef := by
  let G := Wᵀ * S * W
  have hG := congruence_psd hS W
  have ht (A : Matrix ι ι ℝ) (hA : A.IsHermitian) : Aᵀ = A := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hA.eq
  have hGt : Gᵀ = G := by simpa only [conjTranspose_eq_transpose_of_trivial] using hG.1.eq
  obtain ⟨T, hT⟩ := factor_of_kernel_inclusion G (S * W)
    (fun v hv => by simpa only [mulVec_mulVec] using kernel_of_congruence hS W v hv)
  let L := Tᵀ
  have hL : G * L = Wᵀ * S := by
    simpa only [L, transpose_mul, hGt, ht S hS.1] using congrArg Matrix.transpose hT
  -- A lift preserving the Gram equation gives a semidefinite extension.
  have finish (K : Matrix ρ ι ℝ) (hK : G * K = Wᵀ * S) (hEK : E * K * W = E) :
      ∃ F : Matrix κ ι ℝ, F * W = E ∧ (S + Fᵀ * D * F).PosSemidef := by
    refine ⟨E * K, hEK, ?_⟩
    have h := (congruence_psd hS (1 - W * K)).add (congruence_psd hE K)
    rw [split_form S hS.1 W K hK]
    simpa only [transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, add_assoc] using h
  rcases hreg with hW | hunit
  · have hWi : Function.Injective W.mulVec := by
      change Function.Injective W.mulVecLin
      apply LinearMap.ker_eq_bot.mp
      have hd := W.mulVecLin.finrank_range_add_finrank_ker
      rw [← Matrix.rank, hW, Module.finrank_fintype_fun_eq_card] at hd
      exact Submodule.finrank_eq_zero.mp (by omega)
    obtain ⟨J, hJ⟩ := factor_of_kernel_inclusion W (1 : Matrix ρ ρ ℝ) (fun v hv => by
      rw [one_mulVec]
      exact hWi (hv.trans (mulVec_zero W).symm))
    let N := 1 - L * W
    have hN : G * N = 0 := by
      simp only [N, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hL, G, sub_self]
    let K := L + N * J
    apply finish K
    · simp only [K, Matrix.mul_add, ← Matrix.mul_assoc, hL, hN, Matrix.zero_mul, add_zero]
    · have hKW : K * W = 1 := by
        simp only [K, Matrix.add_mul, Matrix.mul_assoc N J W, hJ, Matrix.mul_one]
        exact add_sub_cancel (L * W) 1
      rw [Matrix.mul_assoc, hKW, Matrix.mul_one]
  · have hneg := congruence_psd hD E
    have hneg' : (-(Eᵀ * D * E)).PosSemidef := by simpa using hneg
    have hker (v : ρ → ℝ) (hv : G *ᵥ v = 0) : E *ᵥ v = 0 := by
      have hn := hneg'.dotProduct_mulVec_nonneg v
      have hp := hE.dotProduct_mulVec_nonneg v
      change 0 ≤ star v ⬝ᵥ ((G + Eᵀ * D * E) *ᵥ v) at hp
      simp only [add_mulVec, hv, zero_add] at hp
      rw [neg_mulVec, dotProduct_neg] at hn
      have hz := le_antisymm (neg_nonneg.mp hn) hp
      have hzero : (Eᵀ * -D * E) *ᵥ v = 0 := by
        apply (hneg.dotProduct_mulVec_zero_iff _).mp
        simp only [Matrix.mul_neg, Matrix.neg_mul, neg_mulVec, dotProduct_neg, hz, neg_zero]
      have hDv := kernel_of_congruence hD E v hzero
      apply Matrix.mulVec_injective_of_isUnit hunit
      simpa [neg_mulVec] using hDv
    obtain ⟨F, hF⟩ := factor_of_kernel_inclusion G E hker
    apply finish L hL
    rw [← hF, Matrix.mul_assoc F G L, hL, Matrix.mul_assoc]

end QuadMatIneq.Reduced

open QuadMatIneq.Reduced

theorem solution {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ]
    (P : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (W : Matrix ι ρ ℝ) (hP : InPi P) :
    setMul (ZSet P) W ⊆ ZSet (PiW P W) ∧
    (W.rank = Fintype.card ρ ∨ IsUnit P.toBlocks₂₂ →
      setMul (ZSet P) W = ZSet (PiW P W)) := by
  have hincl : setMul (ZSet P) W ⊆ ZSet (PiW P W) := by
    rintro _ ⟨Z, hZ, rfl⟩
    change (qmiForm (PiW P W) (Z * W)).PosSemidef
    rw [compressed_form]
    have hr : fromRows W (Z * W) = fromRows (1 : Matrix ι ι ℝ) Z * W := by simp
    rw [hr, transpose_mul]
    exact (by simpa only [qmiForm, Matrix.mul_assoc] using congruence_psd hZ W)
  refine ⟨hincl, fun hreg => Set.Subset.antisymm hincl ?_⟩
  intro Y hY
  change (qmiForm (PiW P W) Y).PosSemidef at hY
  let D := P.toBlocks₂₂
  let B := P.toBlocks₁₂
  have hDt : Dᵀ = D := by
    ext i j
    exact (hP.1.apply (Sum.inr j) (Sum.inr i)).symm
  have hBt : Bᵀ = P.toBlocks₂₁ := by
    ext i j
    exact (hP.1.apply (Sum.inl j) (Sum.inr i)).symm
  have hDh : D.IsHermitian := by
    simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hDt
  obtain ⟨T, hT⟩ := factor_of_kernel_inclusion D B hP.2.2.2
  have hTt : D * Tᵀ = P.toBlocks₂₁ := by
    simpa only [transpose_mul, hDt, hBt] using congrArg Matrix.transpose hT
  let C := -(pinv D * P.toBlocks₂₁)
  have hC : D * C = -P.toBlocks₂₁ := by
    change D * -(pinv D * P.toBlocks₂₁) = -P.toBlocks₂₁
    have hDXD := (pinv_penrose hDh).1
    rw [Matrix.mul_neg, ← hTt]
    simpa only [Matrix.mul_assoc] using congrArg (fun M : Matrix κ κ ℝ => -(M * Tᵀ)) hDXD
  have hC' : Cᵀ * D = -B := by
    simpa only [transpose_mul, hDt, transpose_neg, ← hBt, transpose_transpose]
      using congrArg Matrix.transpose hC
  let S := schur P
  have hS : P.toBlocks₁₁ + B * C = S := by
    simp only [S, schur, B, C, D, Matrix.mul_neg, sub_eq_add_neg, Matrix.mul_assoc]
  let E := Y - C * W
  have hYe : (Wᵀ * S * W + Eᵀ * D * E).PosSemidef := by
    rw [compressed_form] at hY
    have h := centered_form P C hC hC' W E
    change (fromRows W (C * W + E))ᵀ * P * fromRows W (C * W + E) =
      Wᵀ * (P.toBlocks₁₁ + B * C) * W + Eᵀ * D * E at h
    rw [hS, show C * W + E = Y by simp [E]] at h
    rwa [← h]
  obtain ⟨F, hFW, hF⟩ := compatible_lift S hP.2.2.1 D hP.2.1 W E hYe hreg
  refine ⟨C + F, ?_, ?_⟩
  · change (qmiForm P (C + F)).PosSemidef
    have h := centered_form P C hC hC' (1 : Matrix ι ι ℝ) F
    change _ = (1 : Matrix ι ι ℝ)ᵀ * (P.toBlocks₁₁ + B * C) * 1 + Fᵀ * D * F at h
    rw [hS] at h
    simp only [transpose_one, Matrix.one_mul, Matrix.mul_one] at h
    rwa [qmiForm, h]
  · simp [Matrix.add_mul, hFW, E]
