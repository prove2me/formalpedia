-- Prove2me | solution 1 for QuadMatIneq.Reduced.theorem_3_5
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T16:27:19.431614+00:00
-- url     : https://prove2.me/submissions/31dac82e-1e85-4a2b-bac2-2757a2b1a943

import Mathlib
import Definitions.hex_b4.hex_79.Def_QuadMatIneq_Reduced_QMI

open Matrix
open scoped MatrixOrder

namespace QuadMatIneq.Reduced

variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ]

omit [Fintype ι] [DecidableEq ι] in
private theorem factor_of_kernel_inclusion (D : Matrix κ κ ℝ) (B : Matrix ι κ ℝ)
    (h : ∀ v, D *ᵥ v = 0 → B *ᵥ v = 0) : ∃ F : Matrix ι κ ℝ, F * D = B := by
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

omit [DecidableEq ρ] in
private theorem split_congruence_posDef {S : Matrix ι ι ℝ} {A : Matrix ρ ρ ℝ}
    (hS : S.PosDef) (hA : A.PosDef) (L : Matrix ρ ι ℝ) (R : Matrix ι ι ℝ)
    (W : Matrix ι ρ ℝ) (hRW : R + W * L = 1) :
    (Rᵀ * S * R + Lᵀ * A * L).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · simpa only [conjTranspose_eq_transpose_of_trivial] using
      (isHermitian_conjTranspose_mul_mul R hS.1).add
        (isHermitian_conjTranspose_mul_mul L hA.1)
  simp only [star_trivial, add_mulVec, dotProduct_add, quadratic_congruence]
  have nonnegR := hS.posSemidef.dotProduct_mulVec_nonneg (R *ᵥ x)
  have nonnegL := hA.posSemidef.dotProduct_mulVec_nonneg (L *ᵥ x)
  simp only [star_trivial] at nonnegR nonnegL
  by_cases hr : R *ᵥ x = 0
  · have hl : L *ᵥ x ≠ 0 := by
      intro hz
      apply hx
      have hv := congrArg (fun M : Matrix ι ι ℝ => M *ᵥ x) hRW
      simpa only [add_mulVec, ← mulVec_mulVec, hr, hz, mulVec_zero, add_zero, one_mulVec]
        using hv.symm
    exact add_pos_of_nonneg_of_pos nonnegR (by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hl)
  · exact add_pos_of_pos_of_nonneg (by simpa only [star_trivial] using hS.dotProduct_mulVec_pos hr) nonnegL

private theorem strict_image (P : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (W : Matrix ι ρ ℝ)
    (hP : InPi P) (hW : W.rank = Fintype.card ρ) (hne : (ZPlus P).Nonempty) :
    setMul (ZPlus P) W = ZPlus (PiW P W) := by
  have hWi : Function.Injective W.mulVec := by
    change Function.Injective W.mulVecLin
    apply LinearMap.ker_eq_bot.mp
    have hd := W.mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, hW, Module.finrank_fintype_fun_eq_card] at hd
    exact Submodule.finrank_eq_zero.mp (by omega)
  apply Set.Subset.antisymm
  · rintro _ ⟨Z, hZ, rfl⟩
    change (qmiForm P Z).PosDef at hZ
    change (qmiForm (PiW P W) (Z * W)).PosDef
    rw [compressed_form]
    have hrows : fromRows W (Z * W) = fromRows (1 : Matrix ι ι ℝ) Z * W := by simp
    rw [hrows, transpose_mul]
    simpa only [qmiForm, conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      hZ.conjTranspose_mul_mul_same hWi
  · intro Y hY
    change (qmiForm (PiW P W) Y).PosDef at hY
    obtain ⟨F, hF⟩ := factor_of_kernel_inclusion P.toBlocks₂₂ P.toBlocks₁₂ hP.2.2.2
    let C := -Fᵀ
    have hDt : P.toBlocks₂₂ᵀ = P.toBlocks₂₂ := by
      ext i j
      exact (hP.1.apply (Sum.inr j) (Sum.inr i)).symm
    have hBt : P.toBlocks₁₂ᵀ = P.toBlocks₂₁ := by
      ext i j
      exact (hP.1.apply (Sum.inl j) (Sum.inr i)).symm
    have hC : P.toBlocks₂₂ * C = -P.toBlocks₂₁ := by
      have ht := congrArg Matrix.transpose hF
      simp only [transpose_mul, hDt, hBt] at ht
      simp [C, ht]
    have hC' : Cᵀ * P.toBlocks₂₂ = -P.toBlocks₁₂ := by simp [C, hF]
    let S := P.toBlocks₁₁ + P.toBlocks₁₂ * C
    have centered (Z : Matrix κ ι ℝ) :
        qmiForm P Z = S + (Z - C)ᵀ * P.toBlocks₂₂ * (Z - C) := by
      have h := centered_form P C hC hC' (1 : Matrix ι ι ℝ) (Z - C)
      simpa [qmiForm, S] using h
    obtain ⟨Z₀, hZ₀⟩ := hne
    change (qmiForm P Z₀).PosDef at hZ₀
    have hS : S.PosDef := by
      have h := hZ₀.add_posSemidef
        (hP.2.1.conjTranspose_mul_mul_same (B := Z₀ - C))
      rw [centered Z₀] at h
      simpa [conjTranspose_eq_transpose_of_trivial, add_assoc] using h
    -- WL projects onto the range of W for the inner product defined by S.
    let G := Wᵀ * S * W
    have hG : G.PosDef := by
      simpa only [G, conjTranspose_eq_transpose_of_trivial] using hS.conjTranspose_mul_mul_same hWi
    let L := G⁻¹ * (Wᵀ * S)
    let R := 1 - W * L
    have hdet := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
    have hLW : L * W = 1 := by
      simpa only [L, G, Matrix.mul_assoc] using Matrix.nonsing_inv_mul G hdet
    have horth : Wᵀ * S * R = 0 := by
      have hGinv := Matrix.mul_nonsing_inv G hdet
      calc
        Wᵀ * S * R = Wᵀ * S - G * L := by simp [R, G, Matrix.mul_sub, Matrix.mul_assoc]
        _ = 0 := by
          change Wᵀ * S - G * (G⁻¹ * (Wᵀ * S)) = 0
          rw [← Matrix.mul_assoc, hGinv, Matrix.one_mul, sub_self]
    have horth' : Rᵀ * S * W = 0 := by
      have h := congrArg Matrix.transpose horth
      have hs : Sᵀ = S := by simpa only [conjTranspose_eq_transpose_of_trivial] using hS.1.eq
      simpa only [transpose_mul, transpose_transpose, transpose_zero, hs, Matrix.mul_assoc] using h
    have hRW : R + W * L = 1 := sub_add_cancel _ _
    have hsplit : S = Rᵀ * S * R + Lᵀ * G * L := by
      calc
        S = (R + W * L)ᵀ * S * (R + W * L) := by simp [hRW]
        _ = Rᵀ * S * R + Lᵀ * G * L := by
          simp only [transpose_add, transpose_mul, Matrix.add_mul, Matrix.mul_add, G]
          have leftCross : (Lᵀ * Wᵀ) * S * R = 0 := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ S R, horth, Matrix.mul_zero]
          have rightCross : Rᵀ * S * (W * L) = 0 := by
            rw [← Matrix.mul_assoc, horth', Matrix.zero_mul]
          rw [leftCross, rightCross, add_zero, zero_add]
          simp only [Matrix.mul_assoc]
    let E := Y - C * W
    let Z := C + E * L
    have hZW : Z * W = Y := by simp [Z, E, Matrix.add_mul, Matrix.mul_assoc, hLW]
    have hYform : qmiForm (PiW P W) Y = G + Eᵀ * P.toBlocks₂₂ * E := by
      rw [compressed_form]
      simpa [E, G, S] using centered_form P C hC hC' W E
    refine ⟨Z, ?_, hZW⟩
    change (qmiForm P Z).PosDef
    rw [centered, show Z - C = E * L by simp [Z], hsplit]
    have hSum := split_congruence_posDef hS hY L R W hRW
    rw [hYform] at hSum
    simpa only [transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, add_assoc] using hSum

end QuadMatIneq.Reduced

open QuadMatIneq.Reduced

theorem solution {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ]
    (P : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (W : Matrix ι ρ ℝ) (hP : InPi P)
    (hW : W.rank = Fintype.card ρ) (hne : (ZPlus P).Nonempty) :
    setMul (ZPlus P) W = ZPlus (PiW P W) :=
  strict_image P W hP hW hne
