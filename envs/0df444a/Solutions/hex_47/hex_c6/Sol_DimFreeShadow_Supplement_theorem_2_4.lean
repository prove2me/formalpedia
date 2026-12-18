-- Prove2me | solution 1 for DimFreeShadow.Supplement.theorem_2_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:39:49.882357+00:00
-- url     : https://prove2.me/submissions/44100ced-c13c-49a5-a962-f7f822e4f175

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_87.hex_bd.Def_DimFreeShadow_Supplement_pgmEffect

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open MeasureTheory Filter Topology Matrix
open scoped ComplexOrder MatrixOrder
open DimFreeShadow
open DimFreeShadow.Supplement

namespace T24

section Spec
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The scalar function of `supportPow`. -/
noncomputable def gz (z : ℂ) (x : ℝ) : ℂ := if x = 0 then 0 else Complex.exp (z * (Real.log x : ℂ))

theorem supportPow_spec (B : Matrix ι ι ℂ) (hB : B.IsHermitian) (z : ℂ) :
    WildeQIT.Recover.supportPow B z = (hB.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => gz z (hB.eigenvalues i)) * (hB.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  unfold WildeQIT.Recover.supportPow WildeQIT.Recover.spectralFun
  rw [dif_pos hB]
  rfl

theorem supportProj_spec (B : Matrix ι ι ℂ) (hB : B.IsHermitian) :
    WildeQIT.Recover.supportProj B = (hB.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => if hB.eigenvalues i = 0 then (0 : ℂ) else 1) *
      (hB.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  unfold WildeQIT.Recover.supportProj WildeQIT.Recover.spectralFun
  rw [dif_pos hB]

theorem self_spec (B : Matrix ι ι ℂ) (hB : B.IsHermitian) :
    B = (hB.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => ((hB.eigenvalues i : ℝ) : ℂ)) * (hB.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  conv_lhs => rw [hB.spectral_theorem]
  rfl

theorem U_star_mul (B : Matrix ι ι ℂ) (hB : B.IsHermitian) :
    (hB.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * (hB.eigenvectorUnitary : Matrix ι ι ℂ) = 1 := by
  rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _

theorem U_mul_star (B : Matrix ι ι ℂ) (hB : B.IsHermitian) :
    (hB.eigenvectorUnitary : Matrix ι ι ℂ) * (hB.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _

end Spec

section Main
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem trace_mul_psd_nonneg (M P : Matrix ι ι ℂ) (hM : M.PosSemidef) (hP : P.PosSemidef) :
    0 ≤ (M * P).trace := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  have hB' : P = Bᴴ * B := hB
  rw [hB', ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (hM.mul_mul_conjTranspose_same B).trace_nonneg

theorem psd_sum {Y : Type} (s : Finset Y) (A : Y → Matrix ι ι ℂ)
    (h : ∀ i ∈ s, (A i).PosSemidef) : (∑ i ∈ s, A i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PosSemidef.zero
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem one_sub_supportProj_psd (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    (1 - WildeQIT.Recover.supportProj A).PosSemidef := by
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hd : (diagonal (fun i => 1 - if hA.eigenvalues i = 0 then (0 : ℂ) else 1)).PosSemidef :=
    PosSemidef.diagonal (fun i => by simp only [Pi.zero_apply]; split_ifs <;> simp)
  have e : 1 - WildeQIT.Recover.supportProj A =
      U * diagonal (fun i => 1 - if hA.eigenvalues i = 0 then (0 : ℂ) else 1) * Uᴴ := by
    rw [supportProj_spec A hA]
    have : diagonal (fun i => 1 - if hA.eigenvalues i = 0 then (0 : ℂ) else 1) =
        1 - diagonal (fun i => if hA.eigenvalues i = 0 then (0 : ℂ) else 1) := by
      ext i j; by_cases h : i = j
      · subst h; simp
      · simp [h, Matrix.one_apply_ne h]
    rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, U_mul_star A hA]
  rw [e]
  exact hd.mul_mul_conjTranspose_same U

theorem supportProj_mul_self (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    WildeQIT.Recover.supportProj A * A = A := by
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hspec := self_spec A hA
  rw [supportProj_spec A hA]
  calc U * diagonal (fun i => if hA.eigenvalues i = 0 then (0 : ℂ) else 1) * Uᴴ * A
      = U * diagonal (fun i => if hA.eigenvalues i = 0 then (0 : ℂ) else 1) * Uᴴ *
          (U * diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * Uᴴ) := by
        exact congrArg (fun M => U * diagonal (fun i => if hA.eigenvalues i = 0 then (0 : ℂ) else 1) *
          Uᴴ * M) hspec
    _ = U * (diagonal (fun i => if hA.eigenvalues i = 0 then (0 : ℂ) else 1) * (Uᴴ * U) *
          diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ))) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
        rw [U_star_mul A hA, Matrix.mul_one, diagonal_mul_diagonal]
        have hf : (fun i => (if hA.eigenvalues i = 0 then (0 : ℂ) else 1) *
            ((hA.eigenvalues i : ℝ) : ℂ)) = (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) := by
          funext i
          split_ifs with h
          · simp [h]
          · simp
        rw [hf]
    _ = A := hspec.symm

theorem one_sub_supportProj_mul (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    (1 - WildeQIT.Recover.supportProj A) * A = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, supportProj_mul_self A hA.isHermitian, sub_self]

/-- A state dominated by `B` lives on the support of `B`. -/
theorem trace_one_sub_supportProj (B R : Matrix ι ι ℂ) (hB : B.PosSemidef) (hR : R.PosSemidef)
    (c : ℝ) (hc : 0 < c) (hle : (B - (c : ℂ) • R).PosSemidef) :
    ((1 - WildeQIT.Recover.supportProj B) * R).trace = 0 := by
  have hQ := one_sub_supportProj_psd B hB.isHermitian
  have h1 := trace_mul_psd_nonneg _ _ hQ hle
  have h2 := trace_mul_psd_nonneg _ _ hQ hR
  rw [Matrix.mul_sub, Matrix.trace_sub, one_sub_supportProj_mul B hB, Matrix.trace_zero, zero_sub,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h1
  have h1' := Complex.nonneg_iff.mp h1
  have h2' := Complex.nonneg_iff.mp h2
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at h1'
  apply Complex.ext
  · simp only [Complex.zero_re]
    have : c * ((1 - WildeQIT.Recover.supportProj B) * R).trace.re ≤ 0 := by linarith [h1'.1]
    have : ((1 - WildeQIT.Recover.supportProj B) * R).trace.re ≤ 0 := by
      by_contra hcon; push_neg at hcon; nlinarith
    linarith [h2'.1]
  · simp only [Complex.zero_im]; exact h2'.2.symm


theorem psd_mul_eq_zero {m : Type} [Fintype m] [DecidableEq m] (Q W : Matrix m m ℂ)
    (hQ : Q.PosSemidef) (hW : W.PosSemidef) (h : (Q * W).trace = 0) : Q * W = 0 := by
  obtain ⟨D, hD⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ.nonneg
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hW.nonneg
  have hD' : Q = Dᴴ * D := hD
  have hC' : W = Cᴴ * C := hC
  have h2 : ((C * Dᴴ)ᴴ * (C * Dᴴ)).trace = 0 := by
    rw [← h, hD', hC', conjTranspose_mul, conjTranspose_conjTranspose]
    rw [show D * Cᴴ * (C * Dᴴ) = (D * Cᴴ * C) * Dᴴ by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h3 : C * Dᴴ = 0 := trace_conjTranspose_mul_self_eq_zero_iff.mp h2
  rw [hD', hC']
  have : D * Cᴴ = 0 := by
    have := congrArg conjTranspose h3
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at this
  rw [show Dᴴ * D * (Cᴴ * C) = Dᴴ * (D * Cᴴ) * C by simp only [Matrix.mul_assoc], this]
  simp

end Main

theorem term_nonneg (da db ga gb : ℝ) (h z : ℂ) (hda : 0 ≤ da) (hdb : 0 ≤ db)
    (hsupp : (da = 0 ∨ db = 0) → z = 0)
    (hga : da ≠ 0 → ga = (Real.sqrt da)⁻¹) (hgb : db ≠ 0 → gb = (Real.sqrt db)⁻¹) :
    0 ≤ (da + db) / 2 * Complex.normSq h - 2 * (h * star z).re + ga * gb * Complex.normSq z := by
  by_cases hz : da = 0 ∨ db = 0
  · rw [hsupp hz]
    simp only [star_zero, mul_zero, Complex.zero_re, Complex.normSq_zero, mul_zero, sub_zero, add_zero]
    exact mul_nonneg (by linarith) (Complex.normSq_nonneg _)
  · push_neg at hz
    obtain ⟨ha, hb⟩ := hz
    have ha' : 0 < da := lt_of_le_of_ne hda (Ne.symm ha)
    have hb' : 0 < db := lt_of_le_of_ne hdb (Ne.symm hb)
    rw [hga ha, hgb hb]
    set sa := Real.sqrt da with hsa
    set sb := Real.sqrt db with hsb
    have hsa0 : 0 < sa := Real.sqrt_pos.mpr ha'
    have hsb0 : 0 < sb := Real.sqrt_pos.mpr hb'
    have hda_eq : da = sa ^ 2 := (Real.sq_sqrt hda).symm
    have hdb_eq : db = sb ^ 2 := (Real.sq_sqrt hdb).symm
    -- |Re(h z̄)| ≤ |h| |z|
    have hre : (h * star z).re ≤ ‖h‖ * ‖z‖ := by
      have := Complex.re_le_norm (h * star z)
      rwa [norm_mul, norm_star] at this
    set u := ‖h‖ with hu
    set v := ‖z‖ with hv
    have hnh : Complex.normSq h = u ^ 2 := by rw [hu, Complex.normSq_eq_norm_sq]
    have hnz : Complex.normSq z = v ^ 2 := by rw [hv, Complex.normSq_eq_norm_sq]
    rw [hnh, hnz, hda_eq, hdb_eq]
    have hu0 : 0 ≤ u := by positivity
    have hv0 : 0 ≤ v := by positivity
    -- (sa² + sb²)/2 ≥ sa sb, and sa sb u² - 2uv + v²/(sa sb) ≥ 0
    have hg : 0 < sa * sb := mul_pos hsa0 hsb0
    have hamgm : sa * sb ≤ (sa ^ 2 + sb ^ 2) / 2 := by nlinarith [sq_nonneg (sa - sb)]
    have hsq : 0 ≤ sa * sb * u ^ 2 - 2 * (u * v) + v ^ 2 / (sa * sb) := by
      have : sa * sb * u ^ 2 - 2 * (u * v) + v ^ 2 / (sa * sb) = (sa * sb * u - v) ^ 2 / (sa * sb) := by
        field_simp; ring
      rw [this]; positivity
    have h1 : sa * sb * u ^ 2 ≤ (sa ^ 2 + sb ^ 2) / 2 * u ^ 2 := mul_le_mul_of_nonneg_right hamgm (by positivity)
    have h2 : sa⁻¹ * sb⁻¹ * v ^ 2 = v ^ 2 / (sa * sb) := by field_simp
    rw [h2]
    nlinarith

theorem key_diag {n : Type} [Fintype n] (d : n → ℝ) (hd : ∀ a, 0 ≤ d a) (h z : Matrix n n ℂ)
    (hh : ∀ a b, h b a = star (h a b)) (hz : ∀ a b, z b a = star (z a b))
    (hzsupp : ∀ a b, (d a = 0 ∨ d b = 0) → z a b = 0) (γ : n → ℝ)
    (hγ : ∀ a, d a ≠ 0 → γ a = (Real.sqrt (d a))⁻¹) :
    0 ≤ ∑ a, ∑ b, d a * Complex.normSq (h a b) - 2 * ∑ a, ∑ b, (h a b * z b a).re +
      ∑ a, ∑ b, γ a * γ b * Complex.normSq (z a b) := by
  have hsym : ∑ a, ∑ b, d a * Complex.normSq (h a b) =
      ∑ a, ∑ b, (d a + d b) / 2 * Complex.normSq (h a b) := by
    have e1 : ∑ a, ∑ b, d a * Complex.normSq (h a b) = ∑ a, ∑ b, d b * Complex.normSq (h a b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      rw [hh b a, Complex.star_def, Complex.normSq_conj]
    have e2 : ∑ a, ∑ b, (d a + d b) / 2 * Complex.normSq (h a b) =
        (∑ a, ∑ b, d a * Complex.normSq (h a b) + ∑ a, ∑ b, d b * Complex.normSq (h a b)) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      ring
    rw [e2, ← e1]; ring
  rw [hsym, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro a _
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro b _
  rw [hz a b]
  exact term_nonneg (d a) (d b) (γ a) (γ b) (h a b) (z a b) (hd a) (hd b) (hzsupp a b) (hγ a) (hγ b)


section Pgm
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem gz_half (x : ℝ) (hx : 0 ≤ x) :
    gz (-1 / 2) x = (((if x = 0 then 0 else (Real.sqrt x)⁻¹ : ℝ)) : ℂ) := by
  unfold gz
  split_ifs with h
  · simp
  · have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
    have hs : (Real.sqrt x)⁻¹ = Real.exp (-1 / 2 * Real.log x) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx', ← Real.exp_neg]
      congr 1; ring
    rw [hs, Complex.ofReal_exp]
    congr 1
    push_cast; ring

theorem diag_herm (f : ι → ℝ) : (diagonal (fun a => ((f a : ℝ) : ℂ)))ᴴ = diagonal (fun a => ((f a : ℝ) : ℂ)) := by
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext a
  simp

theorem conj_herm (U A : Matrix ι ι ℂ) (hA : Aᴴ = A) : (U * A * Uᴴ)ᴴ = U * A * Uᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hA,
    Matrix.mul_assoc]

theorem trace_conj3 (U A B C : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) :
    ((U * A * Uᴴ) * (U * B * Uᴴ) * (U * C * Uᴴ)).trace = (A * B * C).trace := by
  have : (U * A * Uᴴ) * (U * B * Uᴴ) * (U * C * Uᴴ) = U * (A * B * C) * Uᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, ← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
  rw [this, Matrix.trace_mul_cycle, hU, Matrix.one_mul]

theorem trace_conj2 (U A B : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) :
    ((U * A * Uᴴ) * (U * B * Uᴴ)).trace = (A * B).trace := by
  have : (U * A * Uᴴ) * (U * B * Uᴴ) = U * (A * B) * Uᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
  rw [this, Matrix.trace_mul_cycle, hU, Matrix.one_mul]

theorem conj_cancel2 (U A B : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) :
    Uᴴ * ((U * A * Uᴴ) * (U * B * Uᴴ)) * U = A * B := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, ← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul,
    Matrix.mul_one]

theorem conj_cancel1 (U B : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) : Uᴴ * (U * B * Uᴴ) * U = B := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, Matrix.mul_one]

/-- The key inequality: `Tr(H²S) − 2Tr(HZ) + Tr(R Z R Z) ≥ 0`. -/
theorem key (S H Z : Matrix ι ι ℂ) (hS : S.PosSemidef) (hH : Hᴴ = H) (hZ : Zᴴ = Z)
    (hPZ : WildeQIT.Recover.supportProj S * Z = Z) (hZP : Z * WildeQIT.Recover.supportProj S = Z) :
    0 ≤ (H * H * S).trace.re - 2 * (H * Z).trace.re +
      (WildeQIT.Recover.supportPow S (-1 / 2) * Z * WildeQIT.Recover.supportPow S (-1 / 2) * Z).trace.re := by
  classical
  have hSh := hS.isHermitian
  set U : Matrix ι ι ℂ := (hSh.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  set dv := hSh.eigenvalues with hdv
  have hd0 : ∀ a, 0 ≤ dv a := hS.eigenvalues_nonneg
  have hUU : Uᴴ * U = 1 := U_star_mul S hSh
  have hUU' : U * Uᴴ = 1 := U_mul_star S hSh
  set γ : ι → ℝ := fun a => if dv a = 0 then 0 else (Real.sqrt (dv a))⁻¹ with hγ
  have hR : WildeQIT.Recover.supportPow S (-1 / 2) = U * diagonal (fun a => ((γ a : ℝ) : ℂ)) * Uᴴ := by
    rw [supportPow_spec S hSh]
    have : (fun i => gz (-1 / 2) (hSh.eigenvalues i)) = (fun a => ((γ a : ℝ) : ℂ)) :=
      funext (fun a => gz_half _ (hd0 a))
    rw [this]
  have hP : WildeQIT.Recover.supportProj S =
      U * diagonal (fun a => if dv a = 0 then (0 : ℂ) else 1) * Uᴴ := supportProj_spec S hSh
  have hSeq : S = U * diagonal (fun a => ((dv a : ℝ) : ℂ)) * Uᴴ := self_spec S hSh
  set h' := Uᴴ * H * U with hh'
  set z' := Uᴴ * Z * U with hz'
  have hHe : H = U * h' * Uᴴ := by
    rw [hh']; simp only [← Matrix.mul_assoc]; rw [hUU', Matrix.one_mul, Matrix.mul_assoc, hUU', Matrix.mul_one]
  have hZe : Z = U * z' * Uᴴ := by
    rw [hz']; simp only [← Matrix.mul_assoc]; rw [hUU', Matrix.one_mul, Matrix.mul_assoc, hUU', Matrix.mul_one]
  have hh'h : h'ᴴ = h' := by
    rw [hh', Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH,
      Matrix.mul_assoc]
  have hz'h : z'ᴴ = z' := by
    rw [hz', Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hZ,
      Matrix.mul_assoc]
  have hhs : ∀ a b, h' b a = star (h' a b) := by
    intro a b
    have := congrFun (congrFun hh'h a) b
    rw [Matrix.conjTranspose_apply] at this
    rw [← this, star_star]
  have hzs : ∀ a b, z' b a = star (z' a b) := by
    intro a b
    have := congrFun (congrFun hz'h a) b
    rw [Matrix.conjTranspose_apply] at this
    rw [← this, star_star]
  -- support of `z'`
  have hzsupp : ∀ a b, (dv a = 0 ∨ dv b = 0) → z' a b = 0 := by
    have hL : diagonal (fun a => if dv a = 0 then (0 : ℂ) else 1) * z' = z' := by
      have := congrArg (fun M => Uᴴ * M * U) hPZ
      rw [hP, hZe, conj_cancel2 _ _ _ hUU, conj_cancel1 _ _ hUU] at this
      exact this
    have hRt : z' * diagonal (fun a => if dv a = 0 then (0 : ℂ) else 1) = z' := by
      have := congrArg (fun M => Uᴴ * M * U) hZP
      rw [hP, hZe, conj_cancel2 _ _ _ hUU, conj_cancel1 _ _ hUU] at this
      exact this
    intro a b hab
    rcases hab with ha | hb
    · have := congrFun (congrFun hL a) b
      rw [Matrix.diagonal_mul, if_pos ha, zero_mul] at this
      exact this.symm
    · have := congrFun (congrFun hRt a) b
      rw [Matrix.mul_diagonal, if_pos hb, mul_zero] at this
      exact this.symm
  -- the three traces in the eigenbasis
  have t1 : (H * H * S).trace.re = ∑ a, ∑ b, dv a * Complex.normSq (h' a b) := by
    rw [hHe, hSeq, trace_conj3 _ _ _ _ hUU]
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Matrix.diag_apply, Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [hhs a b, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  have t2 : (H * Z).trace.re = ∑ a, ∑ b, (h' a b * z' b a).re := by
    rw [hHe, hZe, trace_conj2 _ _ _ hUU, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  have t3 : (WildeQIT.Recover.supportPow S (-1 / 2) * Z * WildeQIT.Recover.supportPow S (-1 / 2) * Z).trace.re =
      ∑ a, ∑ b, γ a * γ b * Complex.normSq (z' a b) := by
    rw [hR, hZe]
    have : U * diagonal (fun a => ((γ a : ℝ) : ℂ)) * Uᴴ * (U * z' * Uᴴ) *
        (U * diagonal (fun a => ((γ a : ℝ) : ℂ)) * Uᴴ) * (U * z' * Uᴴ) =
        U * (diagonal (fun a => ((γ a : ℝ) : ℂ)) * z' * diagonal (fun a => ((γ a : ℝ) : ℂ)) * z') * Uᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul, ← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul,
        ← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
    rw [this, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hzs a b, Complex.star_def]
    have : ((γ a : ℝ) : ℂ) * z' a b * ((γ b : ℝ) : ℂ) * (starRingEnd ℂ) (z' a b) =
        (((γ a * γ b * Complex.normSq (z' a b)) : ℝ) : ℂ) := by
      rw [show ((γ a : ℝ) : ℂ) * z' a b * ((γ b : ℝ) : ℂ) * (starRingEnd ℂ) (z' a b) =
          ((γ a : ℝ) : ℂ) * ((γ b : ℝ) : ℂ) * (z' a b * (starRingEnd ℂ) (z' a b)) by ring,
        Complex.mul_conj]
      push_cast; ring
    rw [this, Complex.ofReal_re]
  rw [t1, t2, t3]
  exact key_diag dv hd0 h' z' hhs hzs hzsupp γ (fun a ha => by simp only [hγ, if_neg ha])

end Pgm

end T24

open T24 in
theorem solution {X d : Type} [Fintype X] [Fintype d] [DecidableEq d] (q : X → ℝ)
    (hq : ∀ x, 0 < q x) (hq1 : ∑ x, q x = 1) (ρ : X → Matrix d d ℂ)
    (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (z : X → ℝ) :
    ∀ (W : Type) [Fintype W] (N : W → Matrix d d ℂ), QAlgorithms.IsPOVM N →
      ∀ zhat : W → ℝ,
        ∑ x, ∑ y, q x * (pgmEffect q ρ y * ρ x).trace.re * (z x - z y) ^ 2 ≤
          2 * ∑ x, ∑ w, q x * (N w * ρ x).trace.re * (z x - zhat w) ^ 2 := by
  intro W _ N hN zhat
  classical
  set S := pgmAvg q ρ with hSdef
  have hS : S.PosSemidef := by
    rw [hSdef]; unfold pgmAvg
    exact psd_sum _ _ (fun x _ => (hρ x).1.smul (Complex.zero_le_real.mpr (hq x).le))
  have hSh := hS.isHermitian
  set P := WildeQIT.Recover.supportProj S with hPdef
  set R := WildeQIT.Recover.supportPow S (-1 / 2) with hRdef
  have hle : ∀ x, (S - ((q x : ℝ) : ℂ) • ρ x).PosSemidef := by
    intro x
    have e : S - ((q x : ℝ) : ℂ) • ρ x = ∑ y ∈ Finset.univ.erase x, (q y : ℂ) • ρ y := by
      rw [hSdef]; unfold pgmAvg
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), add_sub_cancel_left]
    rw [e]; exact psd_sum _ _ (fun y _ => (hρ y).1.smul (Complex.zero_le_real.mpr (hq y).le))
  have h1P : ∀ x, (1 - P) * ρ x = 0 := fun x =>
    psd_mul_eq_zero _ _ (one_sub_supportProj_psd S hSh) (hρ x).1
      (trace_one_sub_supportProj S (ρ x) hS (hρ x).1 (q x) (hq x) (hle x))
  have hPρ : ∀ x, P * ρ x = ρ x := fun x => by
    have := h1P x; rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at this; exact this.symm
  set U : Matrix d d ℂ := (hSh.eigenvectorUnitary : Matrix d d ℂ) with hU
  have hUU : Uᴴ * U = 1 := U_star_mul S hSh
  have hPh : Pᴴ = P := by
    rw [hPdef, supportProj_spec S hSh]
    apply conj_herm
    rw [Matrix.diagonal_conjTranspose]
    congr 1; funext a; simp only [Pi.star_apply]; split_ifs <;> simp
  have hρP : ∀ x, ρ x * P = ρ x := fun x => by
    have := congrArg Matrix.conjTranspose (hPρ x)
    rwa [Matrix.conjTranspose_mul, hPh, (hρ x).1.isHermitian.eq] at this
  -- `R S R = P`
  have hRSR : R * S * R = P := by
    have hd0 : ∀ a, 0 ≤ hSh.eigenvalues a := hS.eigenvalues_nonneg
    have e := congrArg (fun M => R * M * R) (self_spec S hSh)
    rw [e, hRdef, hPdef, supportPow_spec S hSh, supportProj_spec S hSh]
    have : U * diagonal (fun i => gz (-1 / 2) (hSh.eigenvalues i)) * Uᴴ *
        (U * diagonal (fun i => ((hSh.eigenvalues i : ℝ) : ℂ)) * Uᴴ) *
        (U * diagonal (fun i => gz (-1 / 2) (hSh.eigenvalues i)) * Uᴴ) =
        U * (diagonal (fun i => gz (-1 / 2) (hSh.eigenvalues i)) *
          diagonal (fun i => ((hSh.eigenvalues i : ℝ) : ℂ)) *
          diagonal (fun i => gz (-1 / 2) (hSh.eigenvalues i))) * Uᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul, ← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
    rw [this, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 2
    congr 1
    funext a
    rw [gz_half _ (hd0 a)]
    split_ifs with h
    · simp
    · have hpos : 0 < hSh.eigenvalues a := lt_of_le_of_ne (hd0 a) (Ne.symm h)
      have hs := Real.sq_sqrt (hd0 a)
      have hs0 : 0 < Real.sqrt (hSh.eigenvalues a) := Real.sqrt_pos.mpr hpos
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      field_simp
      nlinarith [hs]
  -- the PGM outcome probabilities
  set t : X → X → ℝ := fun x y => (R * ρ y * R * ρ x).trace.re with ht_def
  have hG : ∀ x y, (pgmEffect q ρ y * ρ x).trace.re = q y * t x y := by
    intro x y
    show ((R * ((q y : ℂ) • ρ y) * R + (q y : ℂ) • (1 - P)) * ρ x).trace.re = q y * (R * ρ y * R * ρ x).trace.re
    rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, h1P x, smul_zero, Matrix.trace_zero, add_zero,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have ht : ∀ x y, t x y = t y x := by
    intro x y
    simp only [ht_def]
    rw [show R * ρ y * R * ρ x = (R * ρ y) * (R * ρ x) by simp only [Matrix.mul_assoc],
      show R * ρ x * R * ρ y = (R * ρ x) * (R * ρ y) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
  have hrow : ∀ x, ∑ y, q y * t x y = 1 := by
    intro x
    have h1 : (R * S * R * ρ x).trace = ∑ y, ((q y : ℝ) : ℂ) * (R * ρ y * R * ρ x).trace := by
      rw [hSdef]; unfold pgmAvg
      rw [Matrix.mul_sum, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [hRSR, hPρ, (hρ x).2] at h1
    have h2 := congrArg Complex.re h1
    rw [Complex.one_re, Complex.re_sum] at h2
    simp only [Complex.re_ofReal_mul] at h2
    exact h2.symm
  set Z : Matrix d d ℂ := ∑ x, ((q x * z x : ℝ) : ℂ) • ρ x with hZdef
  have hZh : Zᴴ = Z := by
    rw [hZdef, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Matrix.conjTranspose_smul, (hρ x).1.isHermitian.eq, Complex.star_def, Complex.conj_ofReal]
  have hPZ : P * Z = Z := by
    rw [hZdef, Matrix.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Matrix.mul_smul, hPρ]
  have hZP : Z * P = Z := by
    rw [hZdef, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Matrix.smul_mul, hρP]
  have hRZRZ : (R * Z * R * Z).trace.re = ∑ x, ∑ y, (q x * z x) * (q y * z y) * t y x := by
    rw [hZdef]
    simp only [Matrix.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sum,
      Matrix.trace_smul, Complex.re_sum, smul_eq_mul, Complex.re_ofReal_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    rw [show t y x = t x y from ht y x]
    simp only [ht_def]
    ring
  have hLHS : ∑ x, ∑ y, q x * (pgmEffect q ρ y * ρ x).trace.re * (z x - z y) ^ 2 =
      2 * ∑ x, q x * z x ^ 2 - 2 * (R * Z * R * Z).trace.re := by
    simp_rw [hG]
    rw [hRZRZ]
    have e1 : ∀ x y, q x * (q y * t x y) * (z x - z y) ^ 2 =
        (q x * z x ^ 2) * (q y * t x y) + (q y * z y ^ 2) * (q x * t y x) -
          2 * ((q x * z x) * (q y * z y) * t y x) := by
      intro x y; rw [ht y x]; ring
    simp_rw [e1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have a1 : ∑ x, ∑ y, (q x * z x ^ 2) * (q y * t x y) = ∑ x, q x * z x ^ 2 := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← Finset.mul_sum, hrow x, mul_one]
    have a2 : ∑ x, ∑ y, (q y * z y ^ 2) * (q x * t y x) = ∑ x, q x * z x ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [← Finset.mul_sum, hrow y, mul_one]
    rw [a1, a2]
    have h2 : ∑ x, ∑ y, 2 * (q x * z x * (q y * z y) * t y x) =
        2 * ∑ x, ∑ y, q x * z x * (q y * z y) * t y x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x _ => by rw [Finset.mul_sum])
    rw [h2]
    ring
  -- the competing measurement
  set H : Matrix d d ℂ := ∑ w, ((zhat w : ℝ) : ℂ) • N w with hHdef
  set H2 : Matrix d d ℂ := ∑ w, (((zhat w) ^ 2 : ℝ) : ℂ) • N w with hH2def
  have hNh : ∀ w, (N w)ᴴ = N w := fun w => (hN.1 w).isHermitian.eq
  have hHh : Hᴴ = H := by
    rw [hHdef, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [Matrix.conjTranspose_smul, hNh, Complex.star_def, Complex.conj_ofReal]
  have hRHS : ∑ x, ∑ w, q x * (N w * ρ x).trace.re * (z x - zhat w) ^ 2 =
      ∑ x, q x * z x ^ 2 - 2 * (H * Z).trace.re + (H2 * S).trace.re := by
    have hcol : ∀ x, ∑ w, (N w * ρ x).trace.re = 1 := by
      intro x
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hN.2, Matrix.one_mul, (hρ x).2,
        Complex.one_re]
    have hHZ : (H * Z).trace.re = ∑ x, ∑ w, zhat w * (q x * z x) * (N w * ρ x).trace.re := by
      rw [hHdef, hZdef]
      simp only [Matrix.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sum,
        Matrix.trace_smul, Complex.re_sum, smul_eq_mul, Complex.re_ofReal_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun w _ => ?_))
      ring
    have hH2S : (H2 * S).trace.re = ∑ x, ∑ w, zhat w ^ 2 * q x * (N w * ρ x).trace.re := by
      rw [hH2def, hSdef]; unfold pgmAvg
      simp only [Matrix.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sum,
        Matrix.trace_smul, Complex.re_sum, smul_eq_mul, Complex.re_ofReal_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun w _ => ?_))
      ring
    rw [hHZ, hH2S]
    have e1 : ∀ x w, q x * (N w * ρ x).trace.re * (z x - zhat w) ^ 2 =
        q x * z x ^ 2 * (N w * ρ x).trace.re - 2 * (zhat w * (q x * z x) * (N w * ρ x).trace.re) +
          zhat w ^ 2 * q x * (N w * ρ x).trace.re := by
      intro x w; ring
    simp_rw [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have a1 : ∑ x, ∑ w, q x * z x ^ 2 * (N w * ρ x).trace.re = ∑ x, q x * z x ^ 2 := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← Finset.mul_sum, hcol x, mul_one]
    rw [a1]
    simp only [Finset.mul_sum]
  -- `H₂ ⪰ H²`
  have hH2 : (H * H * S).trace.re ≤ (H2 * S).trace.re := by
    have hA : H2 - H * H = ∑ w, (((zhat w : ℝ) : ℂ) • (1 : Matrix d d ℂ) - H) * N w *
        (((zhat w : ℝ) : ℂ) • (1 : Matrix d d ℂ) - H)ᴴ := by
      have hA' : ∀ w, (((zhat w : ℝ) : ℂ) • (1 : Matrix d d ℂ) - H)ᴴ = ((zhat w : ℝ) : ℂ) • (1 : Matrix d d ℂ) - H := by
        intro w
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hHh,
          Complex.star_def, Complex.conj_ofReal]
      simp_rw [hA']
      have e : ∀ w, (((zhat w : ℝ) : ℂ) • (1 : Matrix d d ℂ) - H) * N w * (((zhat w : ℝ) : ℂ) • (1 : Matrix d d ℂ) - H) =
          (((zhat w) ^ 2 : ℝ) : ℂ) • N w - ((zhat w : ℝ) : ℂ) • (N w * H) - ((zhat w : ℝ) : ℂ) • (H * N w) +
            H * N w * H := by
        intro w
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_one, smul_smul, smul_sub]
        push_cast
        rw [sq]
        abel
      simp_rw [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have s1 : ∑ w, ((zhat w : ℝ) : ℂ) • (N w * H) = H * H := by
        rw [hHdef, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        rw [Matrix.smul_mul]
      have s2 : ∑ w, ((zhat w : ℝ) : ℂ) • (H * N w) = H * H := by
        conv_rhs => rw [hHdef]
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        rw [Matrix.mul_smul]
      have s3 : ∑ w, H * N w * H = H * H := by
        rw [← Finset.sum_mul, ← Matrix.mul_sum, hN.2, Matrix.mul_one]
      rw [s1, s2, s3, ← hH2def]
      abel
    have hpsd : (H2 - H * H).PosSemidef := by
      rw [hA]
      exact psd_sum _ _ (fun w _ => (hN.1 w).mul_mul_conjTranspose_same _)
    have h0 := Complex.nonneg_iff.mp (trace_mul_psd_nonneg _ _ hpsd hS)
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at h0
    linarith [h0.1]
  have hkey : 0 ≤ (H * H * S).trace.re - 2 * (H * Z).trace.re + (R * Z * R * Z).trace.re :=
    key S H Z hS hHh hZh hPZ hZP
  rw [hLHS, hRHS]
  linarith
