-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P51.klein
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-16T20:32:46.853927+00:00
-- url     : https://prove2.me/submissions/113a3e4b-a306-4079-b70c-1321d78b85e7

import Definitions.hex_ff.hex_41.Def_QAlgorithms_Papers_Independent_Intakethird100_P51
noncomputable section
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator
open QAlgorithms.Papers.Independent.Information100.P63 (Mat)
open QAlgorithms.Papers.Independent.Dependency50.P21 (relativeEntropy IsSupported)
open QAlgorithms.Papers.Independent.Intakethird100.P51 (logMatrix)
set_option maxHeartbeats 800000

private lemma scalarStrict {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    0 < x * Real.log x - x * Real.log y - (x - y) := by
  have h := Real.log_lt_sub_one_of_pos (div_pos hy hx)
    (show y / x ≠ 1 from fun he => hne ((div_eq_one_iff_eq hx.ne').mp he).symm)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have hh := mul_lt_mul_of_pos_left h hx
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hx.ne'] at hh
  linarith

theorem solution {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (X Y : Mat A) (hX : X.PosDef) (hY : Y.PosDef) :
    (X - Y).trace.re ≤ (relativeEntropy X Y).toReal ∧
      ((relativeEntropy X Y).toReal = (X - Y).trace.re ↔ X = Y) := by
  have hs : IsSupported X Y := by
    have hi : Function.Injective Y.mulVecLin := mulVec_injective_iff_isUnit.mpr hY.isUnit
    unfold IsSupported
    rw [LinearMap.ker_eq_bot.mpr hi]
    exact bot_le
  rw [relativeEntropy, if_pos hs, EReal.toReal_coe]
  let U : Mat A := hX.1.eigenvectorUnitary
  let V : Mat A := hY.1.eigenvectorUnitary
  let W := Uᴴ * V
  let x := hX.1.eigenvalues
  let y := hY.1.eigenvalues
  have uu : U * Uᴴ = 1 := Unitary.coe_mul_star_self hX.1.eigenvectorUnitary
  have u : Uᴴ * U = 1 := Unitary.coe_star_mul_self hX.1.eigenvectorUnitary
  have vv : V * Vᴴ = 1 := Unitary.coe_mul_star_self hY.1.eigenvectorUnitary
  have v : Vᴴ * V = 1 := Unitary.coe_star_mul_self hY.1.eigenvectorUnitary
  have xu : Uᴴ * X = diagonal (fun i => (x i : ℂ)) * Uᴴ := by
    have e : X = U * diagonal (fun i => (x i : ℂ)) * Uᴴ := hX.1.spectral_theorem
    rw [e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, u, Matrix.one_mul]
  have yv : Y * V = V * diagonal (fun j => (y j : ℂ)) := by
    have e : Y = V * diagonal (fun j => (y j : ℂ)) * Vᴴ := hY.1.spectral_theorem
    rw [e, Matrix.mul_assoc, v, Matrix.mul_one]
  have fx : Uᴴ * cfc (fun a : ℝ => a * Real.log a) X =
      diagonal (fun i => ((x i * Real.log (x i) : ℝ) : ℂ)) * Uᴴ := by
    rw [hX.1.cfc_eq]
    change Uᴴ * (U * _ * Uᴴ) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, u, Matrix.one_mul]
    rfl
  have gy : cfc Real.log Y * V =
      V * diagonal (fun j => (Real.log (y j) : ℂ)) := by
    rw [hY.1.cfc_eq]
    change V * _ * Vᴴ * V = _
    rw [Matrix.mul_assoc, v, Matrix.mul_one]
    rfl
  let D := cfc (fun a : ℝ => a * Real.log a) X - X * cfc Real.log Y - (X - Y)
  let g := fun i j => x i * Real.log (x i) - x i * Real.log (y j) - (x i - y j)
  -- The two eigenbases need not coincide. The change of basis is W.
  have entry (i j : A) : (Uᴴ * D * V) i j = (g i j : ℂ) * W i j := by
    unfold D
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, fx, ← Matrix.mul_assoc Uᴴ X,
      xu, Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc Uᴴ Y, yv,
      Matrix.mul_assoc _ (cfc Real.log Y), gy]
    simp only [Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc Uᴴ V, Matrix.sub_apply, diagonal_mul,
      mul_diagonal, g, W, Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  have tr : D.trace.re = ∑ i, ∑ j, g i j * Complex.normSq (W i j) := by
    have h : (Uᴴ * D * V * Wᴴ).trace = D.trace := by
      unfold W
      rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
        Matrix.mul_assoc _ V, vv, Matrix.mul_one, trace_mul_cycle, uu, Matrix.one_mul]
    rw [← h, Matrix.trace, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [diag_apply, Matrix.mul_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [entry, conjTranspose_apply, ← starRingEnd_apply, mul_assoc, Complex.mul_conj,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have nn (i j : A) : 0 ≤ g i j * Complex.normSq (W i j) := by
    refine mul_nonneg ?_ (Complex.normSq_nonneg _)
    by_cases h : x i = y j
    · simp [g,h]
    exact (scalarStrict (hX.eigenvalues_pos i) (hY.eigenvalues_pos j) h).le
  have nonneg : 0 ≤ D.trace.re := tr.symm ▸
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => nn i j
  have gap : D.trace.re =
      (cfc (fun a : ℝ => a * Real.log a) X - X * cfc Real.log Y).trace.re - (X - Y).trace.re :=
    by unfold D; rw [trace_sub, Complex.sub_re]
  rw [gap] at nonneg
  refine ⟨sub_nonneg.mp nonneg, ?_, ?_⟩
  · intro he
    have hz := tr.symm.trans (gap.trans (sub_eq_zero.mpr he))
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg fun j _ => nn i j)).mp hz
    have inter : Uᴴ * X * V = Uᴴ * Y * V := by
      rw [xu, Matrix.mul_assoc, Matrix.mul_assoc Uᴴ Y, yv, ← Matrix.mul_assoc Uᴴ V]
      ext i j
      rw [diagonal_mul, mul_diagonal]
      by_cases hij : x i = y j
      · rw [hij, mul_comm]
      have hpos := scalarStrict (hX.eigenvalues_pos i) (hY.eigenvalues_pos j) hij
      have z := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nn i j)).mp
        (hz' i (Finset.mem_univ _)) j (Finset.mem_univ _)
      have w : W i j = 0 := Complex.normSq_eq_zero.mp
        ((mul_eq_zero.mp z).resolve_left hpos.ne')
      change _ * W i j = W i j * _
      rw [w, mul_zero, zero_mul]
    have recover (P : Mat A) : U * (Uᴴ * P * V) * Vᴴ = P := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, uu, Matrix.one_mul, Matrix.mul_assoc,
        vv, Matrix.mul_one]
    exact (recover X).symm.trans ((congrArg (fun M => U * M * Vᴴ) inter).trans (recover Y))
  · rintro rfl
    rw [hX.1.cfc_eq, hX.1.cfc_eq]
    conv => lhs; arg 1; arg 1; rhs; lhs; rw [hX.1.spectral_theorem]
    simp only [Matrix.IsHermitian.cfc, ← map_mul, diagonal_mul_diagonal]
    simp [Function.comp_def]

end
