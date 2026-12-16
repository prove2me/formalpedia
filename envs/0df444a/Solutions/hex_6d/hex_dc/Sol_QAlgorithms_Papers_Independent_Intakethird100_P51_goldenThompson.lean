-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P51.goldenThompson
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-16T20:34:52.04642+00:00
-- url     : https://prove2.me/submissions/c0db4842-e77d-4707-8866-c11a55995b97

import Definitions.hex_ff.hex_41.Def_QAlgorithms_Papers_Independent_Intakethird100_P51
import Theorems.hex_7b.hex_58.Thm_QAlgorithms_Papers_Independent_Next46_P23_golden_thompson_family
noncomputable section
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator
open QAlgorithms.Papers.Independent.Information100.P63 (Mat)
open QAlgorithms.Papers.Independent.Dependency50.P21 (relativeEntropy IsSupported)
open QAlgorithms.Papers.Independent.Intakethird100.P51 (logMatrix)
set_option maxHeartbeats 800000

open QAlgorithms.Papers.Independent.Next46.P23 (golden_thompson_family)
open QAlgorithms.Papers.Independent.Information100.P71 (supportPower)
open NormedSpace (exp)
open Filter

private lemma deficit {A : Type} [Fintype A] (M N : Mat A)
    (hm : M.IsHermitian) (hn : N.IsHermitian)
    (h : (M * M * (N * N)).trace.re ≤ (N * M * (N * M)).trace.re) : Commute M N := by
  let C := M * N - N * M
  have e1 : (N * M * (M * N)).trace = (M * M * (N * N)).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm _ N, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc (N*N), trace_mul_comm]
  have e2 : (M * N * (N * M)).trace = (M * M * (N * N)).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm _ M, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc (M*M)]
  have e3 : (M * N * (M * N)).trace = (N * M * (N * M)).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm _ N, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc (N*M)]
  have hb : (Cᴴ * C).trace.re ≤ 0 := by
    unfold C
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hm.eq, hn.eq,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub,
      e1, e2, e3]
    simp only [Complex.sub_re]
    linarith
  obtain ⟨hp,hi⟩ := Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self C).trace_nonneg
  have z : (Cᴴ * C).trace = 0 := Complex.ext (le_antisymm hb hp) hi.symm
  exact sub_eq_zero.mp (trace_conjTranspose_mul_self_eq_zero_iff.mp z)

private lemma support_sq {A : Type} [Fintype A] [DecidableEq A] (Z : Mat A)
    (h : Z.IsHermitian) : supportPower Z 2 = Z * Z := by
  have e : (fun x : ℝ => if x = 0 then (0 : ℝ) else Real.rpow x 2) =
      (fun x : ℝ => id x ^ (2 : ℕ)) := by
    funext x
    split
    · subst x; norm_num
    · exact Real.rpow_two x
  rw [supportPower, e, cfc_pow id 2 Z continuousOn_id h.isSelfAdjoint,
    cfc_id ℝ Z h.isSelfAdjoint, sq]

private lemma half_comm {A : Type} [Fintype A] [DecidableEq A]
    (X Y : Mat A) (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (hc : Commute (exp ((2 : ℂ)⁻¹ • X)) (exp ((2 : ℂ)⁻¹ • Y))) : Commute X Y := by
  have h : Commute (CFC.log (exp ((2 : ℂ)⁻¹ • X))) (CFC.log (exp ((2 : ℂ)⁻¹ • Y))) :=
    ((hc.cfc_real Real.log).symm.cfc_real Real.log).symm
  have hr : IsSelfAdjoint (2 : ℂ)⁻¹ := by show star _ = _; simp
  rw [CFC.log_exp _ (hx.smul hr).isSelfAdjoint, CFC.log_exp _ (hy.smul hr).isSelfAdjoint] at h
  simpa [smul_smul] using (h.smul_left (2 : ℂ)).smul_right (2 : ℂ)

theorem solution {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (X Y : Mat A) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (NormedSpace.exp (X + Y)).trace.re ≤ (NormedSpace.exp X * NormedSpace.exp Y).trace.re ∧
      ((NormedSpace.exp (X + Y)).trace.re = (NormedSpace.exp X * NormedSpace.exp Y).trace.re ↔
        X * Y = Y * X) := by
  let : NormedAlgebra ℚ (Mat A) := .restrictScalars ℚ ℂ _
  obtain ⟨anti, formula, lim, gt, _⟩ := golden_thompson_family X Y hX hY
  refine ⟨gt, ?_, fun h => ?_⟩
  · intro he
    -- At p = 4 the trace formula is a square of a Hermitian sandwich.
    have h4 := formula 4 (by norm_num)
    have bound := le_of_tendsto lim (eventually_atTop.2 ⟨(4 : ℝ), fun p hp =>
      anti (show (4 : ℝ) ∈ Set.Ici 1 by norm_num)
        (show p ∈ Set.Ici (1 : ℝ) from le_trans (by norm_num : (1 : ℝ) ≤ 4) hp) hp⟩)
    rw [he, h4] at bound
    let Q := exp ((4 : ℂ)⁻¹ • X)
    let M := exp ((2 : ℂ)⁻¹ • X)
    let N := exp ((2 : ℂ)⁻¹ • Y)
    have hr : IsSelfAdjoint (2 : ℂ)⁻¹ := by show star _ = _; simp
    have hr4 : IsSelfAdjoint (4 : ℂ)⁻¹ := by show star _ = _; simp
    have hm : M.IsHermitian := (hX.smul hr).exp
    have hn : N.IsHermitian := (hY.smul hr).exp
    have hq : Q.IsHermitian := (hX.smul hr4).exp
    have hz : (Q * N * Q).IsHermitian := by
      show (Q * N * Q)ᴴ = Q * N * Q
      rw [conjTranspose_mul, conjTranspose_mul, hq.eq, hn.eq, Matrix.mul_assoc]
    have qq : Q * Q = M := by
      unfold Q M
      rw [← NormedSpace.exp_add_of_commute (Commute.refl _), ← add_smul]
      norm_num
    have mm (Z : Mat A) : exp ((2 : ℂ)⁻¹ • Z) * exp ((2 : ℂ)⁻¹ • Z) = exp Z := by
      rw [← NormedSpace.exp_add_of_commute (Commute.refl _), ← add_smul]
      norm_num
    have cyc : (Q * N * Q * (Q * N * Q)).trace = (N * M * (N * M)).trace := by
      simp only [← qq, Matrix.mul_assoc]
      rw [trace_mul_comm Q]
      simp only [Matrix.mul_assoc]
    rw [show ((4 : ℝ) : ℂ) = 4 by norm_num, show ((2 / 4 : ℝ) : ℂ) = (2 : ℂ)⁻¹ by norm_num,
      show (4 / 2 : ℝ) = 2 by norm_num, support_sq _ hz, cyc, ← mm X, ← mm Y] at bound
    exact half_comm X Y hX hY (deficit M N hm hn bound)
  · rw [NormedSpace.exp_add_of_commute (show Commute X Y from h)]

end
