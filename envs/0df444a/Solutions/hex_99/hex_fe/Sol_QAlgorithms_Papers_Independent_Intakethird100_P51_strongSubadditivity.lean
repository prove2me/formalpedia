-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P51.strongSubadditivity
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T18:13:18.547712+00:00
-- url     : https://prove2.me/submissions/99af2b87-6f4e-445b-aeb8-f3075b156921
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

/- Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import Definitions.hex_ff.hex_41.Def_QAlgorithms_Papers_Independent_Intakethird100_P51
import Definitions.hex_03.hex_a5.Def_QAlgorithms_Papers_Independent_Intakethird100_P84
import Theorems.hex_84.hex_6b.Thm_QAlgorithms_Papers_Independent_Claimed50_P12_backgroundSSA
import Theorems.hex_17.hex_dd.Thm_QAlgorithms_Papers_Independent_Intakethird100_P84_equalityInStrongSubadditivity

noncomputable section
open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator
open MeasureTheory
attribute [local instance] Classical.propDecidable Classical.decEq

theorem entropy_eq_log2_mul_vnEntropy {B : Type} [Fintype B] [DecidableEq B] (X : Matrix B B ℂ) :
    QAlgorithms.Papers.Independent.Information100.P56.entropy X =
      Real.log 2 * QAlgorithms.vnEntropy X := by
  have h2 : (Real.log 2) ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have hfun : (fun x : ℝ => x * Real.logb 2 x) = fun x : ℝ => (Real.log 2)⁻¹ * (x * Real.log x) := by
    funext x
    simp only [Real.logb]
    rw [div_eq_mul_inv]; ring
  unfold QAlgorithms.Papers.Independent.Information100.P56.entropy QAlgorithms.vnEntropy
  by_cases hX : X.IsHermitian
  · rw [hfun]
    have hsmul : (fun x : ℝ => (Real.log 2)⁻¹ * (x * Real.log x)) =
        fun x : ℝ => (Real.log 2)⁻¹ • (x * Real.log x) := by
      funext x; simp [smul_eq_mul]
    rw [hsmul, cfc_smul _ _ _ Real.continuous_mul_log.continuousOn]
    simp only [Matrix.trace_smul]
    rw [show (((Real.log 2)⁻¹ : ℝ) • (cfc (fun x : ℝ => x * Real.log x) X).trace).re =
        (Real.log 2)⁻¹ * (cfc (fun x : ℝ => x * Real.log x) X).trace.re from by
      rw [Complex.real_smul, Complex.re_ofReal_mul]]
    field_simp
  · have hz1 : cfc (fun x : ℝ => x * Real.log x) X = 0 :=
      cfc_apply_of_not_predicate (R := ℝ) _ (fun hs => hX hs.isHermitian)
    have hz2 : cfc (fun x : ℝ => x * Real.logb 2 x) X = 0 :=
      cfc_apply_of_not_predicate (R := ℝ) _ (fun hs => hX hs.isHermitian)
    simp [hz1, hz2]

theorem vnEntropy_eq_entropy_div {B : Type} [Fintype B] [DecidableEq B] (X : Matrix B B ℂ) :
    QAlgorithms.vnEntropy X =
      QAlgorithms.Papers.Independent.Information100.P56.entropy X / Real.log 2 := by
  rw [entropy_eq_log2_mul_vnEntropy]
  field_simp

theorem vnInst {E : Type} [Fintype E] (X : Matrix E E ℂ) (i1 i2 : DecidableEq E) :
    @QAlgorithms.vnEntropy E _ i1 X = @QAlgorithms.vnEntropy E _ i2 X := by
  have h : i1 = i2 := by funext a b; exact Subsingleton.elim _ _
  subst h; rfl

theorem liftAB_eq_embed12 {A B C : Type} [DecidableEq C]
    (X : Matrix (A × B) (A × B) ℂ) :
    QAlgorithms.Papers.Independent.Intakethird100.P51.liftAB X =
      QAlgorithms.Papers.Independent.Intakethird100.P84.embed12 (K := C) X := by
  ext p q
  simp only [QAlgorithms.Papers.Independent.Intakethird100.P51.liftAB,
    QAlgorithms.Papers.Independent.Intakethird100.P84.embed12]
  split <;> simp_all

theorem liftBC_eq {A B C : Type} [DecidableEq A]
    (X : Matrix (B × C) (B × C) ℂ) :
    QAlgorithms.Papers.Independent.Intakethird100.P51.liftBC X =
      Matrix.kronecker (1 : Matrix A A ℂ) X := by
  ext p q
  simp only [QAlgorithms.Papers.Independent.Intakethird100.P51.liftBC, Matrix.kronecker_apply,
    Matrix.one_apply]
  by_cases h : p.1 = q.1 <;> simp [h, Matrix.one_apply]

theorem liftB_eq {A B C : Type} [DecidableEq A] [DecidableEq C]
    (X : Matrix B B ℂ) :
    QAlgorithms.Papers.Independent.Intakethird100.P51.liftB X =
      Matrix.kronecker (1 : Matrix A A ℂ) (Matrix.kronecker X (1 : Matrix C C ℂ)) := by
  ext p q
  simp only [QAlgorithms.Papers.Independent.Intakethird100.P51.liftB, Matrix.kronecker_apply,
    Matrix.one_apply]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2.2 = q.2.2 <;> simp [h1, h2, Matrix.one_apply]

theorem solution {A B C : Type}
    [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [Nonempty A] [Nonempty B] [Nonempty C]
    (rho : QAlgorithms.Papers.Independent.Information100.P63.Mat (A × (B × C)))
    (h : QAlgorithms.Papers.Independent.Intakethird100.P51.FaithfulDensity rho) :
    0 ≤ QAlgorithms.Papers.Independent.Intakethird100.P51.ssaGap rho ∧
      (QAlgorithms.Papers.Independent.Intakethird100.P51.ssaGap rho = 0 ↔
        QAlgorithms.Papers.Independent.Intakethird100.P51.SSAlogCondition rho) := by
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hdens : QAlgorithms.IsDensityMatrix rho := ⟨h.1.posSemidef, h.2⟩
  have hgap : QAlgorithms.Papers.Independent.Intakethird100.P51.ssaGap rho =
      Real.log 2 * QAlgorithms.Papers.Independent.Claimed50.P12.cmi rho := by
    unfold QAlgorithms.Papers.Independent.Intakethird100.P51.ssaGap
      QAlgorithms.Papers.Independent.Claimed50.P12.cmi
    rw [entropy_eq_log2_mul_vnEntropy, entropy_eq_log2_mul_vnEntropy,
      entropy_eq_log2_mul_vnEntropy, entropy_eq_log2_mul_vnEntropy]
    ring
  have hineq : 0 ≤ QAlgorithms.Papers.Independent.Intakethird100.P51.ssaGap rho := by
    rw [hgap]
    exact mul_nonneg hlog2.le
      (QAlgorithms.Papers.Independent.Claimed50.P12.backgroundSSA rho hdens)
  refine ⟨hineq, ?_⟩
  have hgap0 : QAlgorithms.Papers.Independent.Intakethird100.P51.ssaGap rho = 0 ↔
      QAlgorithms.vnEntropy rho + QAlgorithms.vnEntropy (QAlgorithms.traceRight (QAlgorithms.traceLeft rho)) =
        QAlgorithms.vnEntropy (QAlgorithms.Papers.Independent.Dependency50.P21.marginalAB rho) +
          QAlgorithms.vnEntropy (QAlgorithms.traceLeft rho) := by
    rw [hgap]
    unfold QAlgorithms.Papers.Independent.Claimed50.P12.cmi
    constructor
    · intro hc
      have h0 : Real.log 2 * (QAlgorithms.vnEntropy (QAlgorithms.Papers.Independent.Dependency50.P21.marginalAB rho) +
          QAlgorithms.vnEntropy (QAlgorithms.traceLeft rho) -
          QAlgorithms.vnEntropy (QAlgorithms.traceRight (QAlgorithms.traceLeft rho)) -
          QAlgorithms.vnEntropy rho) = 0 := hc
      have h1 := (mul_eq_zero.mp h0).resolve_left hlog2.ne'
      linarith
    · intro hc
      have h1 : QAlgorithms.vnEntropy (QAlgorithms.Papers.Independent.Dependency50.P21.marginalAB rho) +
          QAlgorithms.vnEntropy (QAlgorithms.traceLeft rho) -
          QAlgorithms.vnEntropy (QAlgorithms.traceRight (QAlgorithms.traceLeft rho)) -
          QAlgorithms.vnEntropy rho = 0 := by linarith
      simp [h1]
  rw [hgap0]
  have hp84log : (QAlgorithms.vnEntropy rho + QAlgorithms.vnEntropy (QAlgorithms.traceRight (QAlgorithms.traceLeft rho)) =
        QAlgorithms.vnEntropy (QAlgorithms.Papers.Independent.Dependency50.P21.marginalAB rho) +
          QAlgorithms.vnEntropy (QAlgorithms.traceLeft rho)) ↔
      cfc Real.log rho - QAlgorithms.Papers.Independent.Intakethird100.P84.embed12 (K := C)
          (cfc Real.log (QAlgorithms.Papers.Independent.Dependency50.P21.marginalAB rho)) =
        Matrix.kronecker (1 : Matrix A A ℂ) (cfc Real.log (QAlgorithms.traceLeft rho)) -
          Matrix.kronecker (1 : Matrix A A ℂ)
            (Matrix.kronecker (cfc Real.log (QAlgorithms.traceRight (QAlgorithms.traceLeft rho))) (1 : Matrix C C ℂ)) := by
    have hp := (by
      letI : DecidableEq A := Classical.decEq A
      letI : DecidableEq B := Classical.decEq B
      letI : DecidableEq C := Classical.decEq C
      exact (QAlgorithms.Papers.Independent.Intakethird100.P84.equalityInStrongSubadditivity
        rho hdens h.1.isUnit).2)
    convert hp using 2 <;> first
      | exact vnInst _ _ _
      | (congr <;> funext a b <;> exact Subsingleton.elim _ _)
      | rfl
  unfold QAlgorithms.Papers.Independent.Intakethird100.P51.SSAlogCondition
    QAlgorithms.Papers.Independent.Intakethird100.P51.logMatrix
  rw [liftAB_eq_embed12, liftBC_eq, liftB_eq]
  exact hp84log
end
