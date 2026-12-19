-- Prove2me | solution 1 for DynThreshRD.sparse_negative_contrast
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:28:47.120545+00:00
-- url     : https://prove2.me/submissions/08e0b627-dfb3-457f-8a42-9094873e0089

import Definitions.hex_e8.hex_a9.Def_DynThreshRD_SparseStatistics
open DynThreshRD DynThreshRD.SparseDesign MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal Topology
noncomputable section
private lemma cT : Continuous triangle := continuous_const.max (continuous_const.sub continuous_abs)
private lemma cpT : HasCompactSupport triangle := by
  apply HasCompactSupport.intro (K := Icc (-1:ℝ) 1) isCompact_Icc
  intro x hx
  have h : 1 < |x| := by contrapose! hx; exact abs_le.mp hx
  exact max_eq_left (by linarith)
private lemma cB : Continuous bump := by unfold bump; fun_prop
private lemma bn (x : ℝ) : 0 ≤ bump x := mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
private def B (x : ℝ) := bump x * triangle x
private lemma cB' : Continuous B := cB.mul cT
private lemma cpB : HasCompactSupport B := HasCompactSupport.mul_left cpT
private lemma Bnn (x : ℝ) : 0 ≤ B x := mul_nonneg (bn x) (le_max_left _ _)
private lemma supp (x : ℝ) (hx : B x ≠ 0) : 0 < x ∧ x ≤ 1/4 := by
  have hn : bump x ≠ 0 := left_ne_zero_of_mul hx
  unfold bump at hn
  have h1 := left_ne_zero_of_mul hn
  have h2 := right_ne_zero_of_mul hn
  rw [Ne,Real.smoothTransition.zero_iff_nonpos,not_le] at h1 h2
  constructor <;> linarith
private lemma hBt : 0 < ∫ x, B x := by
  apply cB'.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (3:ℝ)/16) cpB Bnn
  simp [B,bump,triangle,Real.smoothTransition.zero_iff_nonpos]; norm_num
private def posK (x : ℝ) := (Ici (0:ℝ)).indicator triangle x
private lemma intP : Integrable posK := (cT.integrable_of_hasCompactSupport cpT).indicator measurableSet_Ici
private lemma flipIntegral (F : ℝ → ℝ) : (∫ x, F (-x)) = ∫ x, F x := by
  simpa [div_neg] using Measure.integral_comp_div F (-1)
private lemma hHalf : (∫ x, posK x) + (∫ x, posK x) = ∫ x, triangle x := by
  nth_rw 2 [← flipIntegral posK]
  rw [← integral_add intP intP.comp_neg]
  apply integral_congr_ae
  have hae : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hae] with x hx
  rcases lt_or_gt_of_ne hx with h | h
  · simp [posK,indicator,h.not_ge,h.le,triangle,not_le.mpr h]
  · simp [posK,indicator,h.le,h.not_ge,triangle]
private lemma hOdd : (∫ x : ℝ, triangle x * x) = 0 := by
  have h := flipIntegral (fun x : ℝ => triangle x * x)
  simp only [show ∀ x : ℝ, triangle (-x)=triangle x from fun x => by simp [triangle],mul_neg,integral_neg] at h
  linarith
private lemma Hval :
    0 < groupMoment false none ∧ groupMoment false (some 0) = groupMoment false none / 2 ∧ groupMoment false (some 1) = 0 := by
  have hI : 0 < ∫ x, triangle x := cT.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) cpT (fun _ => le_max_left _ _) (by norm_num [triangle])
  have he (x : ℝ) : triangle x * mult (some 0) x = posK x := by
    change triangle x * (if 0 ≤ x then 1 else 0) = _
    by_cases h : 0 ≤ x <;> simp [h,posK,indicator]
  have h1 (x : ℝ) : mult (some 1) x = x := rfl
  simp only [groupMoment,profile,Bool.false_eq_true,if_false,one_mul]
  simp_rw [he,h1]
  simp only [mult,Option.elim_none,mul_one,hOdd,mul_zero]
  exact ⟨by linarith,by linarith [hHalf],True.intro⟩
private lemma Bval :
    0 < groupMoment true none ∧ groupMoment true (some 0) = groupMoment true none ∧ groupMoment true (some 1) ≤ groupMoment true none / 4 := by
  have he (x : ℝ) : B x * mult (some 0) x = B x := by
    by_cases hx : B x = 0
    · rw [hx,zero_mul]
    · change B x * (if 0 ≤ x then 1 else 0) = _
      rw [if_pos (supp x hx).1.le,mul_one]
  have hb : (∫ x, B x * x) ≤ (∫ x, B x) / 4 := by
    rw [← integral_div]
    apply integral_mono ((cB'.mul continuous_id).integrable_of_hasCompactSupport (HasCompactSupport.mul_right cpB)) ((cB'.integrable_of_hasCompactSupport cpB).div_const 4)
    intro x
    change B x * x ≤ B x / 4
    by_cases hx : B x = 0
    · simp [hx]
    · nlinarith [mul_le_mul_of_nonneg_left (supp x hx).2 (Bnn x)]
  have h1 (x : ℝ) : mult (some 1) x = x := rfl
  simp only [groupMoment,profile,if_true,show ∀ x, bump x * triangle x = B x from fun _ => rfl]
  simp_rw [he,h1]
  simp only [mult,Option.elim_none,mul_one]
  exact ⟨by linarith [hBt],True.intro,by linarith⟩
private lemma last3 {α : Type*} (a : α) (v : Fin 2 → α) : Matrix.vecCons a v (2:Fin 3) = v 1 := rfl

private lemma triangular_moment (n : ℕ) : kappa triangle n = 1/((n:ℝ)+1) - 1/((n:ℝ)+2) := by
  unfold kappa
  have he : EqOn (fun x : ℝ => x^n*triangle x) (fun x => x^n-x^(n+1)) (uIcc 0 1) := by
    intro x hx
    rw [Set.uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] at hx
    simp [triangle,abs_of_nonneg hx.1,max_eq_right (sub_nonneg.mpr hx.2),pow_succ]; ring
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    integral_pow,integral_pow]
  push_cast
  simp
  ring
private lemma matrixEq : Mlim triangle =
    !![(1/4:ℝ),1/6,1/12;1/6,1/6,1/12;1/12,1/12,1/18] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Mlim,triangular_moment,Matrix.vecMulVec_apply]

theorem solution :
    0 < groupMoment false none ∧ 0 < groupMoment true none ∧
    ((Mlim triangle)⁻¹ *ᵥ (fun i => groupMoment false (some i) -
      groupMoment false none * (groupMoment false (some i) + groupMoment true (some i)) /
        (groupMoment false none + groupMoment true none))) 0 < 0 := by
  obtain ⟨ha,ha0,ha1⟩ := Hval
  obtain ⟨hb,hb0,hb1⟩ := Bval
  refine ⟨ha,hb,?_⟩
  have hi : (Mlim triangle)⁻¹ = !![(12:ℝ),-12,0;-12,36,-36;0,-36,72] := by
    apply Matrix.inv_eq_left_inv
    rw [matrixEq]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_three,last3,Matrix.one_apply]
  rw [hi]
  norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_three,last3]
  rw [ha0,hb0,ha1]
  field_simp [show 0 < groupMoment false none + groupMoment true none by positivity]
  nlinarith [mul_le_mul_of_nonneg_left hb1 ha.le, mul_pos ha hb]
