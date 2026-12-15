-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P16.proposition11_nonconvex
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:09:12.938563+00:00
-- url     : https://prove2.me/submissions/38a10689-ba02-4577-a01e-9cc31a6f67ae

import Definitions.hex_61.hex_88.Def_QAlgorithms_Papers_Independent_Extend50_P16

noncomputable section

open QAlgorithms Filter
open QAlgorithms.Papers.Independent.Extend50.P16
open QAlgorithms.Papers.Independent.Dependency50.P32 (partialTranspose)
open QAlgorithms.Papers.Independent.Dependency50.P41 (maximallyEntangled)
open QAlgorithms.Papers.Independent.Information100.P80 (groupedPower)
open scoped Matrix ComplexConjugate ComplexOrder ENNReal

attribute [local instance] Classical.propDecidable Classical.decEq

abbrev Q := Fin 2 × Fin 2

def R1 {I : Type*} (v : I → ℂ) : Matrix I I ℂ := Matrix.vecMulVec v (star v)

lemma R1_psd {I : Type*} [Fintype I] (v : I → ℂ) : (R1 v).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star v

lemma psd_smul {I : Type*} [Fintype I] {M : Matrix I I ℂ} (h : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • M).PosSemidef := h.smul (by exact_mod_cast hc)

lemma s2inv : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2⁻¹ : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  simp

lemma convexityFirst_eq : convexityFirst = fun p q =>
    if p.1 = p.2 ∧ q.1 = q.2 then (1/2 : ℂ) else 0 := by
  ext p q
  simp only [convexityFirst, maximallyEntangled, finiteMaxEntangled, pureDensity]
  simp
  split_ifs <;> simp_all [map_inv₀, Complex.conj_ofReal, s2inv]

lemma logTwoReal_of_pos {x : ℝ} (hx : 0 < x) :
    logTwoReal x = ((Real.log x / Real.log 2 : ℝ) : EReal) := by
  unfold logTwoReal extendedLogTwo
  rw [ENNReal.log_ofReal_of_pos hx, div_eq_mul_inv, EReal.coe_mul]

lemma extLog_mono : Monotone extendedLogTwo := by
  intro a b h
  unfold extendedLogTwo
  exact mul_le_mul_of_nonneg_right (ENNReal.log_monotone h)
    (by exact_mod_cast (inv_nonneg.mpr (Real.log_nonneg (by norm_num))))

lemma logTwoReal_mono {x y : ℝ} (h : x ≤ y) : logTwoReal x ≤ logTwoReal y :=
  extLog_mono (ENNReal.ofReal_le_ofReal h)

lemma kappa_eq {A B : Type*} [Fintype A] [Fintype B] (rho S0 : BipMat A B) (c : ℝ)
    (h0 : KappaFeasible rho S0) (hc : S0.trace.re = c)
    (hlow : ∀ S, KappaFeasible rho S → c ≤ S.trace.re) :
    kappaEntanglement rho = logTwoReal c := by
  unfold kappaEntanglement
  apply le_antisymm
  · exact sInf_le ⟨S0, h0, by rw [hc]⟩
  · apply le_sInf
    rintro v ⟨S, hS, rfl⟩
    exact logTwoReal_mono (hlow S hS)

lemma quad_nonneg {I : Type*} [Fintype I] {M : Matrix I I ℂ} (h : M.PosSemidef) (v : I → ℂ) :
    0 ≤ (star v ⬝ᵥ (M *ᵥ v)).re := by
  have := h.dotProduct_mulVec_nonneg v
  exact (Complex.nonneg_iff.mp this).1

section
open scoped MatrixOrder
lemma traceNorm_eq {I : Type*} [Fintype I] [DecidableEq I] (X R : Matrix I I ℂ)
    (hR : R.PosSemidef) (h : R * R = Xᴴ * X) : traceNorm X = R.trace.re := by
  unfold traceNorm
  have h0 : 0 ≤ Xᴴ * X := Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self X)
  have hR0 : 0 ≤ R := Matrix.nonneg_iff_posSemidef.mpr hR
  rw [← cfcₙ_eq_cfc, ← CFC.sqrt_eq_real_sqrt _ h0, CFC.sqrt_unique h hR0]
end

def e (i : Q) : Q → ℂ := fun p => if p = i then 1 else 0
def wp : Q → ℂ := fun p => if p = (0,1) ∨ p = (1,0) then 1 else 0
def wm : Q → ℂ := fun p => if p = (0,1) then 1 else if p = (1,0) then -1 else 0

lemma tr_Q (S : Matrix Q Q ℂ) : S.trace.re =
    (S (0,0) (0,0)).re + (S (0,1) (0,1)).re + (S (1,0) (1,0)).re + (S (1,1) (1,1)).re := by
  simp [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]; ring

lemma first_low (S : BipMat (Fin 2) (Fin 2)) (hS : KappaFeasible convexityFirst S) :
    2 ≤ S.trace.re := by
  obtain ⟨_, h1, h2⟩ := hS
  unfold LoewnerLE at h1 h2
  have a1 := quad_nonneg h2 (e (0,0))
  have a2 := quad_nonneg h2 (e (1,1))
  have a3 := quad_nonneg h2 wp
  have a4 := quad_nonneg h1 wm
  rw [convexityFirst_eq] at a1 a2 a3 a4
  simp [e, wp, wm, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    partialTranspose] at a1 a2 a3 a4
  rw [tr_Q]
  norm_num at a1 a2 a3 a4
  linarith

lemma tr_Q' (S : Matrix Q Q ℂ) : S.trace =
    S (0,0) (0,0) + S (0,1) (0,1) + S (1,0) (1,0) + S (1,1) (1,1) := by
  simp [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]; ring

lemma avg_eq : convexityAverage = fun p q =>
    if p.1 = p.2 ∧ q.1 = q.2 then (if p = q then (1/2 : ℂ) else 1/4) else 0 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp only [convexityAverage, Matrix.smul_apply, Matrix.add_apply] <;>
    simp [convexityFirst_eq, convexitySecond] <;> norm_num

def S1 : BipMat (Fin 2) (Fin 2) := fun p q => if p = q then (1/2 : ℂ) else 0
def S3 : BipMat (Fin 2) (Fin 2) := fun p q => if p = q then (if p.1 = p.2 then (1/2 : ℂ) else 1/4) else 0



lemma S1_psd : S1.PosSemidef := by
  have : S1 = (1/2 : ℝ) • (R1 (e (0,0)) + R1 (e (0,1)) + R1 (e (1,0)) + R1 (e (1,1))) := by
    (ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.conjTranspose_apply] <;> simp [S1, S3, R1, e, wp, wm, Matrix.vecMulVec, partialTranspose, convexityFirst_eq, convexitySecond, avg_eq, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, map_ofNat] <;> norm_num)
  rw [this]
  exact ((((R1_psd _).add (R1_psd _)).add (R1_psd _)).add (R1_psd _)).smul (by norm_num)

lemma S3_psd : S3.PosSemidef := by
  have : S3 = (1/2 : ℝ) • (R1 (e (0,0)) + R1 (e (1,1))) + (1/4 : ℝ) • (R1 (e (0,1)) + R1 (e (1,0))) := by
    (ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.conjTranspose_apply] <;> simp [S1, S3, R1, e, wp, wm, Matrix.vecMulVec, partialTranspose, convexityFirst_eq, convexitySecond, avg_eq, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, map_ofNat] <;> norm_num)
  rw [this]
  exact (((R1_psd _).add (R1_psd _)).smul (by norm_num)).add
    (((R1_psd _).add (R1_psd _)).smul (by norm_num))

lemma second_psd : convexitySecond.PosSemidef := by
  have : convexitySecond = (1/2 : ℝ) • (R1 (e (0,0)) + R1 (e (1,1))) := by (ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.conjTranspose_apply] <;> simp [S1, S3, R1, e, wp, wm, Matrix.vecMulVec, partialTranspose, convexityFirst_eq, convexitySecond, avg_eq, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, map_ofNat] <;> norm_num)
  rw [this]
  exact ((R1_psd _).add (R1_psd _)).smul (by norm_num)

lemma first_psd : convexityFirst.PosSemidef := by
  have : convexityFirst = (1/2 : ℝ) • R1 (e (0,0) + e (1,1)) := by (ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.conjTranspose_apply] <;> simp [S1, S3, R1, e, wp, wm, Matrix.vecMulVec, partialTranspose, convexityFirst_eq, convexitySecond, avg_eq, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, map_ofNat] <;> norm_num)
  rw [this]
  exact (R1_psd _).smul (by norm_num)

lemma avg_psd : convexityAverage.PosSemidef := by
  have : convexityAverage = (1/4 : ℝ) • R1 (e (0,0) + e (1,1)) +
      (1/4 : ℝ) • (R1 (e (0,0)) + R1 (e (1,1))) := by (ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.conjTranspose_apply] <;> simp [S1, S3, R1, e, wp, wm, Matrix.vecMulVec, partialTranspose, convexityFirst_eq, convexitySecond, avg_eq, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, map_ofNat] <;> norm_num)
  rw [this]
  exact ((R1_psd _).smul (by norm_num)).add (((R1_psd _).add (R1_psd _)).smul (by norm_num))

lemma first_feas : KappaFeasible convexityFirst S1 := by
  refine ⟨S1_psd, ?_, ?_⟩
  · unfold LoewnerLE
    have : partialTranspose convexityFirst - -partialTranspose S1 =
        R1 (e (0,0)) + R1 (e (1,1)) + (1/2 : ℝ) • R1 wp := by (ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.conjTranspose_apply] <;> simp [S1, S3, R1, e, wp, wm, Matrix.vecMulVec, partialTranspose, convexityFirst_eq, convexitySecond, avg_eq, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, map_ofNat] <;> norm_num)
    rw [this]
    exact ((R1_psd _).add (R1_psd _)).add ((R1_psd _).smul (by norm_num))
  · unfold LoewnerLE
    have : partialTranspose S1 - partialTranspose convexityFirst = (1/2 : ℝ) • R1 wm := by
      (ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.conjTranspose_apply] <;> simp [S1, S3, R1, e, wp, wm, Matrix.vecMulVec, partialTranspose, convexityFirst_eq, convexitySecond, avg_eq, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, map_ofNat] <;> norm_num)
    rw [this]
    exact (R1_psd _).smul (by norm_num)

lemma second_feas : KappaFeasible convexitySecond convexitySecond := by
  refine ⟨second_psd, ?_, ?_⟩
  · unfold LoewnerLE
    have : partialTranspose convexitySecond - -partialTranspose convexitySecond =
        R1 (e (0,0)) + R1 (e (1,1)) := by (ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.conjTranspose_apply] <;> simp [S1, S3, R1, e, wp, wm, Matrix.vecMulVec, partialTranspose, convexityFirst_eq, convexitySecond, avg_eq, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, map_ofNat] <;> norm_num)
    rw [this]
    exact (R1_psd _).add (R1_psd _)
  · unfold LoewnerLE
    rw [sub_self]
    exact Matrix.PosSemidef.zero

lemma avg_feas : KappaFeasible convexityAverage S3 := by
  refine ⟨S3_psd, ?_, ?_⟩
  · unfold LoewnerLE
    have : partialTranspose convexityAverage - -partialTranspose S3 =
        R1 (e (0,0)) + R1 (e (1,1)) + (1/4 : ℝ) • R1 wp := by (ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.conjTranspose_apply] <;> simp [S1, S3, R1, e, wp, wm, Matrix.vecMulVec, partialTranspose, convexityFirst_eq, convexitySecond, avg_eq, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, map_ofNat] <;> norm_num)
    rw [this]
    exact ((R1_psd _).add (R1_psd _)).add ((R1_psd _).smul (by norm_num))
  · unfold LoewnerLE
    have : partialTranspose S3 - partialTranspose convexityAverage = (1/4 : ℝ) • R1 wm := by
      (ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.conjTranspose_apply] <;> simp [S1, S3, R1, e, wp, wm, Matrix.vecMulVec, partialTranspose, convexityFirst_eq, convexitySecond, avg_eq, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, map_ofNat] <;> norm_num)
    rw [this]
    exact (R1_psd _).smul (by norm_num)

lemma second_low (S : BipMat (Fin 2) (Fin 2)) (hS : KappaFeasible convexitySecond S) :
    1 ≤ S.trace.re := by
  obtain ⟨_, h1, h2⟩ := hS
  unfold LoewnerLE at h1 h2
  have a1 := quad_nonneg h2 (e (0,0))
  have a2 := quad_nonneg h2 (e (1,1))
  have a3 := quad_nonneg h2 (e (0,1))
  have a4 := quad_nonneg h2 (e (1,0))
  simp [e, convexitySecond, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    partialTranspose] at a1 a2 a3 a4
  rw [tr_Q]
  norm_num at a1 a2 a3 a4
  linarith

lemma avg_low (S : BipMat (Fin 2) (Fin 2)) (hS : KappaFeasible convexityAverage S) :
    3/2 ≤ S.trace.re := by
  obtain ⟨_, h1, h2⟩ := hS
  unfold LoewnerLE at h1 h2
  have a1 := quad_nonneg h2 (e (0,0))
  have a2 := quad_nonneg h2 (e (1,1))
  have a3 := quad_nonneg h2 wp
  have a4 := quad_nonneg h1 wm
  simp [e, wp, wm, avg_eq, dotProduct, Matrix.mulVec,
    Fintype.sum_prod_type, Fin.sum_univ_two, partialTranspose] at a1 a2 a3 a4
  rw [tr_Q]
  norm_num at a1 a2 a3 a4
  linarith

lemma kappa_first : kappaEntanglement convexityFirst = 1 := by
  rw [kappa_eq convexityFirst S1 2 first_feas (by rw [tr_Q']; simp [S1]; norm_num) first_low,
    logTwoReal_of_pos (by norm_num), div_self (by positivity)]
  rfl

lemma kappa_second : kappaEntanglement convexitySecond = 0 := by
  rw [kappa_eq convexitySecond convexitySecond 1 second_feas
    (by rw [tr_Q']; simp [convexitySecond]; norm_num) second_low,
    logTwoReal_of_pos (by norm_num)]
  simp

lemma kappa_avg : kappaEntanglement convexityAverage = logTwoReal (3/2) :=
  kappa_eq convexityAverage S3 (3/2) avg_feas (by rw [tr_Q']; simp [S3]; norm_num) avg_low

lemma ln_first : bipartiteLogNegativity convexityFirst = 1 := by
  unfold bipartiteLogNegativity
  convert_to logTwoReal S1.trace.re = _ using 2
  · convert traceNorm_eq (partialTranspose convexityFirst) S1 S1_psd (by (ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.conjTranspose_apply] <;> simp [S1, S3, R1, e, wp, wm, Matrix.vecMulVec, partialTranspose, convexityFirst_eq, convexitySecond, avg_eq, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, map_ofNat] <;> norm_num))
  rw [show S1.trace.re = 2 by rw [tr_Q']; simp [S1]; norm_num]
  rw [logTwoReal_of_pos (by norm_num), div_self (by positivity)]
  rfl

lemma ln_second : bipartiteLogNegativity convexitySecond = 0 := by
  unfold bipartiteLogNegativity
  convert_to logTwoReal convexitySecond.trace.re = _ using 2
  · convert traceNorm_eq (partialTranspose convexitySecond) convexitySecond second_psd (by (ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.conjTranspose_apply] <;> simp [S1, S3, R1, e, wp, wm, Matrix.vecMulVec, partialTranspose, convexityFirst_eq, convexitySecond, avg_eq, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, map_ofNat] <;> norm_num))
  rw [show convexitySecond.trace.re = 1 by rw [tr_Q']; simp [convexitySecond]; norm_num]
  rw [logTwoReal_of_pos (by norm_num)]
  simp

lemma ln_avg : bipartiteLogNegativity convexityAverage = logTwoReal (3/2) := by
  unfold bipartiteLogNegativity
  convert_to logTwoReal S3.trace.re = _ using 2
  · convert traceNorm_eq (partialTranspose convexityAverage) S3 S3_psd (by (ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.conjTranspose_apply] <;> simp [S1, S3, R1, e, wp, wm, Matrix.vecMulVec, partialTranspose, convexityFirst_eq, convexitySecond, avg_eq, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, map_ofNat] <;> norm_num))
  rw [show S3.trace.re = 3/2 by rw [tr_Q']; simp [S3]; norm_num]

lemma dens_first : IsDensityMatrix convexityFirst :=
  ⟨first_psd, by rw [tr_Q', convexityFirst_eq]; norm_num⟩
lemma dens_second : IsDensityMatrix convexitySecond :=
  ⟨second_psd, by rw [tr_Q']; simp [convexitySecond]; norm_num⟩
lemma dens_avg : IsDensityMatrix convexityAverage :=
  ⟨avg_psd, by rw [tr_Q', avg_eq]; norm_num⟩

lemma strict_ineq : (1 / 2 : EReal) * (1 + 0) < logTwoReal (3 / 2) := by
  rw [logTwoReal_of_pos (by norm_num)]
  have h : (1/2 : EReal) * (1 + 0) = ((1/2 : ℝ) : EReal) := by
    rw [add_zero, mul_one, EReal.coe_div]; rfl
  rw [h, EReal.coe_lt_coe_iff]
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ h2]
  have : Real.log 2 < 2 * Real.log (3/2) := by
    rw [← Real.log_rpow (by norm_num)]
    apply Real.log_lt_log (by norm_num)
    norm_num
  linarith

theorem solution :
    IsDensityMatrix convexityFirst ∧ IsDensityMatrix convexitySecond ∧
    IsDensityMatrix convexityAverage ∧
    kappaEntanglement convexityFirst = 1 ∧ bipartiteLogNegativity convexityFirst = 1 ∧
    kappaEntanglement convexitySecond = 0 ∧ bipartiteLogNegativity convexitySecond = 0 ∧
    kappaEntanglement convexityAverage = logTwoReal (3 / 2) ∧
    bipartiteLogNegativity convexityAverage = logTwoReal (3 / 2) ∧
    (1 / 2 : EReal) * (kappaEntanglement convexityFirst + kappaEntanglement convexitySecond) <
      kappaEntanglement convexityAverage := by
  refine ⟨dens_first, dens_second, dens_avg, kappa_first, ln_first, kappa_second, ln_second,
    kappa_avg, ln_avg, ?_⟩
  rw [kappa_first, kappa_second, kappa_avg]
  exact strict_ineq

end
