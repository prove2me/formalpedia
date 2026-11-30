-- Prove2me | solution 1 for QuarticGauss390.EigenBound.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:12:00.49709+00:00
-- url     : https://prove2.me/submissions/c152592d-4b26-41a7-9a57-0e15132417b5

import Mathlib
import Definitions.hex_e4.hex_8a.Def_QuarticGauss390_EigenBound_CAR
import Definitions.hex_63.hex_13.Def_QuarticGauss390_EigenBound_Moments
import Definitions.hex_96.hex_03.Def_QuarticGauss390_EigenBound_MatrixNorms
import Theorems.hex_f2.hex_1b.Thm_QuarticGauss390_EigenBound_lemma_4_2
import Theorems.hex_df.hex_d1.Thm_QuarticGauss390_EigenBound_eq_2_4
import Theorems.hex_9b.hex_01.Thm_QuarticGauss390_EigenBound_claim_2_3
import Theorems.hex_ce.hex_2d.Thm_QuarticGauss390_EigenBound_momentMatrix_eq_coefMatrix_quartic

open Matrix
open scoped ComplexOrder

namespace QG390L4x
open QuarticGauss390.EigenBound

lemma c_anti {n : ℕ} (C : CAR n) {i j : Fin (2 * n)} (h : i ≠ j) :
    C.c i * C.c j = -(C.c j * C.c i) := by
  have := C.anticomm i j
  rw [if_neg h] at this
  exact eq_neg_of_add_eq_zero_left this

lemma qOp_comm {n : ℕ} (C : CAR n) (p r : Pair n)
    (h1 : p.1.1 ≠ r.1.1) (h2 : p.1.1 ≠ r.1.2) (h3 : p.1.2 ≠ r.1.1) (h4 : p.1.2 ≠ r.1.2) :
    qOp C p * qOp C r = qOp C r * qOp C p := by
  unfold qOp
  simp only [smul_mul_smul_comm]
  congr 1
  set a := C.c p.1.1
  set b := C.c p.1.2
  set c := C.c r.1.1
  set d := C.c r.1.2
  have hbc : b * c = -(c * b) := c_anti C h3
  have hbd : b * d = -(d * b) := c_anti C h4
  have hac : a * c = -(c * a) := c_anti C h1
  have had : a * d = -(d * a) := c_anti C h2
  calc a * b * (c * d) = a * (b * c) * d := by noncomm_ring
    _ = -(a * c * (b * d)) := by rw [hbc]; noncomm_ring
    _ = -(a * c * -(d * b)) := by rw [hbd]
    _ = (a * c) * d * b := by noncomm_ring
    _ = -(c * a) * d * b := by rw [hac]
    _ = -(c * (a * d) * b) := by noncomm_ring
    _ = -(c * -(d * a) * b) := by rw [had]
    _ = c * d * (a * b) := by noncomm_ring

lemma coef_symm {n : ℕ} (hn : 2 ≤ n) (C : CAR n) (w : Finset (Fin (2 * n)) → ℝ) :
    (coefMatrix C (quartic C w)).IsSymm := by
  obtain ⟨h0, -, -, h3⟩ := claim_2_3 hn C w
  ext p r
  simp only [transpose_apply]
  by_cases hov : (p.1.1 = r.1.1 ∨ p.1.1 = r.1.2 ∨ p.1.2 = r.1.1 ∨ p.1.2 = r.1.2)
  · have hov' : (r.1.1 = p.1.1 ∨ r.1.1 = p.1.2 ∨ r.1.2 = p.1.1 ∨ r.1.2 = p.1.2) := by
      rcases hov with h | h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr (Or.inl h.symm))
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr (Or.inr h.symm))
    rw [h0 p r hov, h0 r p hov']
  · push Not at hov
    obtain ⟨h1, h2, h3', h4⟩ := hov
    have e1 := h3 p r
    have e2 := h3 r p
    rw [mul_assoc, qOp_comm C p r h1 h2 h3' h4, ← mul_assoc] at e1
    have := e1.symm.trans e2
    exact_mod_cast this.symm

lemma qOp_herm {n : ℕ} (C : CAR n) (s : Pair n) : (qOp C s)ᴴ = qOp C s := by
  unfold qOp
  rw [conjTranspose_smul, conjTranspose_mul, (C.herm _).eq, (C.herm _).eq,
    c_anti C (ne_of_lt s.2).symm]
  simp [Complex.conj_I]

lemma moment_symm_of {n : ℕ} (C : CAR n) (X : Op n) (hX : X.IsHermitian) :
    (momentMatrix C X).IsSymm := by
  ext p r
  simp only [momentMatrix, transpose_apply, of_apply]
  have : (X * qOp C r * qOp C p).trace = star ((X * qOp C p * qOp C r).trace) := by
    rw [← trace_conjTranspose]
    simp only [conjTranspose_mul, qOp_herm, hX.eq]
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  rw [this]
  simp

lemma symm_apply {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.IsSymm) (i j : ι) : A j i = A i j := by
  simpa using congrFun (congrFun hA i) j

lemma coefHam_herm {n : ℕ} (C : CAR n) (A : Matrix (Pair n) (Pair n) ℝ) (hA : A.IsSymm) :
    (coefHam C A).IsHermitian := by
  unfold IsHermitian coefHam
  simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_mul, qOp_herm,
    Complex.star_def, Complex.conj_ofReal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
  rw [symm_apply hA]

lemma quartic_herm {n : ℕ} (hn : 2 ≤ n) (C : CAR n) (w : Finset (Fin (2 * n)) → ℝ) :
    (quartic C w).IsHermitian := by
  obtain ⟨-, -, hH, -⟩ := claim_2_3 hn C w
  have h := coefHam_herm C _ (coef_symm hn C w)
  rw [hH] at h
  unfold IsHermitian at h ⊢
  rw [conjTranspose_smul] at h
  have h6 : star (6 : ℂ) = 6 := by simp
  rw [h6] at h
  exact smul_right_injective _ (by norm_num : (6 : ℂ) ≠ 0) h

lemma trace_vmv_mul {n : ℕ} (ψ : Vec n) (X : Op n) :
    (vecMulVec ψ (star ψ) * X).trace = star ψ ⬝ᵥ (X *ᵥ ψ) := by
  simp only [trace, diag, mul_apply, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

lemma expect_pureProj {n : ℕ} (ψ : Vec n) (X : Op n) :
    expect (pureProj ψ) X = star ψ ⬝ᵥ (X *ᵥ ψ) := trace_vmv_mul ψ X

lemma isDensity_pureProj {n : ℕ} (ψ : Vec n) (hψ : IsState ψ) : IsDensity (pureProj ψ) :=
  ⟨posSemidef_vecMulVec_self_star ψ, by rw [pureProj, trace_vecMulVec, dotProduct_comm]; exact hψ⟩

lemma dot_self_re {n : ℕ} (v : Vec n) : (star v ⬝ᵥ v).re = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Complex.re_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show star (v i) = (starRingEnd ℂ) (v i) from rfl, Complex.conj_mul']
  norm_cast

lemma abs_dot_le {n : ℕ} (R : Op n) (v : Vec n) :
    ‖star v ⬝ᵥ (R *ᵥ v)‖ ≤ opNorm R * (star v ⬝ᵥ v).re := by
  rw [dot_self_re]
  have h1 : star v ⬝ᵥ (R *ᵥ v) =
      inner ℂ (WithLp.toLp 2 v) (toEuclideanCLM (𝕜 := ℂ) R (WithLp.toLp 2 v)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, toEuclideanCLM_toLp, dotProduct_comm]
  rw [h1]
  calc _ ≤ ‖WithLp.toLp 2 v‖ * ‖toEuclideanCLM (𝕜 := ℂ) R (WithLp.toLp 2 v)‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖WithLp.toLp 2 v‖ * (opNorm R * ‖WithLp.toLp 2 v‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = opNorm R * ‖WithLp.toLp 2 v‖ ^ 2 := by ring

lemma abs_expect_re_le {n : ℕ} (ρ : Op n) (hρ : IsDensity ρ) (R : Op n) :
    |(expect ρ R).re| ≤ opNorm R := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hρ.1
  have htr : ∑ i, (star (v i) ⬝ᵥ v i).re = 1 := by
    have := hρ.2
    rw [hv, trace_sum] at this
    simp only [trace_vecMulVec] at this
    rw [← Complex.re_sum]
    have h' : ∑ i, star (v i) ⬝ᵥ v i = ∑ i, v i ⬝ᵥ star (v i) :=
      Finset.sum_congr rfl fun i _ => dotProduct_comm _ _
    rw [h', this, Complex.one_re]
  have he : expect ρ R = ∑ i, star (v i) ⬝ᵥ (R *ᵥ v i) := by
    rw [expect, hv, Finset.sum_mul, trace_sum]
    exact Finset.sum_congr rfl fun i _ => trace_vmv_mul _ _
  rw [he, Complex.re_sum]
  calc |∑ i, (star (v i) ⬝ᵥ (R *ᵥ v i)).re| ≤ ∑ i, |(star (v i) ⬝ᵥ (R *ᵥ v i)).re| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, opNorm R * (star (v i) ⬝ᵥ v i).re :=
        Finset.sum_le_sum fun i _ => (Complex.abs_re_le_norm _).trans (abs_dot_le R (v i))
    _ = opNorm R := by rw [← Finset.mul_sum, htr, mul_one]

lemma frob_sq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    frobNorm A ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  simp only [frobNorm]
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)

lemma trace_self_symm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (hA : A.IsSymm) :
    (A * A).trace = ∑ i, ∑ j, A i j ^ 2 := by
  simp only [trace, diag, mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [sq, symm_apply hA]

lemma energy_eq {n : ℕ} (hn : 2 ≤ n) (C : CAR n) (w : Finset (Fin (2 * n)) → ℝ)
    (ρ : Op n) (hρ : IsDensity ρ) :
    (expect ρ (quartic C w)).re = (coefMatrix C (quartic C w) * momentMatrix C ρ).trace / 6 := by
  have hsymm := coef_symm hn C w
  obtain ⟨-, h24, -⟩ := eq_2_4 hn C
  obtain ⟨-, -, hHC, -⟩ := claim_2_3 hn C w
  have h := h24 ρ hρ _ hsymm
  rw [hHC] at h
  have : expect ρ ((6 : ℂ) • quartic C w) = 6 * expect ρ (quartic C w) := by
    simp [expect, trace_smul]
  rw [this] at h
  have h' : expect ρ (quartic C w) =
      (((coefMatrix C (quartic C w) * momentMatrix C ρ).trace / 6 : ℝ) : ℂ) := by
    push_cast; rw [← h]; ring
  rw [h', Complex.ofReal_re]

end QG390L4x
open QuarticGauss390.EigenBound QG390L4x in
theorem solution {n : ℕ} (hn : 2 ≤ n) (C : CAR n) (ρ₁ ρ₂ : Op n)
    (h₁ : IsDensity ρ₁) (h₂ : IsDensity ρ₂)
    (hop : opNorm (momentMatrix C ρ₁ - momentMatrix C ρ₂) ≤ 2) :
    frobNorm (momentMatrix C ρ₁ - momentMatrix C ρ₂) ≤ 5 * Real.sqrt (6 * n) := by
  set D := momentMatrix C ρ₁ - momentMatrix C ρ₂ with hD
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  by_contra hcon
  push Not at hcon
  have hs6 : 0 < Real.sqrt 6 := by positivity
  have h6n : Real.sqrt (6 * n) = Real.sqrt 6 * Real.sqrt n := Real.sqrt_mul (by norm_num) _
  set Δ := frobNorm D / Real.sqrt 6 with hΔ
  have hΔgt : 5 * Real.sqrt n < Δ := by
    rw [hΔ, lt_div_iff₀ hs6]; rw [h6n] at hcon; linarith
  have hΔpos : 0 < Δ := lt_of_le_of_lt (by positivity) hΔgt
  have hfrob : frobNorm D = Real.sqrt 6 * Δ := by rw [hΔ]; field_simp
  have hDs : D.IsSymm := (moment_symm_of C ρ₁ h₁.1.1).sub (moment_symm_of C ρ₂ h₂.1.1)
  have htrDD : (D * D).trace = 6 * Δ ^ 2 := by
    rw [trace_self_symm D hDs, ← frob_sq, hfrob, mul_pow, Real.sq_sqrt (by norm_num)]
  set Y : Op n := ((Δ⁻¹ : ℝ) : ℂ) • (ρ₁ - ρ₂) with hY
  have hYh : Y.IsHermitian := by
    unfold IsHermitian
    rw [hY, conjTranspose_smul, conjTranspose_sub, h₁.1.1.eq, h₂.1.1.eq]
    simp [Complex.conj_ofReal]
  have htrY : Y.trace = 0 := by
    rw [hY, trace_smul, trace_sub, h₁.2, h₂.2]; simp
  have hMY := momentMatrix_eq_coefMatrix_quartic C Y hYh htrY
  set w : Finset (Fin (2 * n)) → ℝ := fun S => (Y * monomial C S).trace.re with hw
  have hMYD : momentMatrix C Y = Δ⁻¹ • D := by
    ext p r
    simp only [hD, momentMatrix, of_apply, Matrix.sub_apply, Matrix.smul_apply, hY, Matrix.smul_mul,
      Matrix.sub_mul, trace_smul, trace_sub, smul_eq_mul, Complex.re_ofReal_mul, Complex.sub_re]
  have hCmD : coefMatrix C (quartic C w) = Δ⁻¹ • D := hMY.symm.trans hMYD
  obtain ⟨-, htr2, -, -⟩ := claim_2_3 hn C w
  have hRh := quartic_herm hn C w
  set R := quartic C w with hRdef
  set Cm := coefMatrix C R with hCm
  have htrC : (Cm * Cm).trace = 6 := by
    rw [hCmD, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, htrDD, smul_eq_mul,
      smul_eq_mul]
    field_simp
  rw [htrC] at htr2
  have hsig : sigma n R ^ 2 = 1 := by linarith
  set t := (normTrace n (R * R)).re with ht
  have ht1 : t = 1 := by
    have hsq : sigma n R = Real.sqrt t := rfl
    by_cases hle : t ≤ 0
    · rw [hsq, Real.sqrt_eq_zero'.mpr hle] at hsig; norm_num at hsig
    · rw [hsq, Real.sq_sqrt (le_of_not_ge hle)] at hsig; exact hsig
  have him : (normTrace n (R * R)).im = 0 := by
    have hself : star ((R * R).trace) = (R * R).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, hRh.eq]
    have him0 : ((R * R).trace).im = 0 := by
      have := congrArg Complex.im hself
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    have h2 : ((2 : ℂ) ^ n)⁻¹ = (((2 : ℝ) ^ n)⁻¹ : ℝ) := by push_cast; rfl
    rw [normTrace, h2, Complex.im_ofReal_mul, him0, mul_zero]
  have hR1 : normTrace n (R * R) = 1 := Complex.ext (by rw [← ht, ht1]; simp) (by rw [him]; simp)
  have hCRop : opNorm Cm ≤ 1 / Real.sqrt n := by
    have hon : opNorm Cm = Δ⁻¹ * opNorm D := by
      unfold opNorm
      rw [show Cm = Δ⁻¹ • D from hCmD, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hΔpos)]
    rw [hon]
    calc Δ⁻¹ * opNorm D ≤ Δ⁻¹ * 2 := mul_le_mul_of_nonneg_left hop (inv_pos.2 hΔpos).le
      _ = 2 / Δ := by ring
      _ ≤ 1 / Real.sqrt n := by
        rw [div_le_div_iff₀ hΔpos hsn]; linarith
  have hRop := lemma_4_2 hn C w hR1 hCRop
  have e1 := energy_eq hn C w ρ₁ h₁
  have e2 := energy_eq hn C w ρ₂ h₂
  have hdiff : (expect ρ₁ R).re - (expect ρ₂ R).re = Δ := by
    rw [e1, e2, ← sub_div, ← trace_sub, ← Matrix.mul_sub]
    change (Cm * D).trace / 6 = Δ
    rw [show Cm = Δ⁻¹ • D from hCmD, Matrix.smul_mul, trace_smul, htrDD, smul_eq_mul]
    field_simp
  have a1 := abs_expect_re_le ρ₁ h₁ R
  have a2 := abs_expect_re_le ρ₂ h₂ R
  have := abs_le.mp a1
  have := abs_le.mp a2
  linarith
