-- Prove2me | solution 1 for GPhNGIDiffusion.OccupationCLT.dieker_gao_lyapunov
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:35:16.486175+00:00
-- url     : https://prove2.me/submissions/1a582bea-dea5-4784-80d6-6e2fa6b48ad3

import Mathlib
import Definitions.hex_9a.hex_ff.Def_GPhNGIDiffusion_OccupationCLT_Model
import Definitions.hex_a8.hex_6c.Def_GPhNGIDiffusion_OccupationCLT_Generator
import Theorems.hex_15.hex_31.Thm_GPhNGIDiffusion_OccupationCLT_dg_cqlf


open MeasureTheory Filter Topology Set

namespace GPhNGIDiffusion.OccupationCLT.DG

/-- `φ' = smoothTransition(z+1)`: `0` for `z ≤ −1`, `1` for `z ≥ 0`. -/
noncomputable def phiD (z : ℝ) : ℝ := Real.smoothTransition (z + 1)

/-- The `C²` smoothing `φ(z) = ∫₀^z φ'` of `z ↦ z⁺`. -/
noncomputable def phi (z : ℝ) : ℝ := ∫ u in (0 : ℝ)..z, phiD u

lemma phiD_contDiff {n : ℕ∞} : ContDiff ℝ n phiD :=
  Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)

lemma phiD_cont : Continuous phiD := (phiD_contDiff (n := 0)).continuous

lemma phiD_nonneg (z : ℝ) : 0 ≤ phiD z := Real.smoothTransition.nonneg _
lemma phiD_le_one (z : ℝ) : phiD z ≤ 1 := Real.smoothTransition.le_one _
lemma phiD_of_nonneg {z : ℝ} (h : 0 ≤ z) : phiD z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
lemma phiD_of_le {z : ℝ} (h : z ≤ -1) : phiD z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma phi_hasDerivAt (z : ℝ) : HasDerivAt phi (phiD z) z :=
  (phiD_cont.integral_hasStrictDerivAt 0 z).hasDerivAt

lemma deriv_phi : deriv phi = phiD := funext fun z => (phi_hasDerivAt z).deriv

lemma phiD_hasDerivAt (z : ℝ) : HasDerivAt phiD (deriv phiD z) z :=
  ((phiD_contDiff (n := 1)).differentiable (by norm_num) z).hasDerivAt

lemma deriv_phiD_cont : Continuous (deriv phiD) :=
  (phiD_contDiff (n := 1)).continuous_deriv (by norm_num)

lemma phi_contDiff : ContDiff ℝ 2 phi := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun v => (phi_hasDerivAt v).differentiableAt, by simp, ?_⟩
  rw [deriv_phi]; exact phiD_contDiff

lemma phi_of_nonneg {z : ℝ} (h : 0 ≤ z) : phi z = z := by
  unfold phi
  rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) (fun u hu => phiD_of_nonneg
    (le_trans (le_min le_rfl h) hu.1))]
  simp

lemma phi_nonpos {z : ℝ} (h : z ≤ 0) : phi z ≤ 0 := by
  unfold phi
  rw [intervalIntegral.integral_symm]
  have := intervalIntegral.integral_nonneg (μ := volume) h (fun u _ => phiD_nonneg u)
  linarith

lemma phi_ge {z : ℝ} (h : -1 ≤ z) : z ≤ phi z := by
  rcases le_or_gt 0 z with h0 | h0
  · rw [phi_of_nonneg h0]
  · unfold phi
    rw [intervalIntegral.integral_symm]
    have := intervalIntegral.integral_mono_on h0.le (phiD_cont.intervalIntegrable z 0)
      (continuous_const.intervalIntegrable (μ := volume) z 0) (fun u _ => phiD_le_one u)
    simp at this
    linarith

lemma phi_const {z : ℝ} (h : z ≤ -1) : phi z = phi (-1) := by
  have hadd : phi (-1) + ∫ u in (-1 : ℝ)..z, phiD u = phi z :=
    intervalIntegral.integral_add_adjacent_intervals (phiD_cont.intervalIntegrable _ _)
      (phiD_cont.intervalIntegrable _ _)
  have h0 : ∫ u in (-1 : ℝ)..z, phiD u = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun u hu => phiD_of_le
      (le_trans hu.2 (max_le le_rfl h)))]
    simp
  linarith

lemma phi_ge_neg_one (z : ℝ) : -1 ≤ phi z := by
  rcases le_or_gt (-1) z with h | h
  · exact le_trans h (phi_ge h)
  · rw [phi_const h.le]; exact phi_ge le_rfl

/-- `0 ≤ x⁺ − φ(x) ≤ 1`. -/
lemma phi_gap (z : ℝ) : 0 ≤ max z 0 - phi z ∧ max z 0 - phi z ≤ 1 := by
  rcases le_or_gt 0 z with h | h
  · rw [phi_of_nonneg h, max_eq_left h]; simp
  · rw [max_eq_right h.le]
    exact ⟨by linarith [phi_nonpos h.le], by linarith [phi_ge_neg_one z]⟩

lemma deriv_phiD_zero_of_lt {z : ℝ} (h : z < -1) : deriv phiD z = 0 := by
  have : phiD =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds h] with u hu using phiD_of_le (le_of_lt hu)
  rw [this.deriv_eq]; simp

lemma deriv_phiD_zero_of_gt {z : ℝ} (h : 0 < z) : deriv phiD z = 0 := by
  have : phiD =ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [Ioi_mem_nhds h] with u hu using phiD_of_nonneg (le_of_lt hu)
  rw [this.deriv_eq]; simp

/-- `|φ''| ≤ K`. -/
lemma deriv_phiD_bdd : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, |deriv phiD z| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    deriv_phiD_cont.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun z => ?_⟩
  by_cases h1 : z < -1
  · rw [deriv_phiD_zero_of_lt h1]; simp
  by_cases h2 : 0 < z
  · rw [deriv_phiD_zero_of_gt h2]; simp
  push Not at h1 h2
  have := hK z ⟨h1, h2⟩
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

lemma abs_phi_le (z : ℝ) : |phi z| ≤ max z 0 + 1 := by
  obtain ⟨h1, h2⟩ := phi_gap z
  rw [abs_le]; constructor <;> linarith [phi_ge_neg_one z, le_max_right z 0]

end GPhNGIDiffusion.OccupationCLT.DG


open Matrix

namespace GPhNGIDiffusion.OccupationCLT.DG

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ}

lemma abs_eDot_le' (x : E d) : |eDot x| ≤ d * ‖x‖ := by
  unfold eDot
  calc |∑ i, x i| ≤ ∑ i, |x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, ‖x‖ := by
        gcongr with i
        exact (Real.norm_eq_abs (x i)).symm ▸ PiLp.norm_apply_le x i
    _ = d * ‖x‖ := by simp

lemma eDot_add (x y : E d) : eDot (x + y) = eDot x + eDot y := by
  simp [eDot, Finset.sum_add_distrib]

lemma eDot_sub' (x y : E d) : eDot (x - y) = eDot x - eDot y := by
  simp [eDot, Finset.sum_sub_distrib]

lemma eDot_smul (c : ℝ) (x : E d) : eDot (c • x) = c * eDot x := by
  simp [eDot, Finset.mul_sum]

lemma eDot_pE (M : Model d) : eDot M.pE = 1 := by
  simpa [eDot, Model.pE] using M.p_sum

lemma mat_inner (A : Matrix (Fin d) (Fin d) ℝ) (x y : E d) :
    inner ℝ x (mat A y) = (WithLp.ofLp x) ⬝ᵥ (A *ᵥ WithLp.ofLp y) := by
  simp [mat, PiLp.inner_apply, dotProduct, Matrix.ofLp_toEuclideanCLM, mul_comm]

lemma mat_mul (A B : Matrix (Fin d) (Fin d) ℝ) (x : E d) :
    mat (A * B) x = mat A (mat B x) := by
  simp only [mat, map_mul]; rfl

lemma mat_one (x : E d) : mat (1 : Matrix (Fin d) (Fin d) ℝ) x = x := by
  simp only [mat, map_one]; rfl

lemma mat_transpose_inner (A : Matrix (Fin d) (Fin d) ℝ) (x y : E d) :
    inner ℝ x (mat Aᵀ y) = inner ℝ (mat A x) y := by
  rw [mat_inner, real_inner_comm, mat_inner, dotProduct_mulVec, vecMul_transpose,
    dotProduct_comm]

lemma posDef_pos {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {z : E d} (hz : z ≠ 0) :
    0 < inner ℝ z (mat S z) := by
  rw [mat_inner]
  have hz' : WithLp.ofLp z ≠ 0 := by
    intro h; apply hz; ext i; simpa using congrFun h i
  simpa using hS.dotProduct_mulVec_pos hz'

lemma posSemidef_nonneg {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (z : E d) :
    0 ≤ inner ℝ z (mat S z) := by
  rw [mat_inner]
  simpa using hS.dotProduct_mulVec_nonneg (WithLp.ofLp z)

/-- A continuous, `2`-homogeneous function positive off the origin is bounded below by
`c‖z‖²`. -/
lemma coercive_of_pos (f : E d → ℝ) (hf : Continuous f)
    (hhom : ∀ (t : ℝ) (z : E d), f (t • z) = t ^ 2 * f z)
    (hpos : ∀ z, z ≠ 0 → 0 < f z) : ∃ c, 0 < c ∧ ∀ z, c * ‖z‖ ^ 2 ≤ f z := by
  have hf0 : f 0 = 0 := by
    have := hhom 0 0; simpa using this
  by_cases hne : (Metric.sphere (0 : E d) 1).Nonempty
  · obtain ⟨z0, hz0, hmin⟩ :=
      (isCompact_sphere (0 : E d) 1).exists_isMinOn hne hf.continuousOn
    have hz0ne : z0 ≠ 0 := by
      intro h; rw [h] at hz0; simp at hz0
    refine ⟨f z0, hpos z0 hz0ne, fun z => ?_⟩
    by_cases hz : z = 0
    · subst hz; simp [hf0]
    · have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
      have hu : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : E d) 1 := by
        simp [norm_smul, hn.ne']
      have h1 := hmin hu
      simp only [Set.mem_ofPred_eq] at h1
      rw [hhom] at h1
      have h2 : f z0 * ‖z‖ ^ 2 ≤ ‖z‖⁻¹ ^ 2 * f z * ‖z‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h3 : ‖z‖⁻¹ ^ 2 * f z * ‖z‖ ^ 2 = f z := by field_simp
      linarith
  · refine ⟨1, one_pos, fun z => ?_⟩
    have hz : z = 0 := by
      by_contra hz
      apply hne
      refine ⟨‖z‖⁻¹ • z, ?_⟩
      have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
      simp [norm_smul, hn.ne']
    subst hz; simp [hf0]

lemma quad_coercive (A : E d →L[ℝ] E d) (hpos : ∀ z, z ≠ 0 → 0 < inner ℝ z (A z)) :
    ∃ c, 0 < c ∧ ∀ z, c * ‖z‖ ^ 2 ≤ inner ℝ z (A z) := by
  refine coercive_of_pos (fun z => inner ℝ z (A z)) ?_ ?_ hpos
  · exact continuous_id.inner A.continuous
  · intro t z
    simp only [map_smul, inner_smul_left, inner_smul_right]
    simp; ring

/-- The matrix `(I − p e') R` acts as `z ↦ Rz − (e'Rz) p`. -/
lemma mat_N (M : Model d) (z : E d) :
    mat ((1 - vecMulVec M.p (fun _ => (1 : ℝ))) * M.R) z =
      mat M.R z - eDot (mat M.R z) • M.pE := by
  rw [mat_mul]
  set v := mat M.R z
  ext i
  simp [mat, Matrix.ofLp_toEuclideanCLM, mulVec, dotProduct, vecMulVec, eDot,
    Model.pE, mul_comm, Finset.mul_sum]

lemma R_isUnit_det (M : Model d) : IsUnit M.R.det := by
  unfold Model.R
  rw [det_mul, det_diagonal]
  refine IsUnit.mul ?_ ?_
  · have h := (Matrix.isUnit_iff_isUnit_det _).1 M.P_inv
    have e : ((1 : Matrix (Fin d) (Fin d) ℝ) - M.Pᵀ) = (1 - M.P)ᵀ := by
      rw [transpose_sub, transpose_one]
    rw [e, det_transpose]; exact h
  · exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 fun i _ => (M.v_pos i).ne')

lemma R_right_inv (M : Model d) (z : E d) : mat M.R (mat M.R⁻¹ z) = z := by
  rw [← mat_mul, mul_nonsing_inv _ (R_isUnit_det M), mat_one]

lemma R_left_inv (M : Model d) (z : E d) : mat M.R⁻¹ (mat M.R z) = z := by
  rw [← mat_mul, nonsing_inv_mul _ (R_isUnit_det M), mat_one]

lemma eDot_u (M : Model d) : eDot (mat M.R⁻¹ M.pE) = 1 := by
  have h := M.mean_one
  simpa [eDot, mat, Matrix.ofLp_toEuclideanCLM, Model.pE, Model.R] using h

noncomputable def eDotCLM' : E d →L[ℝ] ℝ := ∑ i : Fin d, EuclideanSpace.proj i

lemma eDotCLM'_apply (x : E d) : eDotCLM' x = eDot x := by
  simp [eDotCLM', eDot]

lemma S0_eq (M : Model d) (Qm : Matrix (Fin d) (Fin d) ℝ)
    (hsym : ∀ a b, inner ℝ (mat Qm a) b = inner ℝ a (mat Qm b)) (z : E d) :
    inner ℝ z (mat (Qm * M.R + M.Rᵀ * Qm) z) = 2 * inner ℝ (mat Qm z) (mat M.R z) := by
  rw [show mat (Qm * M.R + M.Rᵀ * Qm) z = mat (Qm * M.R) z + mat (M.Rᵀ * Qm) z by
    simp [mat, map_add], inner_add_right, mat_mul Qm, mat_mul M.Rᵀ, mat_transpose_inner,
    ← hsym, real_inner_comm (mat M.R z)]
  ring

lemma S1_eq (M : Model d) (Qm : Matrix (Fin d) (Fin d) ℝ)
    (hsym : ∀ a b, inner ℝ (mat Qm a) b = inner ℝ a (mat Qm b)) (z : E d) :
    inner ℝ z (mat (Qm * ((1 - vecMulVec M.p (fun _ => (1 : ℝ))) * M.R) +
        ((1 - vecMulVec M.p (fun _ => (1 : ℝ))) * M.R)ᵀ * Qm) z) =
      2 * inner ℝ (mat Qm z) (mat ((1 - vecMulVec M.p (fun _ => (1 : ℝ))) * M.R) z) := by
  set Nm := (1 - vecMulVec M.p (fun _ => (1 : ℝ))) * M.R
  rw [show mat (Qm * Nm + Nmᵀ * Qm) z = mat (Qm * Nm) z + mat (Nmᵀ * Qm) z by
    simp [mat, map_add], inner_add_right, mat_mul Qm, mat_mul Nmᵀ, mat_transpose_inner,
    ← hsym, real_inner_comm (mat Nm z)]
  ring

lemma final_arith (c w2 r2 u2 e2 K s A Nw : ℝ) (hc : 0 < c) (hw2 : 0 ≤ w2) (hu2 : 0 ≤ u2)
    (he2 : 0 ≤ e2) (hK : 1 ≤ K) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hA : c * w2 ≤ A)
    (hN : c * r2 ≤ Nw) (hwr : w2 ≤ 2 * K ^ 2 * r2 + 2 * u2 * e2) (hcase : s = 0 ∨ e2 ≤ 1) :
    c / (2 * K ^ 2) * w2 - c * u2 ≤ (1 - s) * A + s * Nw := by
  have hK2 : 0 < 2 * K ^ 2 := by positivity
  have hKs : 1 ≤ K ^ 2 := by nlinarith
  set m := c / (2 * K ^ 2) with hm
  have hmc : m ≤ c := by
    rw [hm, div_le_iff₀ hK2]; nlinarith
  have hm0 : 0 ≤ m := by positivity
  have hr : m * w2 - c * u2 * e2 ≤ c * r2 := by
    have : m * w2 ≤ m * (2 * K ^ 2 * r2 + 2 * u2 * e2) := mul_le_mul_of_nonneg_left hwr hm0
    have e1 : m * (2 * K ^ 2 * r2 + 2 * u2 * e2) = c * r2 + c * u2 * e2 / K ^ 2 := by
      rw [hm]; field_simp
    have e3 : c * u2 * e2 / K ^ 2 ≤ c * u2 * e2 := by
      rw [div_le_iff₀ (by positivity)]
      have : 0 ≤ c * u2 * e2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hKs this]
    linarith
  have h1 : (1 - s) * (c * w2) ≤ (1 - s) * A := mul_le_mul_of_nonneg_left hA (by linarith)
  have h2 : s * (m * w2 - c * u2 * e2) ≤ s * Nw :=
    mul_le_mul_of_nonneg_left (hr.trans hN) hs0
  have h3 : (1 - s) * (m * w2) ≤ (1 - s) * (c * w2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmc hw2) (by linarith)
  have h4 : s * (c * u2 * e2) ≤ c * u2 := by
    rcases hcase with h | h
    · subst h; simp; positivity
    · have : s * e2 ≤ 1 := by nlinarith
      have : 0 ≤ c * u2 := by positivity
      nlinarith
  nlinarith

/-- Abstract form of the linear-algebra core: `Q` symmetric, `QR + R'Q > 0`,
`Q(I−pe')R + R'(I−ep')Q ≥ 0`, `R` invertible, `e'R⁻¹p = 1`. -/
lemma la_abstract (Q R Rinv : E d →L[ℝ] E d) (pE : E d) (c0 : ℝ) (hc0p : 0 < c0)
    (hR1 : ∀ z, R (Rinv z) = z) (hR2 : ∀ z, Rinv (R z) = z)
    (heu : eDot (Rinv pE) = 1) (hep : eDot pE = 1)
    (hc0 : ∀ z, c0 * ‖z‖ ^ 2 ≤ inner ℝ (Q z) (R z))
    (hN0 : ∀ z, 0 ≤ inner ℝ (Q z) (R z - eDot (R z) • pE)) :
    ∃ m B : ℝ, 0 < m ∧ 0 ≤ B ∧
      ∀ (w : E d) (s : ℝ), 0 ≤ s → s ≤ 1 → (s = 0 ∨ |eDot w| ≤ 1) →
        m * ‖w‖ ^ 2 - B ≤ inner ℝ (Q w) (R w - (s * eDot (R w)) • pE) := by
  set u := Rinv pE with hu
  have hRu : R u = pE := hR1 _
  -- N as a CLM
  set N : E d →L[ℝ] E d := R - ((eDotCLM' (d := d)).comp R).smulRight pE with hN
  have hNf : ∀ z, N z = R z - eDot (R z) • pE := by
    intro z; simp [hN, eDotCLM'_apply]
  have hNu : N u = 0 := by rw [hNf, hRu, hep, one_smul, sub_self]
  have horth : ∀ h, inner ℝ (Q u) (N h) = 0 := by
    intro h
    set a := inner ℝ (Q u) (N h)
    set b := inner ℝ (Q h) (N h)
    have key : ∀ t : ℝ, 0 ≤ t * a + t ^ 2 * b := by
      intro t
      have := hN0 (u + t • h)
      rw [← hNf] at this
      simp only [map_add, map_smul, hNu, zero_add, inner_add_left, inner_smul_left,
        inner_smul_right] at this
      simp only [RCLike.conj_to_real] at this
      have e : t * inner ℝ (Q u) (N h) + t * (t * inner ℝ (Q h) (N h)) = t * a + t ^ 2 * b := by
        ring
      linarith
    have hb1 : 0 < |b| + 1 := by positivity
    have := key (-a / (|b| + 1))
    have hbb : b ≤ |b| := le_abs_self b
    have e2 : -a / (|b| + 1) * a + (-a / (|b| + 1)) ^ 2 * b =
        a ^ 2 * (b - |b| - 1) / (|b| + 1) ^ 2 := by field_simp; ring
    rw [e2] at this
    have h3 : 0 ≤ a ^ 2 * (b - |b| - 1) := by
      have := mul_nonneg this (sq_nonneg (|b| + 1))
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    nlinarith [sq_nonneg a]
  set K := 1 + d * ‖u‖ with hK
  have hK1 : 1 ≤ K := by
    have : 0 ≤ (d : ℝ) * ‖u‖ := by positivity
    linarith
  refine ⟨c0 / (2 * K ^ 2), c0 * ‖u‖ ^ 2, by positivity, by positivity, ?_⟩
  intro w s hs0 hs1 hcase
  set t := eDot (R w)
  set r := Rinv (N w)
  have hRr : R r = N w := hR1 _
  have hw : w = r + t • u := by
    have : R w = N w + t • pE := by rw [hNf]; abel
    have h2 := congrArg Rinv this
    rw [hR2, map_add, map_smul] at h2
    exact h2
  have hQN : c0 * ‖r‖ ^ 2 ≤ inner ℝ (Q w) (N w) := by
    have e : inner ℝ (Q w) (N w) = inner ℝ (Q r) (R r) := by
      have hQw : Q w = Q r + t • Q u := by
        conv_lhs => rw [hw]
        rw [map_add, map_smul]
      rw [hQw, inner_add_left, inner_smul_left, horth, hRr]; simp
    rw [e]; exact hc0 r
  have hew : eDot w = eDot r + t := by
    conv_lhs => rw [hw]
    rw [eDot_add, eDot_smul, heu, mul_one]
  have hwn : ‖w‖ ≤ K * ‖r‖ + ‖u‖ * |eDot w| := by
    have h1 : ‖w‖ ≤ ‖r‖ + |t| * ‖u‖ := by
      conv_lhs => rw [hw]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
    have h2 : |t| ≤ |eDot w| + d * ‖r‖ := by
      have : t = eDot w - eDot r := by linarith
      rw [this]
      exact (abs_sub _ _).trans (by linarith [abs_eDot_le' r])
    have h3 : |t| * ‖u‖ ≤ (|eDot w| + d * ‖r‖) * ‖u‖ :=
      mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    rw [hK]; nlinarith [norm_nonneg u, norm_nonneg r]
  have hw2 : ‖w‖ ^ 2 ≤ 2 * K ^ 2 * ‖r‖ ^ 2 + 2 * ‖u‖ ^ 2 * (eDot w) ^ 2 := by
    have h0 : 0 ≤ ‖w‖ := norm_nonneg _
    have := pow_le_pow_left₀ h0 hwn 2
    nlinarith [sq_nonneg (K * ‖r‖ - ‖u‖ * |eDot w|), sq_abs (eDot w)]
  have htarget : inner ℝ (Q w) (R w - (s * t) • pE) =
      (1 - s) * inner ℝ (Q w) (R w) + s * inner ℝ (Q w) (N w) := by
    rw [hNf, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right]; ring
  rw [htarget]
  refine final_arith c0 (‖w‖ ^ 2) (‖r‖ ^ 2) (‖u‖ ^ 2) ((eDot w) ^ 2) K s _ _ hc0p
    (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) hK1 hs0 hs1 (hc0 w) hQN hw2 ?_
  rcases hcase with h | h
  · exact Or.inl h
  · right; nlinarith [abs_nonneg (eDot w), sq_abs (eDot w)]

/-- Linear-algebra core of Dieker–Gao, Proposition 4. -/
theorem la_core (M : Model d) (Qm : Matrix (Fin d) (Fin d) ℝ) (hQ : Qm.PosDef)
    (hS0 : (Qm * M.R + M.Rᵀ * Qm).PosDef)
    (hS1 : (Qm * ((1 - vecMulVec M.p (fun _ => (1 : ℝ))) * M.R) +
        ((1 - vecMulVec M.p (fun _ => (1 : ℝ))) * M.R)ᵀ * Qm).PosSemidef) :
    ∃ lam m B : ℝ, 0 < lam ∧ 0 < m ∧ 0 ≤ B ∧
      (∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ z (mat Qm z)) ∧
      (∀ a b, inner ℝ (mat Qm a) b = inner ℝ a (mat Qm b)) ∧
      ∀ (w : E d) (s : ℝ), 0 ≤ s → s ≤ 1 → (s = 0 ∨ |eDot w| ≤ 1) →
        m * ‖w‖ ^ 2 - B ≤
          inner ℝ (mat Qm w) (mat M.R w - (s * eDot (mat M.R w)) • M.pE) := by
  have hQt : Qmᵀ = Qm := by
    have := hQ.1.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hsym : ∀ a b, inner ℝ (mat Qm a) b = inner ℝ a (mat Qm b) := by
    intro a b
    rw [← mat_transpose_inner, hQt]
  have hS0e := S0_eq M Qm hsym
  have hS1e := S1_eq M Qm hsym
  obtain ⟨lam, hlam, hlamb⟩ := quad_coercive (mat Qm) (fun z hz => posDef_pos hQ hz)
  obtain ⟨c2, hc2, hc2b⟩ := quad_coercive (mat (Qm * M.R + M.Rᵀ * Qm))
    (fun z hz => posDef_pos hS0 hz)
  have hc0 : ∀ z, c2 / 2 * ‖z‖ ^ 2 ≤ inner ℝ (mat Qm z) (mat M.R z) := by
    intro z; have := hc2b z; rw [hS0e] at this; linarith
  have hN0 : ∀ z, 0 ≤ inner ℝ (mat Qm z) (mat M.R z - eDot (mat M.R z) • M.pE) := by
    intro z; have := posSemidef_nonneg hS1 z; rw [hS1e, mat_N] at this; linarith
  obtain ⟨m, B, hm, hB, hmain⟩ := la_abstract (mat Qm) (mat M.R) (mat M.R⁻¹) M.pE (c2 / 2)
    (by positivity) (R_right_inv M) (R_left_inv M) (eDot_u M) (eDot_pE M) hc0 hN0
  exact ⟨lam, m, B, hlam, hm, hB, hlamb, hsym, hmain⟩

end GPhNGIDiffusion.OccupationCLT.DG


open Matrix

namespace GPhNGIDiffusion.OccupationCLT.DG

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ}

/-- `w(y) = y − φ(e'y) p`. -/
noncomputable def wmap (pE : E d) (y : E d) : E d := y - phi (eDot y) • pE

/-- The Dieker–Gao Lyapunov function `V(y) = (e'y)² + κ w(y)'Q w(y) + sh`. -/
noncomputable def Vfun (Q : E d →L[ℝ] E d) (pE : E d) (κ sh : ℝ) (y : E d) : ℝ :=
  eDot y ^ 2 + κ * inner ℝ (wmap pE y) (Q (wmap pE y)) + sh

/-- Derivative of `w`: `h ↦ h − φ'(e'y)(e'h) p`. -/
noncomputable def Dw (pE : E d) (y : E d) : E d →L[ℝ] E d :=
  ContinuousLinearMap.id ℝ (E d) - (phiD (eDot y) • (eDotCLM' (d := d))).smulRight pE

lemma Dw_apply (pE y h : E d) : Dw pE y h = h - (phiD (eDot y) * eDot h) • pE := by
  simp [Dw, eDotCLM'_apply]

lemma eDotCLM'_coe : (⇑(eDotCLM' (d := d))) = fun z => eDot z := funext eDotCLM'_apply

lemma eDot_hasFDerivAt (y : E d) : HasFDerivAt (fun z : E d => eDot z) (eDotCLM' (d := d)) y := by
  have := (eDotCLM' (d := d)).hasFDerivAt (x := y)
  rwa [eDotCLM'_coe] at this

lemma phi_eDot_hasFDerivAt (y : E d) :
    HasFDerivAt (fun z : E d => phi (eDot z)) (phiD (eDot y) • (eDotCLM' (d := d))) y :=
  (phi_hasDerivAt (eDot y)).comp_hasFDerivAt y (eDot_hasFDerivAt y)

lemma phiD_eDot_hasFDerivAt (y : E d) :
    HasFDerivAt (fun z : E d => phiD (eDot z)) (deriv phiD (eDot y) • (eDotCLM' (d := d))) y :=
  (phiD_hasDerivAt (eDot y)).comp_hasFDerivAt y (eDot_hasFDerivAt y)

lemma wmap_hasFDerivAt (pE y : E d) : HasFDerivAt (wmap pE) (Dw pE y) y :=
  (hasFDerivAt_id y).sub ((phi_eDot_hasFDerivAt y).smul_const pE)

/-- The gradient of `V`. -/
noncomputable def Gfun (Q : E d →L[ℝ] E d) (pE : E d) (κ : ℝ) (y : E d) : E d →L[ℝ] ℝ :=
  (2 * eDot y - 2 * κ * (phiD (eDot y) * inner ℝ pE (Q (wmap pE y)))) • (eDotCLM' (d := d)) +
    (2 * κ) • innerSL ℝ (Q (wmap pE y))

lemma Gfun_apply (Q : E d →L[ℝ] E d) (pE : E d) (κ : ℝ) (y h : E d) :
    Gfun Q pE κ y h = (2 * eDot y - 2 * κ * (phiD (eDot y) * inner ℝ pE (Q (wmap pE y)))) *
      eDot h + 2 * κ * inner ℝ (Q (wmap pE y)) h := by
  simp [Gfun, eDotCLM'_apply, innerSL_apply_apply]

lemma V_hasFDerivAt (Q : E d →L[ℝ] E d) (hsym : ∀ a b, inner ℝ (Q a) b = inner ℝ a (Q b))
    (pE : E d) (κ sh : ℝ) (y : E d) :
    HasFDerivAt (Vfun Q pE κ sh) (Gfun Q pE κ y) y := by
  have hx := (eDot_hasFDerivAt y).mul (eDot_hasFDerivAt y)
  have hw := wmap_hasFDerivAt pE y
  have hQw : HasFDerivAt (fun z => Q (wmap pE z)) (Q.comp (Dw pE y)) y :=
    Q.hasFDerivAt.comp y hw
  have hin := hw.inner ℝ hQw
  have h0 := (hx.add (hin.const_mul κ)).add_const sh
  have h := HasFDerivAt.congr_of_eventuallyEq (f₁ := Vfun Q pE κ sh) h0
    (Filter.Eventually.of_forall fun z => by simp [Vfun, sq])
  refine h.congr_fderiv (ContinuousLinearMap.ext fun c => ?_)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    eDotCLM'_apply, Gfun_apply]
  rw [Dw_apply, ← hsym, real_inner_comm (Q (wmap pE y)) (c - _), inner_sub_right,
    inner_smul_right, real_inner_comm pE (Q (wmap pE y))]
  ring

lemma fderiv_V (Q : E d →L[ℝ] E d) (hsym : ∀ a b, inner ℝ (Q a) b = inner ℝ a (Q b))
    (pE : E d) (κ sh : ℝ) : fderiv ℝ (Vfun Q pE κ sh) = Gfun Q pE κ :=
  funext fun y => (V_hasFDerivAt Q hsym pE κ sh y).fderiv

lemma hess_apply (Q : E d →L[ℝ] E d) (hsym : ∀ a b, inner ℝ (Q a) b = inner ℝ a (Q b))
    (pE : E d) (κ sh : ℝ) (y c : E d) :
    fderiv ℝ (fderiv ℝ (Vfun Q pE κ sh)) y c c =
      2 * eDot c * eDot c - 2 * κ * (deriv phiD (eDot y) * eDot c *
        inner ℝ pE (Q (wmap pE y)) + phiD (eDot y) * inner ℝ pE (Q (Dw pE y c))) * eDot c +
      2 * κ * inner ℝ (Q (Dw pE y c)) c := by
  rw [fderiv_V Q hsym pE κ sh]
  have hw := wmap_hasFDerivAt pE y
  have hQw : HasFDerivAt (fun z => Q (wmap pE z)) (Q.comp (Dw pE y)) y :=
    Q.hasFDerivAt.comp y hw
  have hpQw : HasFDerivAt (fun z => inner ℝ pE (Q (wmap pE z)))
      ((innerSL ℝ pE).comp (Q.comp (Dw pE y))) y :=
    (innerSL ℝ pE).hasFDerivAt.comp y hQw
  have hprod := (phiD_eDot_hasFDerivAt y).mul hpQw
  have ha := ((eDot_hasFDerivAt y).const_mul 2).sub (hprod.const_mul (2 * κ))
  have h1 := ha.smul_const (eDotCLM' (d := d))
  have h2 : HasFDerivAt (fun z => (2 * κ) • innerSL ℝ (Q (wmap pE z)))
      ((2 * κ) • ((innerSL ℝ).comp Q).comp (Dw pE y)) y :=
    ((((innerSL ℝ).comp Q).hasFDerivAt).comp y hw).const_smul (2 * κ)
  have h0 := h1.add h2
  have h := HasFDerivAt.congr_of_eventuallyEq (f₁ := Gfun Q pE κ) h0
    (Filter.Eventually.of_forall fun z => by simp [Gfun])
  rw [h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, eDotCLM'_apply, Pi.mul_apply]
  ring

/-- Expansion of the second-order part of the generator over the columns of `σ`. -/
lemma hess_sum (B : E d →L[ℝ] E d →L[ℝ] ℝ) (σ : Matrix (Fin d) (Fin d) ℝ) :
    ∑ i, ∑ i', ∑ j, B (EuclideanSpace.single i 1) (EuclideanSpace.single i' 1) * σ i j * σ i' j =
      ∑ j, B (WithLp.toLp 2 (fun i => σ i j)) (WithLp.toLp 2 (fun i => σ i j)) := by
  have hc : ∀ j, (WithLp.toLp 2 (fun i => σ i j) : E d) =
      ∑ i, σ i j • EuclideanSpace.single i (1 : ℝ) := by
    intro j; ext k
    simp [Pi.single_apply]
  have hB : ∀ j, B (WithLp.toLp 2 (fun i => σ i j)) (WithLp.toLp 2 (fun i => σ i j)) =
      ∑ i, ∑ i', B (EuclideanSpace.single i 1) (EuclideanSpace.single i' 1) * σ i j * σ i' j := by
    intro j
    rw [hc j]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    ring
  simp_rw [hB]
  calc ∑ i, ∑ i', ∑ j, B (EuclideanSpace.single i 1) (EuclideanSpace.single i' 1) * σ i j * σ i' j
      = ∑ i, ∑ j, ∑ i', B (EuclideanSpace.single i 1) (EuclideanSpace.single i' 1) *
          σ i j * σ i' j := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

lemma col_norm_sq (σ : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    ‖(WithLp.toLp 2 (fun i => σ i j) : E d)‖ ^ 2 = ∑ i, σ i j ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp

/-- Generator bound from a quadratic-form bound on the Hessian. -/
lemma gen_le_of_hess (M : Model d) (V : E d → ℝ) (y : E d) (Hb : ℝ)
    (hH : ∀ c, fderiv ℝ (fderiv ℝ V) y c c ≤ Hb * ‖c‖ ^ 2) :
    M.gen V y ≤ fderiv ℝ V y (M.g y) + (1 / 2) * (Hb * ∑ j, ∑ i, M.σ i j ^ 2) := by
  unfold Model.gen
  rw [hess_sum]
  have : ∑ j, fderiv ℝ (fderiv ℝ V) y (WithLp.toLp 2 (fun i => M.σ i j))
      (WithLp.toLp 2 (fun i => M.σ i j)) ≤ Hb * ∑ j, ∑ i, M.σ i j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← col_norm_sq]; exact hH _
  linarith

end GPhNGIDiffusion.OccupationCLT.DG


open Matrix

namespace GPhNGIDiffusion.OccupationCLT.DG

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ}

lemma y_eq (pE y : E d) : y = wmap pE y + phi (eDot y) • pE := by
  simp [wmap]

lemma eDot_neg' (x : E d) : eDot (-x) = -eDot x := by
  simp [eDot, Finset.sum_neg_distrib]

lemma eDot_wmap (M : Model d) (y : E d) : eDot (wmap M.pE y) = eDot y - phi (eDot y) := by
  rw [wmap, eDot_sub', eDot_smul, eDot_pE, mul_one]

lemma mat_Ra (M : Model d) (v : E d) :
    mat (M.R - M.α • (1 : Matrix (Fin d) (Fin d) ℝ)) v = mat M.R v - M.α • v := by
  simp [mat, map_sub, map_smul]

/-- `|x| ≤ d‖w‖ + x⁺ + 1` where `x = e'y`, `w = w(y)`. -/
lemma abs_x_le (M : Model d) (y : E d) :
    |eDot y| ≤ d * ‖wmap M.pE y‖ + max (eDot y) 0 + 1 := by
  have h1 := abs_eDot_le' (wmap M.pE y)
  rw [eDot_wmap] at h1
  have h2 := abs_phi_le (eDot y)
  have : eDot y = (eDot y - phi (eDot y)) + phi (eDot y) := by ring
  rw [this]
  refine (abs_add_le _ _).trans ?_
  have h3 : max (eDot y - phi (eDot y) + phi (eDot y)) 0 = max (eDot y) 0 := by ring_nf
  rw [h3]; linarith

lemma case_lw (M : Model d) (y : E d) :
    phiD (eDot y) = 0 ∨ |eDot (wmap M.pE y)| ≤ 1 := by
  rw [eDot_wmap]
  rcases le_or_gt (eDot y) (-1) with h | h
  · exact Or.inl (phiD_of_le h)
  · right
    rcases le_or_gt 0 (eDot y) with h0 | h0
    · rw [phi_of_nonneg h0]; simp
    · have h1 := phi_ge h.le
      have h2 := phi_nonpos h0.le
      rw [abs_le]; constructor <;> linarith

lemma one_sub_phiD_mul_pos (z : ℝ) : (1 - phiD z) * max z 0 = 0 := by
  rcases le_or_gt 0 z with h | h
  · rw [phiD_of_nonneg h]; ring
  · rw [max_eq_right h.le]; ring

/-- The drift in terms of `w`. -/
lemma g_eq (M : Model d) (y : E d) :
    M.g y = -(M.β • M.pE) - (mat M.R (wmap M.pE y) + phi (eDot y) • mat M.R M.pE) +
      max (eDot y) 0 • (mat M.R M.pE - M.α • M.pE) := by
  rw [Model.g, mat_Ra]
  conv_lhs => rw [y_eq M.pE y]
  rw [map_add, map_smul]
  have : eDot (wmap M.pE y + phi (eDot y) • M.pE) = eDot y := by rw [← y_eq]
  rw [this]

lemma eDot_g (M : Model d) (y : E d) :
    eDot (M.g y) = -M.β - eDot (mat M.R (wmap M.pE y)) - phi (eDot y) * eDot (mat M.R M.pE) +
      max (eDot y) 0 * (eDot (mat M.R M.pE) - M.α) := by
  rw [g_eq]
  simp only [eDot_add, eDot_sub', eDot_smul, eDot_pE, eDot_neg']
  ring

lemma vec_ident (p Rw Rp : E d) (β α φ s P ℓg ℓRw ℓRp : ℝ)
    (hℓg : ℓg = -β - ℓRw - φ * ℓRp + P * (ℓRp - α)) :
    (-(β • p) - (Rw + φ • Rp) + P • (Rp - α • p)) - (s * ℓg) • p =
      -(Rw - (s * ℓRw) • p) + (-((1 - s) * β) • p + (P - φ) • (Rp - (s * ℓRp) • p) -
        ((1 - s) * P * α) • p) := by
  subst hℓg
  module

/-- The remainder term of the drift decomposition. -/
noncomputable def Erem (M : Model d) (y : E d) : E d :=
  -((1 - phiD (eDot y)) * M.β) • M.pE + (max (eDot y) 0 - phi (eDot y)) •
    (mat M.R M.pE - (phiD (eDot y) * eDot (mat M.R M.pE)) • M.pE) -
    ((1 - phiD (eDot y)) * max (eDot y) 0 * M.α) • M.pE

lemma g_decomp (M : Model d) (y : E d) :
    M.g y - (phiD (eDot y) * eDot (M.g y)) • M.pE =
      -(mat M.R (wmap M.pE y) - (phiD (eDot y) * eDot (mat M.R (wmap M.pE y))) • M.pE) +
        Erem M y := by
  have h := vec_ident M.pE (mat M.R (wmap M.pE y)) (mat M.R M.pE) M.β M.α (phi (eDot y))
    (phiD (eDot y)) (max (eDot y) 0) (eDot (M.g y)) (eDot (mat M.R (wmap M.pE y)))
    (eDot (mat M.R M.pE)) (eDot_g M y)
  rw [← g_eq] at h
  rw [h, Erem]

lemma Erem_norm (M : Model d) (y : E d) :
    ‖Erem M y‖ ≤ |M.β| * ‖M.pE‖ + (‖mat M.R M.pE‖ + d * ‖mat M.R M.pE‖ * ‖M.pE‖) := by
  have hz : (1 - phiD (eDot y)) * max (eDot y) 0 * M.α = 0 := by
    rw [one_sub_phiD_mul_pos]; ring
  rw [Erem, hz, zero_smul, sub_zero]
  have hs0 := phiD_nonneg (eDot y)
  have hs1 := phiD_le_one (eDot y)
  obtain ⟨hg0, hg1⟩ := phi_gap (eDot y)
  have hRp := abs_eDot_le' (mat M.R M.pE)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_mul]
    have : |1 - phiD (eDot y)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h2 : |1 - phiD (eDot y)| * |M.β| ≤ 1 * |M.β| :=
      mul_le_mul_of_nonneg_right this (abs_nonneg _)
    nlinarith [norm_nonneg M.pE, abs_nonneg M.β]
  · rw [norm_smul, Real.norm_eq_abs]
    have h1 : |max (eDot y) 0 - phi (eDot y)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h2 : ‖mat M.R M.pE - (phiD (eDot y) * eDot (mat M.R M.pE)) • M.pE‖ ≤
        ‖mat M.R M.pE‖ + d * ‖mat M.R M.pE‖ * ‖M.pE‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      have h3 : |phiD (eDot y)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have h4 : |phiD (eDot y)| * |eDot (mat M.R M.pE)| ≤ 1 * (d * ‖mat M.R M.pE‖) :=
        mul_le_mul h3 hRp (abs_nonneg _) zero_le_one
      nlinarith [norm_nonneg M.pE]
    calc |max (eDot y) 0 - phi (eDot y)| *
          ‖mat M.R M.pE - (phiD (eDot y) * eDot (mat M.R M.pE)) • M.pE‖
        ≤ 1 * (‖mat M.R M.pE‖ + d * ‖mat M.R M.pE‖ * ‖M.pE‖) :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = _ := one_mul _

/-- `x · e'g(y) = −βx − x e'Rw + x(x⁺ − φ(x)) e'Rp − α (x⁺)²`. -/
lemma x_eDot_g (M : Model d) (y : E d) :
    eDot y * eDot (M.g y) = -M.β * eDot y - eDot y * eDot (mat M.R (wmap M.pE y)) +
      eDot y * (max (eDot y) 0 - phi (eDot y)) * eDot (mat M.R M.pE) -
      M.α * max (eDot y) 0 ^ 2 := by
  rw [eDot_g]
  have : eDot y * max (eDot y) 0 = max (eDot y) 0 ^ 2 := by
    rcases le_or_gt 0 (eDot y) with h | h
    · rw [max_eq_left h]; ring
    · rw [max_eq_right h.le]; ring
  linear_combination (-M.α) * this

lemma x_eDot_g_le (M : Model d) (y : E d) :
    eDot y * eDot (M.g y) ≤ -M.α * max (eDot y) 0 ^ 2 +
      ((|M.β| + d * ‖mat M.R M.pE‖) + d * ‖mat M.R‖ * ‖wmap M.pE y‖) * |eDot y| := by
  rw [x_eDot_g]
  set x := eDot y
  have h1 : -M.β * x ≤ |M.β| * |x| := by
    rw [← abs_mul, ← abs_neg]; exact le_trans (le_of_eq (by ring)) (le_abs_self _)
  have hRw : |eDot (mat M.R (wmap M.pE y))| ≤ d * ‖mat M.R‖ * ‖wmap M.pE y‖ := by
    refine (abs_eDot_le' _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mat M.R).le_opNorm _) (Nat.cast_nonneg _)
  have h2 : -(x * eDot (mat M.R (wmap M.pE y))) ≤ |x| * (d * ‖mat M.R‖ * ‖wmap M.pE y‖) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hRw (abs_nonneg _)
  obtain ⟨hg0, hg1⟩ := phi_gap x
  have h3 : x * (max x 0 - phi x) * eDot (mat M.R M.pE) ≤ |x| * (d * ‖mat M.R M.pE‖) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    have h4 : |max x 0 - phi x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h5 := abs_eDot_le' (mat M.R M.pE)
    have h6 : |max x 0 - phi x| * |eDot (mat M.R M.pE)| ≤ 1 * (d * ‖mat M.R M.pE‖) :=
      mul_le_mul h4 h5 (abs_nonneg _) zero_le_one
    nlinarith [abs_nonneg x]
  nlinarith [abs_nonneg x]

/-- Scalar bookkeeping for the `x e'g` term. -/
lemma xlg_final (α a0 a1 D W P X Y : ℝ) (hα : 0 < α) (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1)
    (hD : 0 ≤ D) (hW : 0 ≤ W) (hP : 0 ≤ P) (hY : 0 ≤ Y) (hY' : Y ≤ D * W + P + 1)
    (hX : X ≤ -α * P ^ 2 + (a0 + a1 * W) * Y) :
    X ≤ -(α / 2) * P ^ 2 + (a1 * D + a1 ^ 2 / α + (a0 * D + a1) / 2) * W ^ 2 +
      (a0 + a0 ^ 2 / α + (a0 * D + a1) / 2) := by
  have e1 : (a0 + a1 * W) * Y ≤ (a0 + a1 * W) * (D * W + P + 1) :=
    mul_le_mul_of_nonneg_left hY' (by positivity)
  have i1 : a0 * P ≤ α / 4 * P ^ 2 + a0 ^ 2 / α := by
    have : 0 ≤ (α * P / 2 - a0) ^ 2 / α := by positivity
    have e : (α * P / 2 - a0) ^ 2 / α = α / 4 * P ^ 2 + a0 ^ 2 / α - a0 * P := by
      field_simp; ring
    linarith
  have i2 : a1 * W * P ≤ α / 4 * P ^ 2 + a1 ^ 2 / α * W ^ 2 := by
    have : 0 ≤ (α * P / 2 - a1 * W) ^ 2 / α := by positivity
    have e : (α * P / 2 - a1 * W) ^ 2 / α = α / 4 * P ^ 2 + a1 ^ 2 / α * W ^ 2 - a1 * W * P := by
      field_simp; ring
    linarith
  have i3 : W ≤ (W ^ 2 + 1) / 2 := by nlinarith [sq_nonneg (W - 1)]
  have i4 : a0 * D * W ≤ a0 * D * ((W ^ 2 + 1) / 2) :=
    mul_le_mul_of_nonneg_left i3 (by positivity)
  have i5 : a1 * W ≤ a1 * ((W ^ 2 + 1) / 2) := mul_le_mul_of_nonneg_left i3 ha1
  have e2 : (a0 + a1 * W) * (D * W + P + 1) =
      a0 * D * W + a0 * P + a0 + a1 * D * W ^ 2 + a1 * W * P + a1 * W := by ring
  nlinarith

end GPhNGIDiffusion.OccupationCLT.DG


open Matrix

namespace GPhNGIDiffusion.OccupationCLT.DG

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ}

lemma abs_phi_le_abs (z : ℝ) : |phi z| ≤ |z| + 1 := by
  have := abs_phi_le z
  have : max z 0 ≤ |z| := max_le (le_abs_self z) (abs_nonneg z)
  linarith

lemma norm_y_le (pE y : E d) : ‖y‖ ≤ ‖wmap pE y‖ + (|eDot y| + 1) * ‖pE‖ := by
  conv_lhs => rw [y_eq pE y]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have := abs_phi_le_abs (eDot y)
  nlinarith [norm_nonneg pE]

lemma W_le (pE y : E d) : ‖wmap pE y‖ ≤ ‖y‖ + (|eDot y| + 1) * ‖pE‖ := by
  rw [wmap]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have := abs_phi_le_abs (eDot y)
  nlinarith [norm_nonneg pE]

lemma Dw_norm (pE y c : E d) : ‖Dw pE y c‖ ≤ (1 + d * ‖pE‖) * ‖c‖ := by
  rw [Dw_apply]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_mul]
  have h1 : |phiD (eDot y)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [phiD_nonneg (eDot y), phiD_le_one (eDot y)]
  have h2 := abs_eDot_le' c
  have h3 : |phiD (eDot y)| * |eDot c| ≤ 1 * (d * ‖c‖) := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
  nlinarith [norm_nonneg pE, norm_nonneg c]

lemma hess_bound (Q : E d →L[ℝ] E d) (hsym : ∀ a b, inner ℝ (Q a) b = inner ℝ a (Q b))
    (pE : E d) (κ sh : ℝ) (hκ : 0 ≤ κ) :
    ∃ H0 H1 : ℝ, 0 ≤ H0 ∧ 0 ≤ H1 ∧ ∀ y c,
      fderiv ℝ (fderiv ℝ (Vfun Q pE κ sh)) y c c ≤ (H0 + H1 * ‖wmap pE y‖) * ‖c‖ ^ 2 := by
  obtain ⟨Kφ, hKφ, hφ⟩ := deriv_phiD_bdd
  set D : ℝ := (d : ℝ) with hD
  have hD0 : 0 ≤ D := Nat.cast_nonneg d
  set np := ‖pE‖
  set nQ := ‖Q‖
  set KL := 1 + D * np
  have hnp : 0 ≤ np := norm_nonneg _
  have hnQ : 0 ≤ nQ := norm_nonneg _
  have hKL : 0 ≤ KL := by positivity
  refine ⟨2 * D ^ 2 + 2 * κ * (np * nQ * KL * D) + 2 * κ * (nQ * KL),
    2 * κ * (Kφ * D ^ 2 * np * nQ), by positivity, by positivity, fun y c => ?_⟩
  rw [hess_apply Q hsym]
  set W := ‖wmap pE y‖
  have hW : 0 ≤ W := norm_nonneg _
  have hc : 0 ≤ ‖c‖ := norm_nonneg _
  set lc := eDot c
  have hl : |lc| ≤ D * ‖c‖ := abs_eDot_le' c
  have hDw := Dw_norm pE y c
  have hi1 : |inner ℝ pE (Q (wmap pE y))| ≤ np * (nQ * W) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (Q.le_opNorm _) hnp
  have hi2 : |inner ℝ pE (Q (Dw pE y c))| ≤ np * (nQ * (KL * ‖c‖)) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ((Q.le_opNorm _).trans ?_) hnp
    exact mul_le_mul_of_nonneg_left hDw hnQ
  have hi3 : |inner ℝ (Q (Dw pE y c)) c| ≤ nQ * (KL * ‖c‖) * ‖c‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    refine mul_le_mul_of_nonneg_right ((Q.le_opNorm _).trans ?_) hc
    exact mul_le_mul_of_nonneg_left hDw hnQ
  have hs1 : |phiD (eDot y)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [phiD_nonneg (eDot y), phiD_le_one (eDot y)]
  set T := deriv phiD (eDot y) * lc * inner ℝ pE (Q (wmap pE y)) +
    phiD (eDot y) * inner ℝ pE (Q (Dw pE y c))
  have hT : |T| ≤ Kφ * (D * ‖c‖) * (np * (nQ * W)) + 1 * (np * (nQ * (KL * ‖c‖))) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hφ _) hl (abs_nonneg _) hKφ) hi1 (abs_nonneg _)
        (by positivity)
    · rw [abs_mul]
      exact mul_le_mul hs1 hi2 (abs_nonneg _) zero_le_one
  have hTl : |T * lc| ≤ (Kφ * (D * ‖c‖) * (np * (nQ * W)) + 1 * (np * (nQ * (KL * ‖c‖)))) *
      (D * ‖c‖) := by
    rw [abs_mul]; exact mul_le_mul hT hl (abs_nonneg _) (by positivity)
  have hll : lc * lc ≤ D ^ 2 * ‖c‖ ^ 2 := by
    have : |lc| * |lc| ≤ (D * ‖c‖) * (D * ‖c‖) := mul_le_mul hl hl (abs_nonneg _) (by positivity)
    rw [← abs_mul, abs_mul_self] at this
    nlinarith
  have h1 : -(2 * κ * T * lc) ≤ 2 * κ * |T * lc| := by
    have := neg_abs_le (T * lc)
    have h2κ : 0 ≤ 2 * κ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this h2κ]
  have h2 : 2 * κ * inner ℝ (Q (Dw pE y c)) c ≤ 2 * κ * (nQ * (KL * ‖c‖) * ‖c‖) :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans hi3) (by positivity)
  have h3 : 2 * κ * |T * lc| ≤ 2 * κ * ((Kφ * (D * ‖c‖) * (np * (nQ * W)) +
      1 * (np * (nQ * (KL * ‖c‖)))) * (D * ‖c‖)) := mul_le_mul_of_nonneg_left hTl (by positivity)
  have e : 2 * lc * lc - 2 * κ * T * lc + 2 * κ * inner ℝ (Q (Dw pE y c)) c =
      2 * lc * lc + -(2 * κ * T * lc) + 2 * κ * inner ℝ (Q (Dw pE y c)) c := by ring
  show 2 * lc * lc - 2 * κ * T * lc + 2 * κ * inner ℝ (Q (Dw pE y c)) c ≤ _
  rw [e]
  have e2 : (2 * D ^ 2 + 2 * κ * (np * nQ * KL * D) + 2 * κ * (nQ * KL) +
      2 * κ * (Kφ * D ^ 2 * np * nQ) * W) * ‖c‖ ^ 2 =
      2 * (D ^ 2 * ‖c‖ ^ 2) + 2 * κ * ((Kφ * (D * ‖c‖) * (np * (nQ * W)) +
        1 * (np * (nQ * (KL * ‖c‖)))) * (D * ‖c‖)) + 2 * κ * (nQ * (KL * ‖c‖) * ‖c‖) := by ring
  rw [e2]
  linarith

end GPhNGIDiffusion.OccupationCLT.DG


open Matrix

namespace GPhNGIDiffusion.OccupationCLT.DG

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ}

/-- `∇V(y)·b = 2x e'b + 2κ ⟨Qw, b − φ'(x)(e'b) p⟩`. -/
lemma Gfun_eq (Q : E d →L[ℝ] E d) (pE : E d) (κ : ℝ) (y b : E d) :
    Gfun Q pE κ y b = 2 * eDot y * eDot b +
      2 * κ * inner ℝ (Q (wmap pE y)) (b - (phiD (eDot y) * eDot b) • pE) := by
  rw [Gfun_apply, inner_sub_right, inner_smul_right, real_inner_comm pE]
  ring

/-- The first-order part of the generator. -/
lemma drift_le (M : Model d) (Q : E d →L[ℝ] E d) (m B : ℝ)
    (hLA : ∀ (w : E d) (s : ℝ), 0 ≤ s → s ≤ 1 → (s = 0 ∨ |eDot w| ≤ 1) →
      m * ‖w‖ ^ 2 - B ≤ inner ℝ (Q w) (mat M.R w - (s * eDot (mat M.R w)) • M.pE))
    (κ : ℝ) (hκ : 0 ≤ κ) (y : E d) :
    Gfun Q M.pE κ y (M.g y) ≤
      2 * (-(M.α / 2) * max (eDot y) 0 ^ 2 +
        (d * ‖mat M.R‖ * d + (d * ‖mat M.R‖) ^ 2 / M.α +
          ((|M.β| + d * ‖mat M.R M.pE‖) * d + d * ‖mat M.R‖) / 2) * ‖wmap M.pE y‖ ^ 2 +
        ((|M.β| + d * ‖mat M.R M.pE‖) + (|M.β| + d * ‖mat M.R M.pE‖) ^ 2 / M.α +
          ((|M.β| + d * ‖mat M.R M.pE‖) * d + d * ‖mat M.R‖) / 2)) +
      2 * κ * (-(m * ‖wmap M.pE y‖ ^ 2 - B) + ‖Q‖ * ‖wmap M.pE y‖ *
        (|M.β| * ‖M.pE‖ + (‖mat M.R M.pE‖ + d * ‖mat M.R M.pE‖ * ‖M.pE‖))) := by
  rw [Gfun_eq, g_decomp]
  set w := wmap M.pE y
  set s := phiD (eDot y)
  have hx := xlg_final M.α (|M.β| + d * ‖mat M.R M.pE‖) (d * ‖mat M.R‖) d ‖w‖
    (max (eDot y) 0) (eDot y * eDot (M.g y)) |eDot y| M.α_pos (by positivity) (by positivity)
    (Nat.cast_nonneg d) (norm_nonneg _) (le_max_right _ _) (abs_nonneg _) (abs_x_le M y)
    (x_eDot_g_le M y)
  have hA := hLA w s (phiD_nonneg _) (phiD_le_one _) (case_lw M y)
  have hE : inner ℝ (Q w) (Erem M y) ≤ ‖Q‖ * ‖w‖ *
      (|M.β| * ‖M.pE‖ + (‖mat M.R M.pE‖ + d * ‖mat M.R M.pE‖ * ‖M.pE‖)) := by
    refine (real_inner_le_norm _ _).trans ?_
    exact mul_le_mul ((Q.le_opNorm _)) (Erem_norm M y) (norm_nonneg _) (by positivity)
  rw [inner_add_right, inner_neg_right]
  have h2 : 2 * κ * (-inner ℝ (Q w) (mat M.R w - (s * eDot (mat M.R w)) • M.pE) +
      inner ℝ (Q w) (Erem M y)) ≤ 2 * κ * (-(m * ‖w‖ ^ 2 - B) + ‖Q‖ * ‖w‖ *
        (|M.β| * ‖M.pE‖ + (‖mat M.R M.pE‖ + d * ‖mat M.R M.pE‖ * ‖M.pE‖))) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h1 : 2 * eDot y * eDot (M.g y) = 2 * (eDot y * eDot (M.g y)) := by ring
  rw [h1]
  linarith


lemma eDot_contDiff : ContDiff ℝ 2 (fun z : E d => eDot z) := by
  rw [← eDotCLM'_coe]; exact (eDotCLM' (d := d)).contDiff

lemma V_contDiff (Q : E d →L[ℝ] E d) (pE : E d) (κ sh : ℝ) : ContDiff ℝ 2 (Vfun Q pE κ sh) := by
  have hw : ContDiff ℝ 2 (wmap pE) :=
    contDiff_id.sub ((phi_contDiff.comp eDot_contDiff).smul contDiff_const)
  exact ((eDot_contDiff.pow 2).add (contDiff_const.mul (hw.inner ℝ (Q.contDiff.comp hw)))).add
    contDiff_const

lemma quad_upper (Q : E d →L[ℝ] E d) (w : E d) : inner ℝ w (Q w) ≤ ‖Q‖ * ‖w‖ ^ 2 := by
  refine (real_inner_le_norm _ _).trans ?_
  have := Q.le_opNorm w
  nlinarith [norm_nonneg w]

lemma V_lower (Q : E d →L[ℝ] E d) (lam : ℝ) (hlam : 0 < lam)
    (hQlow : ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ z (Q z)) (pE : E d) (κ : ℝ) (hκ : 0 < κ) (y : E d) :
    min (κ * lam) 1 / (1 + ‖pE‖ ^ 2) / 3 * ‖y‖ ^ 2 ≤ Vfun Q pE κ 1 y := by
  set np := ‖pE‖
  set W := ‖wmap pE y‖
  set x := eDot y
  have hnp : 0 ≤ np := norm_nonneg _
  have hW : 0 ≤ W := norm_nonneg _
  have hq := hQlow (wmap pE y)
  have hV : Vfun Q pE κ 1 y = x ^ 2 + κ * inner ℝ (wmap pE y) (Q (wmap pE y)) + 1 := rfl
  have hy := norm_y_le pE y
  set t := min (κ * lam) 1 / (1 + np ^ 2)
  have h1p : 0 < 1 + np ^ 2 := by positivity
  have ht0 : 0 ≤ t := by positivity
  have htm : t * (1 + np ^ 2) = min (κ * lam) 1 := div_mul_cancel₀ _ h1p.ne'
  have ht1 : t ≤ κ * lam := by
    have : t ≤ t * (1 + np ^ 2) := le_mul_of_one_le_right ht0 (by nlinarith)
    rw [htm] at this; exact this.trans (min_le_left _ _)
  have ht2 : t * np ^ 2 ≤ 1 := by
    have := min_le_right (κ * lam) 1
    nlinarith
  have hy2 : ‖y‖ ^ 2 ≤ 3 * W ^ 2 + 3 * np ^ 2 * x ^ 2 + 3 * np ^ 2 := by
    have h0 : 0 ≤ ‖y‖ := norm_nonneg _
    have h2 := pow_le_pow_left₀ h0 hy 2
    have : (W + (|x| + 1) * np) ^ 2 ≤ 3 * W ^ 2 + 3 * np ^ 2 * x ^ 2 + 3 * np ^ 2 := by
      nlinarith [sq_nonneg (W - |x| * np), sq_nonneg (W - np), sq_nonneg (|x| * np - np),
        sq_abs x]
    linarith
  have hk : κ * (lam * W ^ 2) ≤ κ * inner ℝ (wmap pE y) (Q (wmap pE y)) :=
    mul_le_mul_of_nonneg_left hq hκ.le
  have e : t / 3 * ‖y‖ ^ 2 ≤ t * W ^ 2 + (t * np ^ 2) * x ^ 2 + t * np ^ 2 := by
    have := mul_le_mul_of_nonneg_left hy2 (by positivity : (0:ℝ) ≤ t / 3)
    nlinarith
  have e2 : t * W ^ 2 ≤ κ * lam * W ^ 2 := mul_le_mul_of_nonneg_right ht1 (sq_nonneg _)
  have e3 : (t * np ^ 2) * x ^ 2 ≤ 1 * x ^ 2 := mul_le_mul_of_nonneg_right ht2 (sq_nonneg _)
  rw [hV]
  show t / 3 * ‖y‖ ^ 2 ≤ _
  nlinarith

lemma V_upper (Q : E d →L[ℝ] E d) (pE : E d) (κ : ℝ) (hκ : 0 ≤ κ) (y : E d) :
    Vfun Q pE κ 1 y ≤ ((d : ℝ) ^ 2 + 2 * κ * ‖Q‖ * (1 + d * ‖pE‖) ^ 2) * ‖y‖ ^ 2 +
      (2 * κ * ‖Q‖ * ‖pE‖ ^ 2 + 1) := by
  have hV : Vfun Q pE κ 1 y = eDot y ^ 2 + κ * inner ℝ (wmap pE y) (Q (wmap pE y)) + 1 := rfl
  have hx := abs_eDot_le' y
  have hW := W_le pE y
  set W := ‖wmap pE y‖
  set np := ‖pE‖
  have hnp : 0 ≤ np := norm_nonneg _
  have hW0 : 0 ≤ W := norm_nonneg _
  have hy0 : 0 ≤ ‖y‖ := norm_nonneg _
  have hD : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hx2 : eDot y ^ 2 ≤ (d : ℝ) ^ 2 * ‖y‖ ^ 2 := by
    have := sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2
    nlinarith
  have hW1 : W ≤ (1 + d * np) * ‖y‖ + np := by
    have : (|eDot y| + 1) * np ≤ (d * ‖y‖ + 1) * np := mul_le_mul_of_nonneg_right (by linarith) hnp
    nlinarith
  have hW2 : W ^ 2 ≤ 2 * (1 + d * np) ^ 2 * ‖y‖ ^ 2 + 2 * np ^ 2 := by
    have := pow_le_pow_left₀ hW0 hW1 2
    nlinarith [sq_nonneg ((1 + d * np) * ‖y‖ - np)]
  have hq := quad_upper Q (wmap pE y)
  have hk : κ * inner ℝ (wmap pE y) (Q (wmap pE y)) ≤ κ * (‖Q‖ * W ^ 2) :=
    mul_le_mul_of_nonneg_left hq hκ
  have hk2 : κ * (‖Q‖ * W ^ 2) ≤ κ * (‖Q‖ * (2 * (1 + d * np) ^ 2 * ‖y‖ ^ 2 + 2 * np ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW2 (norm_nonneg _)) hκ
  rw [hV]
  nlinarith

lemma V_upper2 (M : Model d) (Q : E d →L[ℝ] E d) (κ : ℝ) (hκ : 0 ≤ κ) (y : E d) :
    Vfun Q M.pE κ 1 y ≤ 3 * max (eDot y) 0 ^ 2 + (3 * (d : ℝ) ^ 2 + κ * ‖Q‖) *
      ‖wmap M.pE y‖ ^ 2 + 4 := by
  have hV : Vfun Q M.pE κ 1 y =
      eDot y ^ 2 + κ * inner ℝ (wmap M.pE y) (Q (wmap M.pE y)) + 1 := rfl
  have hx := abs_x_le M y
  set W := ‖wmap M.pE y‖
  set P := max (eDot y) 0
  have hW0 : 0 ≤ W := norm_nonneg _
  have hP : 0 ≤ P := le_max_right _ _
  have hD : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hx2 : eDot y ^ 2 ≤ 3 * ((d : ℝ) ^ 2 * W ^ 2 + P ^ 2 + 1) := by
    have h0 : 0 ≤ |eDot y| := abs_nonneg _
    have := pow_le_pow_left₀ h0 hx 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg (d * W - P), sq_nonneg (d * W - 1), sq_nonneg (P - 1)]
  have hq := quad_upper Q (wmap M.pE y)
  have hk : κ * inner ℝ (wmap M.pE y) (Q (wmap M.pE y)) ≤ κ * (‖Q‖ * W ^ 2) :=
    mul_le_mul_of_nonneg_left hq hκ
  rw [hV]
  nlinarith

lemma grad_bound (Q : E d →L[ℝ] E d) (pE : E d) (κ : ℝ) (hκ : 0 ≤ κ) :
    ∃ C, ∀ y, ‖Gfun Q pE κ y‖ ≤ C * (1 + ‖y‖) := by
  set D : ℝ := (d : ℝ)
  set np := ‖pE‖
  set nQ := ‖Q‖
  have hD : 0 ≤ D := Nat.cast_nonneg d
  have hnp : 0 ≤ np := norm_nonneg _
  have hnQ : 0 ≤ nQ := norm_nonneg _
  set cw := 2 * κ * np * nQ * D + 2 * κ * nQ
  have hcw : 0 ≤ cw := by positivity
  refine ⟨2 * D ^ 2 + cw * (1 + D * np) + cw * np, fun y => ?_⟩
  set W := ‖wmap pE y‖
  have hW0 : 0 ≤ W := norm_nonneg _
  have hy0 : 0 ≤ ‖y‖ := norm_nonneg _
  have hx := abs_eDot_le' y
  have hW1 : W ≤ (1 + D * np) * ‖y‖ + np := by
    have hW := W_le pE y
    have : (|eDot y| + 1) * np ≤ (D * ‖y‖ + 1) * np := mul_le_mul_of_nonneg_right (by linarith) hnp
    nlinarith
  have hs1 : |phiD (eDot y)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [phiD_nonneg (eDot y), phiD_le_one (eDot y)]
  have hi1 : |inner ℝ pE (Q (wmap pE y))| ≤ np * (nQ * W) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (Q.le_opNorm _) hnp
  have hcoef : |2 * eDot y - 2 * κ * (phiD (eDot y) * inner ℝ pE (Q (wmap pE y)))| ≤
      2 * (D * ‖y‖) + 2 * κ * (np * (nQ * W)) := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; norm_num; exact hx
    · rw [abs_mul (2 * κ), abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * κ), abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc |phiD (eDot y)| * |inner ℝ pE (Q (wmap pE y))| ≤ 1 * (np * (nQ * W)) :=
            mul_le_mul hs1 hi1 (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
  have hbound : ∀ h, |Gfun Q pE κ y h| ≤ ((2 * (D * ‖y‖) + 2 * κ * (np * (nQ * W))) * D +
      2 * κ * (nQ * W)) * ‖h‖ := by
    intro h
    rw [Gfun_apply]
    refine (abs_add_le _ _).trans ?_
    have t1 : |(2 * eDot y - 2 * κ * (phiD (eDot y) * inner ℝ pE (Q (wmap pE y)))) * eDot h| ≤
        (2 * (D * ‖y‖) + 2 * κ * (np * (nQ * W))) * (D * ‖h‖) := by
      rw [abs_mul]; exact mul_le_mul hcoef (abs_eDot_le' h) (abs_nonneg _) (by positivity)
    have t2 : |2 * κ * inner ℝ (Q (wmap pE y)) h| ≤ 2 * κ * (nQ * W * ‖h‖) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * κ)]
      refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right (Q.le_opNorm _) (norm_nonneg _)
    nlinarith [norm_nonneg h]
  have hop : ‖Gfun Q pE κ y‖ ≤ (2 * (D * ‖y‖) + 2 * κ * (np * (nQ * W))) * D +
      2 * κ * (nQ * W) :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => by
      rw [Real.norm_eq_abs]; exact hbound h
  refine hop.trans ?_
  have e : (2 * (D * ‖y‖) + 2 * κ * (np * (nQ * W))) * D + 2 * κ * (nQ * W) =
      2 * D ^ 2 * ‖y‖ + cw * W := by ring
  rw [e]
  have := mul_le_mul_of_nonneg_left hW1 hcw
  nlinarith [mul_nonneg hcw hnp, mul_nonneg hcw (by positivity : (0:ℝ) ≤ 1 + D * np)]

end GPhNGIDiffusion.OccupationCLT.DG


open Matrix

namespace GPhNGIDiffusion.OccupationCLT.DG

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ}

/-- Final scalar step of the drift estimate. -/
lemma gen_arith (α P W K1 K2 κ m B nQ KE H0 H1 Sσ c₁ A2 Vy G : ℝ) (hα : 0 < α) (hW : 0 ≤ W)
    (hκ : 0 ≤ κ) (hnQ : 0 ≤ nQ) (hKE : 0 ≤ KE) (hH1 : 0 ≤ H1) (hSσ : 0 ≤ Sσ) (hA2 : 0 ≤ A2)
    (hc₁ : 0 < c₁) (hc1a : c₁ ≤ α / 3) (hc1b : c₁ ≤ 1 / (2 * A2 + 2))
    (h2κm : 2 * κ * m = 2 * K1 + 1)
    (hV : Vy ≤ 3 * P ^ 2 + A2 * W ^ 2 + 4)
    (hG : G ≤ 2 * (-(α / 2) * P ^ 2 + K1 * W ^ 2 + K2) + 2 * κ * (-(m * W ^ 2 - B) + nQ * W * KE) +
      (1 / 2) * ((H0 + H1 * W) * Sσ)) :
    G ≤ -c₁ * Vy + ((2 * κ * nQ * KE + H1 * Sσ / 2) ^ 2 / 2 + (2 * K2 + 2 * κ * B + H0 * Sσ / 2) +
      4 * c₁) := by
  set L := 2 * κ * nQ * KE + H1 * Sσ / 2
  have hL : G ≤ -α * P ^ 2 - W ^ 2 + L * W + (2 * K2 + 2 * κ * B + H0 * Sσ / 2) := by
    have e : 2 * (-(α / 2) * P ^ 2 + K1 * W ^ 2 + K2) + 2 * κ * (-(m * W ^ 2 - B) + nQ * W * KE) +
        (1 / 2) * ((H0 + H1 * W) * Sσ) = -α * P ^ 2 + (2 * K1 - 2 * κ * m) * W ^ 2 + L * W +
          (2 * K2 + 2 * κ * B + H0 * Sσ / 2) := by ring
    rw [e, h2κm] at hG; linarith
  have hLW : L * W ≤ W ^ 2 / 2 + L ^ 2 / 2 := by nlinarith [sq_nonneg (W - L)]
  have hA2' : 0 < 2 * A2 + 2 := by linarith
  have hc1A : c₁ * A2 ≤ 1 / 2 := by
    have : c₁ * (2 * A2 + 2) ≤ 1 := by rwa [le_div_iff₀ hA2'] at hc1b
    nlinarith
  have h1 : c₁ * Vy ≤ c₁ * (3 * P ^ 2 + A2 * W ^ 2 + 4) := mul_le_mul_of_nonneg_left hV hc₁.le
  have h2 : c₁ * (3 * P ^ 2) ≤ α * P ^ 2 := by nlinarith [sq_nonneg P]
  have h3 : c₁ * (A2 * W ^ 2) ≤ W ^ 2 / 2 := by nlinarith [sq_nonneg W]
  nlinarith

theorem dg_lyapunov_of_cqlf (M : Model d) (Qm : Matrix (Fin d) (Fin d) ℝ) (hQ : Qm.PosDef)
    (hS0 : (Qm * M.R + M.Rᵀ * Qm).PosDef)
    (hS1 : (Qm * ((1 - vecMulVec M.p (fun _ => (1 : ℝ))) * M.R) +
        ((1 - vecMulVec M.p (fun _ => (1 : ℝ))) * M.R)ᵀ * Qm).PosSemidef) :
    ∃ V : E d → ℝ, ContDiff ℝ 2 V ∧
      ∃ a A Bc C c₁ k : ℝ, 0 < a ∧ 0 < c₁ ∧ 0 ≤ k ∧
        (∀ y, a * ‖y‖ ^ 2 ≤ V y ∧ V y ≤ A * ‖y‖ ^ 2 + Bc) ∧
        (∀ y, ‖fderiv ℝ V y‖ ≤ C * (1 + ‖y‖)) ∧
        ∀ y, M.gen V y ≤ -c₁ * V y + k := by
  obtain ⟨lam, m, B, hlam, hm, hB, hQlow, hsym, hLA⟩ := la_core M Qm hQ hS0 hS1
  set Q := mat Qm
  set D : ℝ := (d : ℝ)
  have hD : 0 ≤ D := Nat.cast_nonneg d
  set a0 := |M.β| + D * ‖mat M.R M.pE‖
  set a1 := D * ‖mat M.R‖
  have ha0 : 0 ≤ a0 := by positivity
  have ha1 : 0 ≤ a1 := by positivity
  set K1 := a1 * D + a1 ^ 2 / M.α + (a0 * D + a1) / 2
  set K2 := a0 + a0 ^ 2 / M.α + (a0 * D + a1) / 2
  have hα := M.α_pos
  have hK1 : 0 ≤ K1 := by positivity
  set KE := |M.β| * ‖M.pE‖ + (‖mat M.R M.pE‖ + D * ‖mat M.R M.pE‖ * ‖M.pE‖)
  have hKE : 0 ≤ KE := by positivity
  set κ := (2 * K1 + 1) / (2 * m)
  have hκ : 0 < κ := by positivity
  have h2κm : 2 * κ * m = 2 * K1 + 1 := by
    rw [show 2 * κ * m = κ * (2 * m) by ring]; exact div_mul_cancel₀ _ (by positivity)
  obtain ⟨H0, H1, hH0, hH1, hH⟩ := hess_bound Q hsym M.pE κ 1 hκ.le
  obtain ⟨C, hC⟩ := grad_bound Q M.pE κ hκ.le
  set Sσ := ∑ j, ∑ i, M.σ i j ^ 2
  have hSσ : 0 ≤ Sσ := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  set A2 := 3 * D ^ 2 + κ * ‖Q‖
  have hA2 : 0 ≤ A2 := by positivity
  set c₁ := min (M.α / 3) (1 / (2 * A2 + 2))
  have hc₁ : 0 < c₁ := lt_min (by positivity) (by positivity)
  set L := 2 * κ * ‖Q‖ * KE + H1 * Sσ / 2
  set C0 := 2 * K2 + 2 * κ * B + H0 * Sσ / 2
  have hC0 : 0 ≤ C0 := by positivity
  refine ⟨Vfun Q M.pE κ 1, V_contDiff Q M.pE κ 1,
    min (κ * lam) 1 / (1 + ‖M.pE‖ ^ 2) / 3, (D ^ 2 + 2 * κ * ‖Q‖ * (1 + D * ‖M.pE‖) ^ 2),
    (2 * κ * ‖Q‖ * ‖M.pE‖ ^ 2 + 1), C, c₁, L ^ 2 / 2 + C0 + 4 * c₁,
    by have : 0 < min (κ * lam) 1 := lt_min (by positivity) one_pos
       positivity, hc₁, by positivity, fun y => ⟨V_lower Q lam hlam hQlow M.pE κ hκ y,
      V_upper Q M.pE κ hκ.le y⟩, fun y => ?_, fun y => ?_⟩
  · rw [fderiv_V Q hsym]; exact hC y
  · have hgen := gen_le_of_hess M (Vfun Q M.pE κ 1) y (H0 + H1 * ‖wmap M.pE y‖) (hH y)
    rw [fderiv_V Q hsym] at hgen
    have hdr : Gfun Q M.pE κ y (M.g y) ≤ 2 * (-(M.α / 2) * max (eDot y) 0 ^ 2 +
        K1 * ‖wmap M.pE y‖ ^ 2 + K2) + 2 * κ * (-(m * ‖wmap M.pE y‖ ^ 2 - B) +
        ‖Q‖ * ‖wmap M.pE y‖ * KE) := drift_le M Q m B hLA κ hκ.le y
    exact gen_arith M.α (max (eDot y) 0) ‖wmap M.pE y‖ K1 K2 κ m B ‖Q‖ KE H0 H1 Sσ c₁ A2
      (Vfun Q M.pE κ 1 y) (M.gen (Vfun Q M.pE κ 1) y) hα (norm_nonneg _) hκ.le (norm_nonneg _)
      hKE hH1 hSσ hA2 hc₁ (min_le_left _ _) (min_le_right _ _) h2κm (V_upper2 M Q κ hκ.le y)
      (hgen.trans (by linarith))

end GPhNGIDiffusion.OccupationCLT.DG


theorem solution {d : ℕ} (M : GPhNGIDiffusion.OccupationCLT.Model d) :
    ∃ V : GPhNGIDiffusion.OccupationCLT.E d → ℝ, ContDiff ℝ 2 V ∧
      ∃ a A Bc C c₁ k : ℝ, 0 < a ∧ 0 < c₁ ∧ 0 ≤ k ∧
        (∀ y, a * ‖y‖ ^ 2 ≤ V y ∧ V y ≤ A * ‖y‖ ^ 2 + Bc) ∧
        (∀ y, ‖fderiv ℝ V y‖ ≤ C * (1 + ‖y‖)) ∧
        ∀ y, M.gen V y ≤ -c₁ * V y + k := by
  obtain ⟨Q, hQ, hS0, hS1⟩ := GPhNGIDiffusion.OccupationCLT.dg_cqlf M
  exact GPhNGIDiffusion.OccupationCLT.DG.dg_lyapunov_of_cqlf M Q hQ hS0 hS1
