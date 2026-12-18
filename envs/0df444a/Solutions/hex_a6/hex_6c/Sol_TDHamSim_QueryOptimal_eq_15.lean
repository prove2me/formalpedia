-- Prove2me | solution 1 for TDHamSim.QueryOptimal.eq_15
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:31:44.276761+00:00
-- url     : https://prove2.me/submissions/c2bba1c6-b1e3-4f14-83e8-aff4b2beff17

import Mathlib
import Definitions.hex_f7.hex_9d.Def_TDHamSim_QueryOptimal_LCU

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped Matrix.Norms.L2Operator
open TDHamSim.QueryOptimal
open Matrix

section spectral

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma spec_eq (K : Matrix ι ι ℂ) (hK : K.IsHermitian) :
    K = (hK.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (RCLike.ofReal ∘ hK.eigenvalues) *
      star (hK.eigenvectorUnitary : Matrix ι ι ℂ) := by
  conv_lhs => rw [hK.spectral_theorem]
  simp

private lemma Q_mem (K : Matrix ι ι ℂ) (hK : K.IsHermitian) :
    (hK.eigenvectorUnitary : Matrix ι ι ℂ) ∈ unitary (Matrix ι ι ℂ) :=
  (hK.eigenvectorUnitary).2

private lemma Q_star_mul (K : Matrix ι ι ℂ) (hK : K.IsHermitian) :
    star (hK.eigenvectorUnitary : Matrix ι ι ℂ) * (hK.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
  Unitary.star_mul_self_of_mem (Q_mem K hK)

private lemma Q_mul_star (K : Matrix ι ι ℂ) (hK : K.IsHermitian) :
    (hK.eigenvectorUnitary : Matrix ι ι ℂ) * star (hK.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
  Unitary.mul_star_self_of_mem (Q_mem K hK)

variable (K : Matrix ι ι ℂ) (hK : K.IsHermitian)

private lemma cj_lin (a b : ℂ) :
    a • (1 : Matrix ι ι ℂ) + b • K = (hK.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => a + b * (hK.eigenvalues i : ℂ)) * star (hK.eigenvectorUnitary : Matrix ι ι ℂ) := by
  set Q := (hK.eigenvectorUnitary : Matrix ι ι ℂ)
  have hd : diagonal (fun i => a + b * (hK.eigenvalues i : ℂ)) =
      a • (1 : Matrix ι ι ℂ) + b • diagonal (RCLike.ofReal ∘ hK.eigenvalues) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Q_mul_star K hK, Matrix.mul_smul, Matrix.smul_mul, ← spec_eq K hK]

private lemma cj_mul (v w : ι → ℂ) :
    ((hK.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal v * star (hK.eigenvectorUnitary : Matrix ι ι ℂ)) *
      ((hK.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal w * star (hK.eigenvectorUnitary : Matrix ι ι ℂ)) =
    (hK.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (fun i => v i * w i) *
      star (hK.eigenvectorUnitary : Matrix ι ι ℂ) := by
  set Q := (hK.eigenvectorUnitary : Matrix ι ι ℂ)
  have : Q * diagonal v * star Q * (Q * diagonal w * star Q) =
      Q * diagonal v * (star Q * Q) * diagonal w * star Q := by simp only [Matrix.mul_assoc]
  rw [this, Q_star_mul K hK, Matrix.mul_one, Matrix.mul_assoc Q, diagonal_mul_diagonal]

private lemma cj_inv (w : ι → ℂ) (hw : ∀ i, w i ≠ 0) :
    ((hK.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal w * star (hK.eigenvectorUnitary : Matrix ι ι ℂ))⁻¹ =
    (hK.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (fun i => (w i)⁻¹) *
      star (hK.eigenvectorUnitary : Matrix ι ι ℂ) := by
  apply Matrix.inv_eq_right_inv
  rw [cj_mul K hK]
  have : (fun i => w i * (w i)⁻¹) = fun _ => (1 : ℂ) := funext (fun i => mul_inv_cancel₀ (hw i))
  rw [this, diagonal_one, Matrix.mul_one, Q_mul_star K hK]

private lemma cj_exp (b : ℂ) :
    NormedSpace.exp (b • K) = (hK.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => Complex.exp (b * (hK.eigenvalues i : ℂ))) *
        star (hK.eigenvectorUnitary : Matrix ι ι ℂ) := by
  set Q := (hK.eigenvectorUnitary : Matrix ι ι ℂ)
  have h1 : b • K = Q * diagonal (fun i => b * (hK.eigenvalues i : ℂ)) * star Q := by
    have := cj_lin K hK 0 b
    simpa using this
  have hinv : Q⁻¹ = star Q := Matrix.inv_eq_right_inv (Q_mul_star K hK)
  have hunit : IsUnit Q := ⟨⟨Q, star Q, Q_mul_star K hK, Q_star_mul K hK⟩, rfl⟩
  rw [h1, ← hinv, Matrix.exp_conj Q _ hunit, Matrix.exp_diagonal]
  have : NormedSpace.exp (fun i => b * (hK.eigenvalues i : ℂ)) =
      fun i => Complex.exp (b * (hK.eigenvalues i : ℂ)) := by
    rw [Pi.exp_def, Complex.exp_eq_exp_ℂ]
  rw [this]

private lemma cj_norm (M : Matrix ι ι ℂ) :
    ‖(hK.eigenvectorUnitary : Matrix ι ι ℂ) * M * star (hK.eigenvectorUnitary : Matrix ι ι ℂ)‖ = ‖M‖ := by
  rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (Q_mem K hK)),
    CStarRing.norm_mem_unitary_mul _ (Q_mem K hK)]

private lemma eig_le (i : ι) : |hK.eigenvalues i| ≤ ‖K‖ := by
  have h := cj_norm K hK (diagonal (RCLike.ofReal ∘ hK.eigenvalues))
  rw [← spec_eq K hK, Matrix.l2_opNorm_diagonal] at h
  rw [h]
  have := norm_le_pi_norm (RCLike.ofReal ∘ hK.eigenvalues : ι → ℂ) i
  simpa using this

end spectral

section scalar

private lemma arctan_bounds (x : ℝ) (hx : 0 ≤ x) : x - x ^ 3 / 3 ≤ Real.arctan x ∧ Real.arctan x ≤ x := by
  constructor
  · -- f(x) = arctan x - x + x^3/3 is monotone on [0, ∞)
    let f : ℝ → ℝ := fun y => Real.arctan y - y + y ^ 3 / 3
    have hf : ∀ y, HasDerivAt f (1 / (1 + y ^ 2) - 1 + y ^ 2) y := by
      intro y
      have h1 := Real.hasDerivAt_arctan y
      have h2 := hasDerivAt_id y
      have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (y ^ 2) y :=
        ((hasDerivAt_pow 3 y).div_const 3).congr_deriv (by norm_num)
      exact (h1.sub h2).add h3
    have hmono : MonotoneOn f (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (continuous_iff_continuousAt.2 (fun y => (hf y).continuousAt)).continuousOn
      · exact fun y _ => (hf y).differentiableAt.differentiableWithinAt
      · intro y _
        rw [(hf y).deriv]
        have hy : 0 < 1 + y ^ 2 := by positivity
        rw [div_sub_one hy.ne', div_add' _ _ _ hy.ne']
        apply div_nonneg _ hy.le
        nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)]
    have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
    simp only [f, Real.arctan_zero] at this
    linarith
  · let g : ℝ → ℝ := fun y => y - Real.arctan y
    have hg : ∀ y, HasDerivAt g (1 - 1 / (1 + y ^ 2)) y := by
      intro y
      exact (hasDerivAt_id y).sub (Real.hasDerivAt_arctan y)
    have hmono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (continuous_iff_continuousAt.2 (fun y => (hg y).continuousAt)).continuousOn
      · exact fun y _ => (hg y).differentiableAt.differentiableWithinAt
      · intro y _
        rw [(hg y).deriv]
        have hy : 1 ≤ 1 + y ^ 2 := by nlinarith [sq_nonneg y]
        have : 1 / (1 + y ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; exact hy
        linarith
    have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
    simp only [g, Real.arctan_zero] at this
    linarith

private lemma abs_sub_arctan (x : ℝ) : |x - Real.arctan x| ≤ |x| ^ 3 / 3 := by
  rcases le_total 0 x with hx | hx
  · obtain ⟨h1, h2⟩ := arctan_bounds x hx
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hx]
    linarith
  · obtain ⟨h1, h2⟩ := arctan_bounds (-x) (by linarith)
    rw [Real.arctan_neg] at h1 h2
    rw [abs_of_nonpos (by linarith), abs_of_nonpos hx]
    have : (-x) ^ 3 = -x ^ 3 := by ring
    rw [this] at h1
    linarith

private lemma cayley_scalar_eq (x : ℝ) :
    (1 - Complex.I * x) * (1 + Complex.I * x)⁻¹ = Complex.exp (-(Complex.I * (2 * Real.arctan x))) := by
  have hx : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hc : Real.cos (Real.arctan x) = 1 / Real.sqrt (1 + x ^ 2) := Real.cos_arctan x
  have hs : Real.sin (Real.arctan x) = x / Real.sqrt (1 + x ^ 2) := Real.sin_arctan x
  have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt hx.le
  have hs0 : Real.sqrt (1 + x ^ 2) ≠ 0 := by positivity
  have hc2 : Real.cos (2 * Real.arctan x) = (1 - x ^ 2) / (1 + x ^ 2) := by
    rw [Real.cos_two_mul, hc, div_pow, hsq]; field_simp; ring
  have hs2 : Real.sin (2 * Real.arctan x) = 2 * x / (1 + x ^ 2) := by
    rw [Real.sin_two_mul, hc, hs]; field_simp; rw [hsq]
  have hne : (1 + Complex.I * x) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  rw [show -(Complex.I * (2 * (Real.arctan x : ℂ))) = ((-(2 * Real.arctan x) : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  rw [← div_eq_mul_inv, div_eq_iff hne]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.one_im]
    rw [hc2, hs2]
    field_simp
    ring
  · simp only [Complex.sub_im, Complex.one_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.one_re]
    rw [hc2, hs2]
    field_simp
    ring

private lemma cayley_scalar (x : ℝ) :
    ‖(1 - Complex.I * x) * (1 + Complex.I * x)⁻¹ - Complex.exp (-(Complex.I * (2 * x)))‖ ≤
      |2 * x| ^ 3 / 12 := by
  rw [cayley_scalar_eq]
  have e : Complex.exp (-(Complex.I * (2 * Real.arctan x))) - Complex.exp (-(Complex.I * (2 * x))) =
      Complex.exp (-(Complex.I * (2 * x))) *
        (Complex.exp (Complex.I * ((2 * x - 2 * Real.arctan x : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast; ring
  rw [e, norm_mul]
  have h1 : ‖Complex.exp (-(Complex.I * (2 * x)))‖ = 1 := by
    rw [show -(Complex.I * (2 * x : ℂ)) = ((-(2 * x) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [h1, one_mul]
  calc ‖Complex.exp (Complex.I * ((2 * x - 2 * Real.arctan x : ℝ) : ℂ)) - 1‖
      ≤ ‖(2 * x - 2 * Real.arctan x : ℝ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = 2 * |x - Real.arctan x| := by
        rw [Real.norm_eq_abs, show 2 * x - 2 * Real.arctan x = 2 * (x - Real.arctan x) by ring,
          abs_mul, abs_two]
    _ ≤ 2 * (|x| ^ 3 / 3) := by gcongr; exact abs_sub_arctan x
    _ = |2 * x| ^ 3 / 12 := by rw [abs_mul, abs_two]; ring

end scalar

section cayleyM

variable {ι : Type} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℂ) (hK : K.IsHermitian) (c : ℝ)

private lemma one_add_ne (y : ℝ) : (1 + Complex.I * y : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

private lemma cay_diag :
    (1 - (Complex.I * (c : ℂ)) • K) * (1 + (Complex.I * (c : ℂ)) • K)⁻¹ =
      (hK.eigenvectorUnitary : Matrix ι ι ℂ) *
        diagonal (fun i => (1 - Complex.I * ((c * hK.eigenvalues i : ℝ) : ℂ)) *
          (1 + Complex.I * ((c * hK.eigenvalues i : ℝ) : ℂ))⁻¹) *
        star (hK.eigenvectorUnitary : Matrix ι ι ℂ) := by
  have h1 : (1 - (Complex.I * (c : ℂ)) • K) = (1 : ℂ) • (1 : Matrix ι ι ℂ) + (-(Complex.I * (c : ℂ))) • K := by
    rw [one_smul, neg_smul, sub_eq_add_neg]
  have h2 : (1 + (Complex.I * (c : ℂ)) • K) = (1 : ℂ) • (1 : Matrix ι ι ℂ) + (Complex.I * (c : ℂ)) • K := by
    rw [one_smul]
  rw [h1, h2, cj_lin K hK, cj_lin K hK, cj_inv K hK _ (fun i => by
    have := one_add_ne (c * hK.eigenvalues i)
    push_cast at this ⊢
    rwa [← mul_assoc] at this), cj_mul K hK]
  congr 2
  funext i
  push_cast
  ring

include hK in
private lemma cay_norm_le :
    ‖(1 - (Complex.I * (c : ℂ)) • K) * (1 + (Complex.I * (c : ℂ)) • K)⁻¹‖ ≤ 1 := by
  rw [cay_diag K hK c, cj_norm K hK, Matrix.l2_opNorm_diagonal]
  apply pi_norm_le_iff_of_nonneg zero_le_one |>.2
  intro i
  set y := c * hK.eigenvalues i
  rw [norm_mul, norm_inv]
  have e : ‖(1 - Complex.I * (y : ℂ))‖ = ‖(1 + Complex.I * (y : ℂ))‖ := by
    rw [← Complex.norm_conj]
    congr 1
    simp [map_sub, map_add, Complex.conj_ofReal]
  rw [e, mul_inv_cancel₀ (norm_ne_zero_iff.2 (one_add_ne y))]

include hK in
private lemma cay_exp_le :
    ‖(1 - (Complex.I * (c : ℂ)) • K) * (1 + (Complex.I * (c : ℂ)) • K)⁻¹ -
      NormedSpace.exp ((-(Complex.I * ((2 * c : ℝ) : ℂ))) • K)‖ ≤ (2 * |c| * ‖K‖) ^ 3 / 12 := by
  rw [cay_diag K hK c, cj_exp K hK, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub,
    cj_norm K hK, Matrix.l2_opNorm_diagonal]
  apply pi_norm_le_iff_of_nonneg (by positivity) |>.2
  intro i
  set y := c * hK.eigenvalues i with hy
  have e : Complex.exp (-(Complex.I * ((2 * c : ℝ) : ℂ)) * (hK.eigenvalues i : ℂ)) =
      Complex.exp (-(Complex.I * (2 * (y : ℂ)))) := by
    congr 1; rw [hy]; push_cast; ring
  rw [e]
  refine (cayley_scalar y).trans ?_
  have hb : |2 * y| ≤ 2 * |c| * ‖K‖ := by
    rw [hy, abs_mul, abs_mul, abs_two, mul_assoc]
    gcongr
    exact eig_le K hK i
  have h0 : 0 ≤ |2 * y| := abs_nonneg _
  have := pow_le_pow_left₀ h0 hb 3
  linarith

end cayleyM

section ode
open Set

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Local existence for the linear ODE `V' = -i A(t) V` on `[s, s + δ]`, `δ = 1/(2M+2)`. -/
private lemma local_exist (A : ℝ → Mat ι) (hA : Continuous A) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ t, ‖A t‖ ≤ M) (s : ℝ) (x₀ : Mat ι) :
    ∃ V : ℝ → Mat ι, V s = x₀ ∧ ∀ t ∈ Icc s (s + 1 / (2 * M + 2)),
      HasDerivWithinAt V ((-Complex.I) • (A t * V t)) (Icc s (s + 1 / (2 * M + 2))) t := by
  set δ := 1 / (2 * M + 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hs : s ∈ Icc s (s + δ) := ⟨le_rfl, by linarith⟩
  set f : ℝ → Mat ι → Mat ι := fun t x => (-Complex.I) • (A t * x) with hf
  have hlip : ∀ t, ∀ x y : Mat ι, dist (f t x) (f t y) ≤ M * dist x y := by
    intro t x y
    rw [dist_eq_norm, dist_eq_norm]
    simp only [hf]
    rw [← smul_sub, norm_smul, ← Matrix.mul_sub]
    have : ‖(-Complex.I)‖ = 1 := by simp
    rw [this, one_mul]
    calc ‖A t * (x - y)‖ ≤ ‖A t‖ * ‖x - y‖ := norm_mul_le _ _
      _ ≤ M * ‖x - y‖ := by gcongr; exact hM t
  have hP : IsPicardLindelof f (⟨s, hs⟩ : Icc s (s + δ)) x₀ ⟨‖x₀‖ + 1, by positivity⟩ 0
      ⟨M * (2 * ‖x₀‖ + 1), by positivity⟩ ⟨M, hM0⟩ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t _
      apply LipschitzOnWith.of_dist_le_mul
      intro x _ y _
      exact hlip t x y
    · intro x _
      apply Continuous.continuousOn
      simp only [hf]
      exact (hA.mul continuous_const).const_smul (-Complex.I)
    · intro t _ x hx
      show ‖(-Complex.I) • (A t * x)‖ ≤ M * (2 * ‖x₀‖ + 1)
      rw [norm_smul]
      have : ‖(-Complex.I)‖ = 1 := by simp
      rw [this, one_mul]
      have hx' : ‖x‖ ≤ ‖x₀‖ + (‖x₀‖ + 1) := by
        have : dist x x₀ ≤ ‖x₀‖ + 1 := Metric.mem_closedBall.1 hx
        calc ‖x‖ = ‖x₀ + (x - x₀)‖ := by rw [add_sub_cancel]
          _ ≤ ‖x₀‖ + ‖x - x₀‖ := norm_add_le _ _
          _ ≤ ‖x₀‖ + (‖x₀‖ + 1) := by rw [← dist_eq_norm]; linarith
      calc ‖A t * x‖ ≤ ‖A t‖ * ‖x‖ := norm_mul_le _ _
        _ ≤ M * (‖x₀‖ + (‖x₀‖ + 1)) := by
            apply mul_le_mul (hM t) hx' (norm_nonneg _) hM0
        _ = M * (2 * ‖x₀‖ + 1) := by ring
    · have h1 : max (s + δ - s) (s - s) = δ := by
        rw [show s + δ - s = δ by ring, sub_self]; exact max_eq_left hδ0.le
      simp only [NNReal.coe_zero, sub_zero, h1]
      show M * (2 * ‖x₀‖ + 1) * δ ≤ ‖x₀‖ + 1
      rw [hδ, mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg x₀]
  obtain ⟨V, hV0, hV⟩ := hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨V, hV0, hV⟩


private lemma glue_step (A : ℝ → Mat ι) (b δ : ℝ) (hb : 0 ≤ b) (hδ : 0 ≤ δ) (U V : ℝ → Mat ι)
    (hU : ∀ t ∈ Icc 0 b, HasDerivWithinAt U ((-Complex.I) • (A t * U t)) (Icc 0 b) t)
    (hV : ∀ t ∈ Icc b (b + δ), HasDerivWithinAt V ((-Complex.I) • (A t * V t)) (Icc b (b + δ)) t)
    (hUV : V b = U b) :
    ∀ t ∈ Icc 0 (b + δ), HasDerivWithinAt (fun t => if t ≤ b then U t else V t)
      ((-Complex.I) • (A t * (if t ≤ b then U t else V t))) (Icc 0 (b + δ)) t := by
  intro t ht
  set W : ℝ → Mat ι := fun t => if t ≤ b then U t else V t with hW
  have hset : Icc 0 (b + δ) = Icc 0 b ∪ Icc b (b + δ) :=
    (Icc_union_Icc_eq_Icc hb (by linarith)).symm
  rw [hset]
  apply HasDerivWithinAt.union
  · by_cases htb : t ≤ b
    · have hEq : EqOn W U (Icc 0 b) := by
        intro y hy; simp [hW, hy.2]
      have := (hU t ⟨ht.1, htb⟩).congr_of_mem hEq ⟨ht.1, htb⟩
      simpa [hW, htb] using this
    · apply HasFDerivWithinAt.of_notMem_closure
      rw [closure_Icc]
      intro h; exact htb h.2
  · by_cases htb : b ≤ t
    · have hEq : EqOn W V (Icc b (b + δ)) := by
        intro y hy
        by_cases hyb : y ≤ b
        · have : y = b := le_antisymm hyb hy.1
          subst this; simp [hW, hUV]
        · simp [hW, hyb]
      have := (hV t ⟨htb, ht.2⟩).congr_of_mem hEq ⟨htb, ht.2⟩
      have hWt : W t = V t := hEq ⟨htb, ht.2⟩
      rw [show (if t ≤ b then U t else V t) = W t from rfl, hWt]
      exact this
    · apply HasFDerivWithinAt.of_notMem_closure
      rw [closure_Icc]
      intro h; exact htb h.1

private lemma global_exist (A : ℝ → Mat ι) (hA : Continuous A) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ t, ‖A t‖ ≤ M) (T : ℝ) (hT : 0 ≤ T) :
    ∃ U : ℝ → Mat ι, U 0 = 1 ∧ ∀ t ∈ Icc 0 T,
      HasDerivWithinAt U ((-Complex.I) • (A t * U t)) (Icc 0 T) t := by
  set δ := 1 / (2 * M + 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have key : ∀ k : ℕ, ∃ U : ℝ → Mat ι, U 0 = 1 ∧ ∀ t ∈ Icc 0 ((k + 1 : ℝ) * δ),
      HasDerivWithinAt U ((-Complex.I) • (A t * U t)) (Icc 0 ((k + 1 : ℝ) * δ)) t := by
    intro k
    induction k with
    | zero =>
      obtain ⟨V, hV0, hV⟩ := local_exist A hA M hM0 hM 0 1
      refine ⟨V, hV0, ?_⟩
      have : ((0 : ℕ) + 1 : ℝ) * δ = 0 + 1 / (2 * M + 2) := by simp [hδ]
      rw [this]
      exact hV
    | succ k ih =>
      obtain ⟨U, hU0, hU⟩ := ih
      set b := ((k : ℝ) + 1) * δ with hb
      have hb0 : 0 ≤ b := by positivity
      obtain ⟨V, hV0, hV⟩ := local_exist A hA M hM0 hM b (U b)
      refine ⟨fun t => if t ≤ b then U t else V t, by simp [hb0, hU0], ?_⟩
      have hk : (((k + 1 : ℕ) : ℝ) + 1) * δ = b + 1 / (2 * M + 2) := by
        rw [hb, hδ]; push_cast; ring
      rw [hk]
      exact glue_step A b _ hb0 (by positivity) U V hU hV hV0
  obtain ⟨k, hk⟩ := exists_nat_ge (T / δ)
  obtain ⟨U, hU0, hU⟩ := key k
  have hTk : T ≤ (k + 1 : ℝ) * δ := by
    rw [div_le_iff₀ hδ0] at hk
    nlinarith
  refine ⟨U, hU0, fun t ht => ?_⟩
  exact (hU t ⟨ht.1, ht.2.trans hTk⟩).mono (Icc_subset_Icc le_rfl hTk)

end ode

section prop
open Set

variable {n : ℕ}

private lemma propagator_isProp (H : ℝ → Mat (Bits n)) (T : ℝ) (hT : 0 < T)
    (hHc : ContinuousOn H (Icc 0 T)) : IsPropagator H (propagator H T) T := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) T)).exists_bound_of_continuousOn hHc
  set M := max C 0
  have hM0 : 0 ≤ M := le_max_right _ _
  set A : ℝ → Mat (Bits n) := fun t => H (projIcc 0 T hT.le t) with hAdef
  have hA : Continuous A :=
    hHc.comp_continuous (continuous_subtype_val.comp continuous_projIcc) (fun t => (projIcc 0 T hT.le t).2)
  have hAM : ∀ t, ‖A t‖ ≤ M := fun t => (hC _ (projIcc 0 T hT.le t).2).trans (le_max_left _ _)
  have hAH : ∀ t ∈ Icc 0 T, A t = H t := by
    intro t ht
    simp only [hAdef, projIcc_of_mem hT.le ht]
  obtain ⟨U, hU0, hU⟩ := global_exist A hA M hM0 hAM T hT.le
  have hUp : IsPropagator H U T := by
    refine ⟨hU0, fun t ht => (hU t ht).continuousWithinAt, fun t ht => ?_⟩
    rw [← hAH t ht]
    exact hU t ht
  unfold propagator
  rw [if_neg hT.ne']
  exact Classical.epsilon_spec (p := fun U => IsPropagator H U T) ⟨U, hUp⟩

private lemma prop_unitary (H : ℝ → Mat (Bits n)) (T : ℝ) (hT : 0 ≤ T)
    (hHerm : ∀ t ∈ Icc 0 T, (H t).IsHermitian) (P : ℝ → Mat (Bits n)) (hP : IsPropagator H P T) :
    ∀ t ∈ Icc 0 T, star (P t) * P t = 1 := by
  obtain ⟨hP0, _, hPd⟩ := hP
  set V : ℝ → Mat (Bits n) := fun t => star (P t) * P t with hV
  have hVd : ∀ t ∈ Icc 0 T, HasDerivWithinAt V 0 (Icc 0 T) t := by
    intro t ht
    have h1 := ((hPd t ht).star).mul (hPd t ht)
    have hH : star (H t) = H t := (hHerm t ht).eq
    have : star ((-Complex.I) • (H t * P t)) * P t + star (P t) * ((-Complex.I) • (H t * P t)) = 0 := by
      rw [star_smul, star_mul, hH]
      simp only [star_neg, Complex.star_def, Complex.conj_I, neg_neg]
      rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, neg_smul, add_neg_cancel]
    rw [this] at h1
    exact h1
  intro t ht
  have hb := norm_image_sub_le_of_norm_deriv_le_segment' (f := V) (f' := fun _ => (0 : Mat (Bits n)))
    (C := 0) (fun x hx => (hVd x ⟨hx.1, hx.2.trans ht.2⟩).mono (Icc_subset_Icc le_rfl ht.2))
    (fun x _ => by simp) t ⟨ht.1, le_rfl⟩
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hb
  rw [show V t = star (P t) * P t from rfl] at hb
  rw [hb]
  simp [hV, hP0]

private lemma prop_norm_le (P : Mat (Bits n)) (h : star P * P = 1) : ‖P‖ ≤ 1 := by
  have h1 : ‖P‖ * ‖P‖ = 1 := by
    rw [← CStarRing.norm_star_mul_self, h, norm_one]
  nlinarith [norm_nonneg P]

end prop

section bound
open Set

variable {n : ℕ}

private lemma prop_bound (H : ℝ → Mat (Bits n)) (T : ℝ) (hT : 0 < T)
    (hHc : ContinuousOn H (Icc 0 T)) (hHerm : ∀ t ∈ Icc 0 T, (H t).IsHermitian)
    (P : ℝ → Mat (Bits n)) (hP : IsPropagator H P T) :
    ‖P T - 1‖ ≤ ∫ t in (0 : ℝ)..T, ‖H t‖ := by
  have hPc : ContinuousOn P (Icc 0 T) := hP.2.1
  have hP' : ContinuousOn (fun t => (-Complex.I) • (H t * P t)) (Icc 0 T) :=
    ContinuousOn.const_smul (g := fun t => H t * P t) (hHc.mul hPc) (-Complex.I)
  have hFTC : ∫ t in (0 : ℝ)..T, (-Complex.I) • (H t * P t) = P T - P 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT.le hPc
      (fun x hx => ((hP.2.2 x (Ioo_subset_Icc_self hx)).hasDerivAt
        (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt)
      (hP'.intervalIntegrable_of_Icc hT.le)
  have hU := prop_unitary H T hT.le hHerm P hP
  rw [← hP.1, ← hFTC]
  calc ‖∫ t in (0 : ℝ)..T, (-Complex.I) • (H t * P t)‖
      ≤ ∫ t in (0 : ℝ)..T, ‖(-Complex.I) • (H t * P t)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hT.le
    _ ≤ ∫ t in (0 : ℝ)..T, ‖H t‖ := by
        apply intervalIntegral.integral_mono_on hT.le
        · exact hP'.norm.intervalIntegrable_of_Icc hT.le
        · exact hHc.norm.intervalIntegrable_of_Icc hT.le
        · intro t ht
          rw [norm_smul]
          have : ‖(-Complex.I)‖ = 1 := by simp
          rw [this, one_mul]
          calc ‖H t * P t‖ ≤ ‖H t‖ * ‖P t‖ := norm_mul_le _ _
            _ ≤ ‖H t‖ * 1 := by
                gcongr
                exact prop_norm_le (P t) (hU t ht)
            _ = ‖H t‖ := mul_one _

end bound


section duhamel
open Set

variable {n : ℕ}

private lemma exp_skew_unitary (X : Mat (Bits n)) (hX : star X = -X) (s : ℝ) :
    star (NormedSpace.exp (s • X)) * NormedSpace.exp (s • X) = 1 ∧
      NormedSpace.exp (s • X) * star (NormedSpace.exp (s • X)) = 1 := by
  have hs : star (NormedSpace.exp (s • X)) = NormedSpace.exp (-(s • X)) := by
    rw [show star (NormedSpace.exp (s • X)) = (NormedSpace.exp (s • X)).conjTranspose from rfl,
      ← Matrix.exp_conjTranspose]
    congr 1
    rw [show (s • X).conjTranspose = star (s • X) from rfl, star_smul, hX, smul_neg]
    simp
  rw [hs]
  constructor
  · rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl (s • X)).neg_left), neg_add_cancel,
      NormedSpace.exp_zero]
  · rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl (s • X)).neg_right), add_neg_cancel,
      NormedSpace.exp_zero]

private lemma norm_le_one_of_unitary (M : Mat (Bits n)) (h : star M * M = 1) : ‖M‖ ≤ 1 :=
  prop_norm_le M h

private lemma duhamel (H : ℝ → Mat (Bits n)) (T : ℝ) (hHc : ContinuousOn H (Icc 0 T))
    (hHerm : ∀ t ∈ Icc 0 T, (H t).IsHermitian) (P : ℝ → Mat (Bits n)) (hP : IsPropagator H P T)
    (a b β : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hL : ∀ t ∈ Icc a b, ‖H t - H a‖ ≤ β * (t - a)) :
    ‖NormedSpace.exp ((-(Complex.I * ((b - a : ℝ) : ℂ))) • H a) - P b * star (P a)‖ ≤
      β * (b - a) ^ 2 / 2 := by
  have haT : a ∈ Icc 0 T := ⟨ha, hab.trans hb⟩
  have hUn := prop_unitary H T (ha.trans (hab.trans hb)) hHerm P hP
  set X : Mat (Bits n) := Complex.I • H a with hXdef
  have hX : star X = -X := by
    have hH : star (H a) = H a := (hHerm a haT).eq
    rw [hXdef, star_smul, hH]
    simp [Complex.conj_I]
  -- the auxiliary function
  set F : ℝ → Mat (Bits n) := fun t => NormedSpace.exp ((t - a) • X) * P t with hFdef
  set F' : ℝ → Mat (Bits n) := fun t =>
    NormedSpace.exp ((t - a) • X) * (Complex.I • ((H a - H t) * P t)) with hF'def
  have hexpd : ∀ t, HasDerivAt (fun t : ℝ => NormedSpace.exp ((t - a) • X))
      (NormedSpace.exp ((t - a) • X) * X) t := by
    intro t
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) X (t - a)
    have h2 := (hasDerivAt_id t).sub_const a
    have := h1.scomp t h2
    rw [one_smul] at this
    exact this
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  have hFd : ∀ t ∈ Icc a b, HasDerivWithinAt F (F' t) (Icc 0 T) t := by
    intro t ht
    have h1 := ((hexpd t).hasDerivWithinAt (s := Icc 0 T)).mul (hP.2.2 t (hsub ht))
    have e : NormedSpace.exp ((t - a) • X) * X * P t +
        NormedSpace.exp ((t - a) • X) * ((-Complex.I) • (H t * P t)) = F' t := by
      simp only [hF'def]
      rw [Matrix.mul_assoc, ← Matrix.mul_add]
      congr 1
      rw [hXdef, Matrix.smul_mul, sub_mul, smul_sub, neg_smul, ← sub_eq_add_neg]
    rw [← e]
    exact h1
  have hexpc : Continuous (fun t : ℝ => NormedSpace.exp ((t - a) • X)) :=
    continuous_iff_continuousAt.2 (fun t => (hexpd t).continuousAt)
  have hPc : ContinuousOn P (Icc a b) := hP.2.1.mono hsub
  have hHc' : ContinuousOn H (Icc a b) := hHc.mono hsub
  have hFc : ContinuousOn F (Icc a b) := hexpc.continuousOn.mul hPc
  have hF'c : ContinuousOn F' (Icc a b) := by
    apply hexpc.continuousOn.mul
    exact ContinuousOn.const_smul (g := fun t => (H a - H t) * P t)
      ((continuousOn_const.sub hHc').mul hPc) Complex.I
  have hFTC : ∫ t in a..b, F' t = F b - F a := by
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hFc
    · intro x hx
      have hx' : x ∈ Ioo 0 T := ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hb⟩
      exact ((hFd x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx'.1 hx'.2)).hasDerivWithinAt
    · exact hF'c.intervalIntegrable_of_Icc hab
  have hbound : ‖F b - F a‖ ≤ β * (b - a) ^ 2 / 2 := by
    rw [← hFTC]
    calc ‖∫ t in a..b, F' t‖ ≤ ∫ t in a..b, ‖F' t‖ := intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ t in a..b, β * (t - a) := by
          apply intervalIntegral.integral_mono_on hab (hF'c.norm.intervalIntegrable_of_Icc hab)
          · exact (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _
          · intro t ht
            simp only [hF'def]
            calc ‖NormedSpace.exp ((t - a) • X) * (Complex.I • ((H a - H t) * P t))‖
                ≤ ‖NormedSpace.exp ((t - a) • X)‖ * ‖Complex.I • ((H a - H t) * P t)‖ := norm_mul_le _ _
              _ ≤ 1 * (‖H a - H t‖ * ‖P t‖) := by
                  apply mul_le_mul (norm_le_one_of_unitary _ (exp_skew_unitary X hX (t - a)).1)
                    _ (norm_nonneg _) zero_le_one
                  rw [norm_smul, Complex.norm_I, one_mul]; exact norm_mul_le _ _
              _ ≤ 1 * (β * (t - a) * 1) := by
                  apply mul_le_mul_of_nonneg_left _ zero_le_one
                  apply mul_le_mul _ (norm_le_one_of_unitary _ (hUn t (hsub ht))) (norm_nonneg _)
                  · have := hL t ht
                    have h0 : 0 ≤ ‖H t - H a‖ := norm_nonneg _
                    linarith
                  · rw [norm_sub_rev]; exact hL t ht
              _ = β * (t - a) := by ring
      _ = β * (b - a) ^ 2 / 2 := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_comp_sub_right (fun x : ℝ => x) a, integral_id, sub_self]
          ring
  -- rewrite the frozen exponential
  have hE : (-(Complex.I * ((b - a : ℝ) : ℂ))) • H a = -((b - a) • X) := by
    rw [hXdef, ← Complex.coe_smul, smul_smul, ← neg_smul]
    congr 1
    ring
  rw [hE]
  have hPa : P a * star (P a) = 1 := mul_eq_one_comm.mp (hUn a haT)
  have hEE : NormedSpace.exp (-((b - a) • X)) * NormedSpace.exp ((b - a) • X) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl ((b - a) • X)).neg_left), neg_add_cancel,
      NormedSpace.exp_zero]
  have hFa : F a = P a := by simp [hFdef]
  have hkey : NormedSpace.exp (-((b - a) • X)) - P b * star (P a) =
      NormedSpace.exp (-((b - a) • X)) * (F a - F b) * star (P a) := by
    rw [hFa]
    simp only [hFdef]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hPa, Matrix.mul_one, ← Matrix.mul_assoc,
      hEE, Matrix.one_mul]
  rw [hkey]
  have hEn : ‖NormedSpace.exp (-((b - a) • X))‖ ≤ 1 := by
    rw [← neg_smul]
    exact norm_le_one_of_unitary _ (exp_skew_unitary X hX (-(b - a))).1
  have hPn : ‖star (P a)‖ ≤ 1 := by
    rw [norm_star]; exact norm_le_one_of_unitary _ (hUn a haT)
  calc ‖NormedSpace.exp (-((b - a) • X)) * (F a - F b) * star (P a)‖
      ≤ ‖NormedSpace.exp (-((b - a) • X))‖ * ‖F a - F b‖ * ‖star (P a)‖ := by
        refine (norm_mul_le _ _).trans ?_
        gcongr
        exact norm_mul_le _ _
    _ ≤ 1 * ‖F a - F b‖ * 1 := by gcongr
    _ = ‖F b - F a‖ := by rw [one_mul, mul_one, norm_sub_rev]
    _ ≤ β * (b - a) ^ 2 / 2 := hbound

end duhamel

section tele
open Set

variable {n : ℕ}

private lemma prefix_succ (H : ℝ → Mat (Bits n)) (α T : ℝ) (J k : ℕ) :
    cayleyPrefix H α T J (k + 1) =
      cayley α (stepWeight α T J) (H (grid J T k)) * cayleyPrefix H α T J k := by
  unfold cayleyPrefix
  rw [List.range_succ, List.map_append, List.foldl_append]
  simp

private lemma prefix_zero (H : ℝ → Mat (Bits n)) (α T : ℝ) (J : ℕ) :
    cayleyPrefix H α T J 0 = 1 := by
  simp [cayleyPrefix]

private lemma tele (H : ℝ → Mat (Bits n)) (α β T : ℝ) (hα : 0 < α) (hβ : 0 ≤ β) (hT : 0 < T)
    (hH : IsHamiltonian H α β T) (J : ℕ) (hJ : 0 < J) :
    ∀ k : ℕ, k ≤ J → ‖cayleyPrefix H α T J k - propagator H T (grid J T k)‖ ≤
      k * (β * (T / J) ^ 2 / 2 + (α * (T / J)) ^ 3 / 12) := by
  have hHc : ContinuousOn H (Icc 0 T) := by
    have : LipschitzOnWith (Real.toNNReal β) H (Icc 0 T) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      rw [dist_eq_norm, Real.dist_eq]
      calc ‖H x - H y‖ = opNorm (H x - H y) := rfl
        _ ≤ β * |x - y| := hH.2 y hy x hx
        _ ≤ (Real.toNNReal β : ℝ) * |x - y| := by
            gcongr
            exact Real.le_coe_toNNReal β
    exact this.continuousOn
  have hHerm : ∀ t ∈ Icc 0 T, (H t).IsHermitian := fun t ht => (hH.1 t ht).1
  have hP := propagator_isProp H T hT hHc
  have hUn := prop_unitary H T hT.le hHerm _ hP
  set P := propagator H T with hPdef
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ
  set δ := T / J with hδ
  have hδ0 : 0 < δ := div_pos hT hJpos
  have hgrid : ∀ k : ℕ, grid J T k = k * δ := by
    intro k; simp only [grid, hδ]; ring
  have hgridmem : ∀ k : ℕ, k ≤ J → grid J T k ∈ Icc 0 T := by
    intro k hk
    rw [hgrid]
    constructor
    · positivity
    · rw [hδ, ← mul_div_assoc, div_le_iff₀ hJpos]
      have : (k : ℝ) ≤ J := by exact_mod_cast hk
      nlinarith
  have hc : stepWeight α T J / (2 * α) = δ / 2 := by
    simp only [stepWeight, hδ]; field_simp
  intro k
  induction k with
  | zero =>
    intro _
    rw [prefix_zero, show grid J T 0 = 0 by simp [grid], hP.1]
    simp
  | succ k ih =>
    intro hk
    have hk' : k ≤ J := Nat.le_of_succ_le hk
    have ihk := ih hk'
    set tk := grid J T k with htk
    set tk1 := grid J T (k + 1) with htk1
    have htkm := hgridmem k hk'
    have htk1m := hgridmem (k + 1) hk
    have hstep : tk1 - tk = δ := by
      rw [htk1, htk, hgrid, hgrid]; push_cast; ring
    set C := cayley α (stepWeight α T J) (H tk) with hC
    have hCdef : C = (1 - (Complex.I * ((δ / 2 : ℝ) : ℂ)) • H tk) *
        (1 + (Complex.I * ((δ / 2 : ℝ) : ℂ)) • H tk)⁻¹ := by
      rw [hC, cayley, hc]
    have hCn : ‖C‖ ≤ 1 := by rw [hCdef]; exact cay_norm_le _ (hHerm tk htkm) _
    have hCE := cay_exp_le _ (hHerm tk htkm) (δ / 2)
    rw [← hCdef] at hCE
    have hHtk : ‖H tk‖ ≤ α := (hH.1 tk htkm).2
    have hCE' : ‖C - NormedSpace.exp ((-(Complex.I * ((tk1 - tk : ℝ) : ℂ))) • H tk)‖ ≤
        (α * δ) ^ 3 / 12 := by
      rw [hstep, show δ = 2 * (δ / 2) by ring]
      refine hCE.trans ?_
      have : 2 * |δ / 2| * ‖H tk‖ ≤ α * (2 * (δ / 2)) := by
        rw [abs_of_pos (by positivity)]
        nlinarith [norm_nonneg (H tk)]
      have h0 : 0 ≤ 2 * |δ / 2| * ‖H tk‖ := by positivity
      have := pow_le_pow_left₀ h0 this 3
      linarith
    have hEV := duhamel H T hHc hHerm P hP tk tk1 β htkm.1 (by linarith) htk1m.2 (by
      intro t ht
      have := hH.2 tk htkm t ⟨htkm.1.trans ht.1, ht.2.trans htk1m.2⟩
      rw [abs_of_nonneg (by linarith [ht.1])] at this
      exact this)
    rw [hstep] at hEV
    have hPtk : star (P tk) * P tk = 1 := hUn tk htkm
    have hdec : cayleyPrefix H α T J (k + 1) - P tk1 =
        C * (cayleyPrefix H α T J k - P tk) + (C - P tk1 * star (P tk)) * P tk := by
      rw [prefix_succ, ← hC]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc (P tk1), hPtk, Matrix.mul_one]
      abel
    rw [hdec]
    have hPn : ‖P tk‖ ≤ 1 := prop_norm_le _ hPtk
    have hCV : ‖C - P tk1 * star (P tk)‖ ≤ β * δ ^ 2 / 2 + (α * δ) ^ 3 / 12 := by
      have := norm_sub_le_norm_sub_add_norm_sub C
        (NormedSpace.exp ((-(Complex.I * ((tk1 - tk : ℝ) : ℂ))) • H tk)) (P tk1 * star (P tk))
      rw [hstep] at this hCE'
      linarith
    calc ‖C * (cayleyPrefix H α T J k - P tk) + (C - P tk1 * star (P tk)) * P tk‖
        ≤ ‖C‖ * ‖cayleyPrefix H α T J k - P tk‖ + ‖C - P tk1 * star (P tk)‖ * ‖P tk‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ 1 * (k * (β * δ ^ 2 / 2 + (α * δ) ^ 3 / 12)) +
            (β * δ ^ 2 / 2 + (α * δ) ^ 3 / 12) * 1 := by
          have h0 : 0 ≤ β * δ ^ 2 / 2 + (α * δ) ^ 3 / 12 :=
            add_nonneg (div_nonneg (mul_nonneg hβ (sq_nonneg δ)) (by norm_num))
              (div_nonneg (pow_nonneg (mul_nonneg hα.le hδ0.le) 3) (by norm_num))
          gcongr
      _ = ((k + 1 : ℕ) : ℝ) * (β * δ ^ 2 / 2 + (α * δ) ^ 3 / 12) := by push_cast; ring

end tele

/-- §4.1, eq. (15), p.13, with all standing assumptions of (7) and §4.1. -/
theorem solution {n : ℕ} (m : ℕ) (H : ℝ → Mat (Bits n)) (α β T : ℝ)
    (hα : 0 < α) (hβ : 0 ≤ β) (hT : 0 < T) (hH : IsHamiltonian H α β T)
    (hw : stepWeight α T (2^m) ≤ 1) :
    opNorm (cayleyProduct H α T (2^m) - propagator H T T) ≤
      β*T^2/(2*(2^m : ℕ)) + (α*T)^3/(12*(2^m : ℕ)^2) := by
  have hJ : 0 < 2 ^ m := by positivity
  have h := tele H α β T hα hβ hT hH (2 ^ m) hJ (2 ^ m) le_rfl
  have hJr : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hJ
  have hgT : grid (2 ^ m) T (2 ^ m) = T := by
    unfold grid
    field_simp
  rw [hgT] at h
  unfold opNorm cayleyProduct
  refine h.trans (le_of_eq ?_)
  field_simp
