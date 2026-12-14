-- Prove2me | solution 1 for NotMicrocrypt.lemma_6_9
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:32:10.996653+00:00
-- url     : https://prove2.me/submissions/48df910a-734f-47ca-940b-d91bbe356a34

import Mathlib
import Definitions.hex_6c.hex_4b.Def_NotMicrocrypt_Dist
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory QAdvFew.PoQOracle.Supplement NotMicrocrypt

noncomputable section
namespace ProjectionMoments

open Matrix NormedSpace
open scoped Matrix.Norms.Operator

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev UG (n : ℕ) := Matrix.unitaryGroup (Fin n) ℂ

variable {n : ℕ}

private lemma int_cont {f : UG n → ℂ} (hf : Continuous f) :
    Integrable f (haarU (Fin n)) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

-- A derivative along a left translation has mean zero. Compactness gives the
-- uniform bound needed to differentiate under the integral.
private lemma mean_deriv (g : ℝ → UG n) (f d : UG n → ℂ)
    (hf : Continuous f) (hd : Continuous d)
    (h : ∀ (U : UG n) (t : ℝ), HasDerivAt (fun s => f (g s * U)) (d (g t * U)) t) :
    ∫ U, d U ∂(haarU (Fin n)) = 0 := by
  let : (haarU (Fin n)).IsMulLeftInvariant := by unfold haarU; infer_instance
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hd.continuousOn
  have hc (t : ℝ) : Continuous (fun U => f (g t * U)) :=
    hf.comp (continuous_const.mul continuous_id)
  have h' := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t U => f (g t * U)) (F' := fun t U => d (g t * U))
    (bound := fun _ => C) (x₀ := (0 : ℝ)) Filter.univ_mem
    (Filter.Eventually.of_forall fun t => (hc t).aestronglyMeasurable)
    (int_cont (hc 0))
    (hd.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun U t _ => hC (g t * U) (Set.mem_univ _))
    (integrable_const C) (Filter.Eventually.of_forall fun U t _ => h U t)).2
  simp_rw [integral_mul_left_eq_self] at h'
  exact h'.unique (hasDerivAt_const _ _)

private def state (v : Fin n → ℂ) (U : UG n) : Mat n :=
  U.1 * vecMulVec v (star v) * star U.1

private lemma state_cont (v : Fin n → ℂ) : Continuous (state v) := by
  unfold state
  fun_prop

private lemma state_eq (v : Fin n → ℂ) (U : UG n) :
    state v U = vecMulVec (U.1 *ᵥ v) (star (U.1 *ᵥ v)) := by
  rw [state, mul_vecMulVec, vecMulVec_mul, star_eq_conjTranspose, star_mulVec]

private lemma state_mul (v : Fin n → ℂ) (V U : UG n) :
    state v (V * U) = V.1 * state v U * star V.1 := by
  change V.1 * U.1 * vecMulVec v (star v) * star (V.1 * U.1) = _
  simp only [state, star_mul, Matrix.mul_assoc]

private def flow (A : Mat n) (hA : star A = -A) (t : ℝ) : UG n :=
  ⟨exp (t • A), by
    rw [mem_unitaryGroup_iff', star_exp, star_smul, star_trivial, hA, smul_neg,
      ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • A)).neg_left,
      neg_add_cancel, exp_zero]⟩

private lemma state_deriv (v : Fin n → ℂ) (A : Mat n) (hA : star A = -A)
    (U : UG n) (t : ℝ) :
    HasDerivAt (fun s => state v (flow A hA s * U))
      (A * state v (flow A hA t * U) - state v (flow A hA t * U) * A) t := by
  have he (s : ℝ) : state v (flow A hA s * U) =
      exp (s • A) * state v U * exp (s • (-A)) := by
    rw [state_mul]
    change exp (s • A) * state v U * star (exp (s • A)) = _
    rw [star_exp, star_smul, star_trivial, hA]
  simp_rw [he]
  have h := ((hasDerivAt_exp_smul_const' A t).mul_const (state v U)).fun_mul
    (hasDerivAt_exp_smul_const (-A) t)
  simpa only [Matrix.mul_assoc, mul_neg, sub_eq_add_neg] using! h

-- Formal directional derivative of (P X)ᵢⱼ tr(P X)^k along X ↦ [A,X].
private def response (P A : Mat n) (i j : Fin n) (k : ℕ) (X : Mat n) : ℂ :=
  (P * (A * X - X * A)) i j * (P * X).trace ^ k +
    (P * X) i j * ((k : ℂ) * (P * X).trace ^ (k - 1) * (P * (A * X - X * A)).trace)

private lemma response_cont (P A : Mat n) (i j : Fin n) (k : ℕ) :
    Continuous (response P A i j k) := by
  unfold response
  fun_prop

private lemma mean_skew (v : Fin n → ℂ) (P A : Mat n) (hA : star A = -A)
    (i j : Fin n) (k : ℕ) :
    ∫ U, response P A i j k (state v U) ∂(haarU (Fin n)) = 0 := by
  refine mean_deriv (flow A hA)
    (fun U => (P * state v U) i j * (P * state v U).trace ^ k) _
    ?_ ((response_cont P A i j k).comp (state_cont v)) ?_
  · have := state_cont v
    fun_prop
  intro U t
  have h := (state_deriv v A hA U t).const_mul P
  have h₁ := (entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h
  have h₂ := (traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h
  exact h₁.fun_mul (h₂.fun_pow k)

private lemma response_add (P A B : Mat n) (i j : Fin n) (k : ℕ) (X : Mat n) :
    response P (A + B) i j k X = response P A i j k X + response P B i j k X := by
  have he : (A + B) * X - X * (A + B) = (A * X - X * A) + (B * X - X * B) := by
    rw [Matrix.add_mul, Matrix.mul_add]
    abel
  unfold response
  rw [he, Matrix.mul_add, Matrix.add_apply, trace_add]
  ring

private lemma response_smul (P A : Mat n) (i j : Fin n) (k : ℕ) (X : Mat n) (z : ℂ) :
    response P (z • A) i j k X = z * response P A i j k X := by
  simp only [response, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Matrix.smul_apply,
    trace_smul, smul_eq_mul]
  ring

-- Complex linearity extends the identity from skew-Hermitian matrices to
-- arbitrary matrix directions, in particular to the matrix units.
private lemma mean_response (v : Fin n → ℂ) (P A : Mat n) (i j : Fin n) (k : ℕ) :
    ∫ U, response P A i j k (state v U) ∂(haarU (Fin n)) = 0 := by
  let B := A - star A
  let C := Complex.I • (A + star A)
  have hB : star B = -B := by simp [B]
  have hC : star C = -C := by
    unfold C
    rw [star_smul, star_add, star_star,
      show star Complex.I = -Complex.I from Complex.conj_I, neg_smul, add_comm]
  have hAC : A + A = B + (-Complex.I) • C := by
    dsimp [B, C]
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    abel
  have hi (D : Mat n) : Integrable (fun U => response P D i j k (state v U))
      (haarU (Fin n)) := int_cont ((response_cont P D i j k).comp (state_cont v))
  have h : ∫ U, response P (A + A) i j k (state v U) ∂(haarU (Fin n)) = 0 := by
    rw [hAC]
    simp_rw [response_add, response_smul]
    rw [integral_add (hi B) ((hi C).const_mul _), integral_const_mul,
      mean_skew v P B hB, mean_skew v P C hC, mul_zero, add_zero]
  simp_rw [response_add] at h
  rw [integral_add (hi A) (hi A)] at h
  linear_combination h / 2

private lemma response_single (P X : Mat n) (i j : Fin n) (k : ℕ) :
    response P (single i j 1) i j k X =
      (P i i * X j j - (P * X) i i) * (P * X).trace ^ k +
      ((k : ℂ) * (P * X).trace ^ (k - 1)) * ((P * X) i j * (X * P - P * X) j i) := by
  have h : (P * (single i j (1 : ℂ) * X)) i j = P i i * X j j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [single_mul_apply_same, one_mul]
    · intro b _ hb
      rw [single_mul_apply_of_ne _ _ _ _ _ hb, mul_zero]
    · simp
  have ht : (P * (single i j (1 : ℂ) * X)).trace = (X * P) j i := by
    rw [trace_mul_cycle', ← Matrix.mul_assoc, trace_mul_comm, trace_single_mul, one_smul]
  unfold response
  rw [Matrix.mul_sub, ← Matrix.mul_assoc P X, Matrix.sub_apply, h,
    mul_single_apply_same, mul_one, trace_sub, ht, trace_mul_comm (P * X),
    trace_single_mul, one_smul, Matrix.sub_apply]
  ring

private lemma sum_response (P X : Mat n) (k : ℕ) :
    ∑ i, ∑ j, response P (single i j 1) i j k X =
      (P.trace * X.trace - n * (P * X).trace) * (P * X).trace ^ k +
      ((k : ℂ) * (P * X).trace ^ (k - 1)) * (P * X * (X * P - P * X)).trace := by
  have h : ∑ i, ∑ j, (P i i * X j j - (P * X) i i) =
      P.trace * X.trace - n * (P * X).trace := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  simp only [response_single, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h]
  rfl

private lemma trace_state (v : Fin n → ℂ) (hv : v ⬝ᵥ star v = 1) (U : UG n) :
    (state v U).trace = 1 := by
  rw [state, trace_mul_cycle, mem_unitaryGroup_iff'.mp U.property,
    Matrix.one_mul, trace_vecMulVec, hv]

private lemma sandwich (v : Fin n → ℂ) (U : UG n) (B : Mat n) :
    state v U * (B * state v U) = (B * state v U).trace • state v U := by
  rw [state_eq, mul_vecMulVec, vecMulVec_mul_vecMulVec, trace_vecMulVec,
    dotProduct_comm, vecMulVec_smul]

private lemma contraction (v : Fin n → ℂ) (hv : v ⬝ᵥ star v = 1) (U : UG n)
    (P : Mat n) (hP : P * P = P) :
    (P * state v U * (state v U * P - P * state v U)).trace =
    (P * state v U).trace - (P * state v U).trace ^ 2 := by
  have hx : state v U * state v U = state v U := by
    simpa only [Matrix.one_mul, trace_state v hv, one_smul] using sandwich v U 1
  rw [Matrix.mul_sub, trace_sub, ← Matrix.mul_assoc, Matrix.mul_assoc P _ (state v U),
    hx, trace_mul_cycle, hP, Matrix.mul_assoc P _ (P * state v U), sandwich,
    Matrix.mul_smul, trace_smul, smul_eq_mul, sq]

private lemma trace_rank (P : Mat n) (hP : P * P = P) : P.trace = (P.rank : ℂ) := by
  have h : IsIdempotentElem P.toLin' := by
    change P.toLin' ∘ₗ P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul, hP]
  rw [← trace_toLin'_eq, ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr h).trace]
  rfl

private lemma power_identity (q a b : ℂ) (k : ℕ) :
    (a - b * q) * q ^ k + ((k : ℂ) * q ^ (k - 1)) * (q - q ^ 2) =
      (a + k) * q ^ k - (b + k) * q ^ (k + 1) := by
  cases k with
  | zero => simp
  | succ k => simp only [Nat.succ_sub_one, pow_succ]; ring

private lemma recurrence (v : Fin n → ℂ) (hv : v ⬝ᵥ star v = 1)
    (P : Mat n) (hP : P * P = P) (k : ℕ) :
    ((n : ℂ) + k) * (∫ U, (P * state v U).trace ^ (k + 1) ∂(haarU (Fin n))) =
      ((P.rank : ℂ) + k) * (∫ U, (P * state v U).trace ^ k ∂(haarU (Fin n))) := by
  have hi (i j : Fin n) : Integrable
      (fun U => response P (single i j 1) i j k (state v U)) (haarU (Fin n)) :=
    int_cont ((response_cont _ _ _ _ _).comp (state_cont v))
  have hz : ∫ U, ∑ i, ∑ j, response P (single i j 1) i j k (state v U)
      ∂(haarU (Fin n)) = 0 := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
    apply Finset.sum_eq_zero
    intro i _
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    exact Finset.sum_eq_zero fun j _ => mean_response v P _ i j k
  have hc (l : ℕ) : Integrable (fun U => (P * state v U).trace ^ l) (haarU (Fin n)) := by
    apply int_cont
    have := state_cont v
    fun_prop
  simp_rw [sum_response, trace_state v hv, mul_one, trace_rank P hP,
    fun U => contraction v hv U P hP, power_identity] at hz
  rw [integral_sub ((hc k).const_mul _) ((hc (k + 1)).const_mul _),
    integral_const_mul, integral_const_mul, sub_eq_zero] at hz
  exact hz.symm

private lemma moment (hn : 0 < n) (v : Fin n → ℂ) (hv : v ⬝ᵥ star v = 1)
    (P : Mat n) (hP : P * P = P) (k : ℕ) :
    ∫ U, (P * state v U).trace ^ k ∂(haarU (Fin n)) =
      (P.rank.ascFactorial k : ℂ) / (n.ascFactorial k : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hnk : (n : ℂ) + k ≠ 0 := by exact_mod_cast Nat.ne_of_gt (by omega : 0 < n + k)
    calc
      _ = ((P.rank : ℂ) + k) * (∫ U, (P * state v U).trace ^ k ∂(haarU (Fin n))) /
          ((n : ℂ) + k) := by
        apply (eq_div_iff hnk).mpr
        rw [mul_comm]
        exact recurrence v hv P hP k
      _ = _ := by
        rw [ih, Nat.ascFactorial_succ, Nat.ascFactorial_succ]
        push_cast
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
        ring

private lemma norm_sq (w : Fin n → ℂ) : ((norm2 w ^ 2 : ℝ) : ℂ) = w ⬝ᵥ star w := by
  rw [norm2, Real.sq_sqrt (by positivity), Complex.ofReal_sum, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma projected_norm (v : Fin n → ℂ) (P : Mat n)
    (hP : P.IsHermitian ∧ P * P = P) (U : UG n) (k : ℕ) :
    ((norm2 (P *ᵥ (U.1 *ᵥ v)) ^ (2 * k) : ℝ) : ℂ) = (P * state v U).trace ^ k := by
  rw [pow_mul, Complex.ofReal_pow, norm_sq, state_eq, mul_vecMulVec, trace_vecMulVec]
  congr 1
  rw [dotProduct_comm, star_mulVec, hP.1.eq, ← dotProduct_mulVec, mulVec_mulVec, hP.2,
    dotProduct_comm]

private lemma rising_eq (a k : ℕ) : risingFact a k = (a.ascFactorial k : ℝ) := by
  simp [risingFact, Nat.ascFactorial_eq_prod_range]

private lemma choose_ratio (a b k : ℕ) :
    (Nat.choose (a + k - 1) k : ℝ) / (Nat.choose (b + k - 1) k : ℝ) =
      (a.ascFactorial k : ℝ) / (b.ascFactorial k : ℝ) := by
  rw [Nat.ascFactorial_eq_factorial_mul_choose', Nat.ascFactorial_eq_factorial_mul_choose']
  push_cast
  rw [mul_div_mul_left _ _ (by exact_mod_cast Nat.factorial_ne_zero k)]

end ProjectionMoments

open ProjectionMoments

theorem solution (N r : ℕ) (hr : 1 ≤ r) (hrN : r ≤ N) (Pr : Matrix (Fin N) (Fin N) ℂ)
    (hPr : Pr.IsHermitian ∧ Pr * Pr = Pr) (hrank : Pr.rank = r) (m : ℕ) (hm : 1 ≤ m) :
    ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        norm2 (Pr *ᵥ (U.1 *ᵥ fun i => if i.val = 0 then 1 else 0)) ^ (2 * m) ∂(haarU (Fin N)) =
      ((Nat.choose (r + m - 1) m : ℕ) : ℝ) / ((Nat.choose (N + m - 1) m : ℕ) : ℝ) ∧
    ((Nat.choose (r + m - 1) m : ℕ) : ℝ) / ((Nat.choose (N + m - 1) m : ℕ) : ℝ) =
      risingFact r m / risingFact N m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have hN : 0 < N := hr.trans hrN
  let v : Fin N → ℂ := fun i => if i.val = 0 then 1 else 0
  have hv : v ⬝ᵥ star v = 1 := by
    rw [dotProduct, Finset.sum_eq_single (⟨0, hN⟩ : Fin N)]
    · simp [v]
    · intro i _ hi
      have h : i.val ≠ 0 := fun e => hi (Fin.ext e)
      simp [v, h]
    · simp
  rw [choose_ratio, rising_eq, rising_eq]
  refine ⟨?_, rfl⟩
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
  rw [← hrank, ← moment hN v hv Pr hPr.2 (k + 1)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => projected_norm v Pr hPr U (k + 1))
