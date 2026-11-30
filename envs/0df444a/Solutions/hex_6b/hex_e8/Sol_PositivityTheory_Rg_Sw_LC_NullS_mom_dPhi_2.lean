-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.LC.NullS.mom_dPhi
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:21:45.182554+00:00
-- url     : https://prove2.me/submissions/c23496f3-354d-48ea-b1fe-8f2f46a12c3d

import Definitions.hex_9b.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_NullOperatorEvaluation
import Definitions.hex_23.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_PolyExpBound
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial MeasureTheory
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC PositivityTheory.Rg.Sw.LC.NullS
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC
variable {m n : ℕ}

lemma int1 (c : ℝ) (hc : 0 < c) (e : ℕ) :
    Integrable (fun z : ℂ => ‖z‖ ^ e * Real.exp (-(c * ‖z‖ ^ 2))) := by
  have hg : Integrable (fun z : ℂ => Real.exp (-(c/2) * ‖z‖ ^ 2)) := by
    have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ) (b := ((c/2 : ℝ) : ℂ))
      (by simp; linarith) 0 0
    refine h.norm.congr (Filter.Eventually.of_forall fun z => ?_)
    simp [Complex.norm_exp, ← Complex.ofReal_pow]
  refine (hg.const_mul (e.factorial * Real.exp (1/(2*c)))).mono' (by fun_prop) (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : ‖z‖ ^ e ≤ e.factorial * Real.exp ‖z‖ := by
    have := Real.pow_div_factorial_le_exp _ (norm_nonneg z) e
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have h2 : ‖z‖ ≤ 1/(2*c) + c/2 * ‖z‖^2 := by
    have h3 : 1/(2*c) + c/2 * ‖z‖^2 - ‖z‖ = (c*‖z‖ - 1)^2/(2*c) := by field_simp; ring
    have : 0 ≤ (c*‖z‖ - 1)^2/(2*c) := by positivity
    linarith
  calc ‖z‖ ^ e * Real.exp (-(c * ‖z‖ ^ 2)) ≤ (e.factorial * Real.exp ‖z‖) * Real.exp (-(c * ‖z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ e.factorial * Real.exp (1/(2*c)) * Real.exp (-(c/2) * ‖z‖ ^ 2) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        linarith

lemma intmono {m n : ℕ} (c : ℝ) (hc : 0 < c) (d : Fin m × Fin n × Bool →₀ ℕ) :
    Integrable (fun x : Fin m → Fin n → ℂ => ∏ a, ∏ i, ‖x a i‖ ^ (d (a,i,true) + d (a,i,false)) * Real.exp (-(c * ‖x a i‖ ^ 2))) := by
  refine MeasureTheory.Integrable.fintype_prod (f := fun a (y : Fin n → ℂ) => ∏ i, ‖y i‖ ^ (d (a,i,true) + d (a,i,false)) * Real.exp (-(c * ‖y i‖ ^ 2))) fun a => ?_
  exact MeasureTheory.Integrable.fintype_prod (f := fun i (z : ℂ) => ‖z‖ ^ (d (a,i,true) + d (a,i,false)) * Real.exp (-(c * ‖z‖ ^ 2))) fun i => int1 c hc _

lemma integ {m n : ℕ} (c : ℝ) (hc : 0 < c) (P : PX m n) :
    Integrable (fun x : Fin m → Fin n → ℂ => evX P x * gs c x) := by
  have key : ∀ (d : Fin m × Fin n × Bool →₀ ℕ) (a : ℂ),
      Integrable (fun x : Fin m → Fin n → ℂ => evX (monomial d a) x * gs c x) := by
    intro d a
    have hcont : Continuous (fun x : Fin m → Fin n → ℂ => evX (monomial d a) x * gs c x) := by
      unfold evX gs
      refine Continuous.mul ?_ (by fun_prop)
      simp only [eval_monomial, Finsupp.prod]
      refine continuous_const.mul (continuous_finsetProd _ fun k _ => Continuous.pow ?_ _)
      split <;> fun_prop
    refine ((intmono c hc d).const_mul ‖a‖).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => le_of_eq ?_)
    rw [norm_mul]
    unfold evX gs
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), norm_mul, norm_prod, Complex.norm_exp, mul_assoc]
    congr 1
    have e1 : ∀ k : Fin m × Fin n × Bool, ‖(if k.2.2 then star (x k.1 k.2.1) else x k.1 k.2.1) ^ d k‖ = ‖x k.1 k.2.1‖ ^ d k := by
      intro k; rw [norm_pow]; split <;> simp
    simp only [e1]
    rw [Fintype.prod_prod_type]
    simp only [Fintype.prod_prod_type, Fintype.prod_bool, Finset.prod_mul_distrib, ← pow_add, ← Real.exp_sum]
    congr 2
    simp [Finset.mul_sum, ← Complex.ofReal_pow, ← Complex.ofReal_sum]
  have : (fun x : Fin m → Fin n → ℂ => evX P x * gs c x) = fun x => ∑ d ∈ P.support, evX (monomial d (P.coeff d)) x * gs c x := by
    funext x
    rw [← Finset.sum_mul]
    congr 1
    unfold evX
    rw [← map_sum, ← P.as_sum]
  rw [this]
  exact integrable_finsetSum _ fun d _ => key d _

lemma madd {m n : ℕ} (c : ℝ) (hc : 0 < c) (P Q : PX m n) : mom c (P + Q) = mom c P + mom c Q := by
  unfold mom
  rw [← integral_add (integ c hc P) (integ c hc Q)]
  congr 1; funext x; simp [evX, add_mul]

lemma msub {m n : ℕ} (c : ℝ) (hc : 0 < c) (P Q : PX m n) : mom c (P - Q) = mom c P - mom c Q := by
  unfold mom
  rw [← integral_sub (integ c hc P) (integ c hc Q)]
  congr 1; funext x; simp [evX, sub_mul]

lemma dgs {m n : ℕ} (c : ℝ) (P : PX m n) (x v : Fin m → Fin n → ℂ) :
    ∃ L : (Fin m → Fin n → ℂ) →L[ℝ] ℂ, HasFDerivAt (fun y => evX P y * gs c y) L x ∧ L v = evX (Qv c P v) x * gs c x := by
  have hX : ∀ k : Fin m × Fin n × Bool, ∀ y : Fin m → Fin n → ℂ, (if k.2.2 then star (y k.1 k.2.1) else y k.1 k.2.1) = crd k y := by
    intro k y; unfold crd; split <;> simp
  have hev : ∀ R : PX m n, evX R = fun y => eval (fun k => crd k y) R := by
    intro R; funext y; unfold evX; simp only [hX]
  have dP : ∀ R : PX m n, HasFDerivAt (fun y => eval (fun k => crd k y) R) (∑ k, eval (fun k => crd k x) (pderiv k R) • crd k) x := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C a =>
      simp only [eval_C, pderiv_C, map_zero, zero_smul, Finset.sum_const_zero]
      exact hasFDerivAt_const a x
    | add p q hp hq =>
      simp only [map_add, add_smul, Finset.sum_add_distrib]
      exact hp.add hq
    | mul_X p j hp =>
      simp only [map_mul, eval_X]
      refine (hp.mul (crd j).hasFDerivAt).congr_fderiv ?_
      have h2 : ∀ i, eval (fun k => crd k x) (pderiv i (p * X j)) =
          eval (fun k => crd k x) (pderiv i p) * crd j x + (if i = j then eval (fun k => crd k x) p else 0) := by
        intro i
        rw [pderiv_mul, pderiv_X]
        by_cases h : i = j
        · subst h; simp
        · rw [Pi.single_eq_of_ne (Ne.symm h)]; simp [h]
      simp only [h2, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [add_comm, Finset.smul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]
  have hgs : gs (m := m) (n := n) c = fun y => Complex.exp (eval (fun k => crd k y) (Sg c)) := by
    funext y
    unfold gs
    congr 1
    unfold Sg
    simp only [map_mul, eval_C, map_sum, eval_X, ← hX]
    push_cast
    rw [← neg_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
    simp [← Complex.conj_mul']
  rw [hev P, hgs]
  refine ⟨_, (dP P).mul (dP (Sg c)).cexp, ?_⟩
  rw [hev]
  unfold Qv
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, map_sum, map_mul, map_add, eval_C]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma mq {m n : ℕ} (c : ℝ) (hc : 0 < c) (P : PX m n) (v : Fin m → Fin n → ℂ) : mom c (Qv c P v) = 0 := by
  choose L hL hv using fun x => dgs c P x v
  have hd : (fun x => fderiv ℝ (fun y => evX P y * gs c y) x v) = fun x => evX (Qv c P v) x * gs c x := by
    funext x; rw [(hL x).fderiv, hv]
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (𝕜 := ℝ) (μ := (volume : Measure (Fin m → Fin n → ℂ)))
    (f := fun _ => (1:ℝ)) (g := fun y => evX P y * gs c y) (v := v)
    (by simp) (by
      have := integ c hc (Qv c P v)
      rw [← hd] at this
      simpa using this)
    (by simpa using integ c hc P) (fun x _ => differentiableAt_const _) (fun x _ => (hL x).differentiableAt)
  simp only [one_smul, fderiv_fun_const, Pi.zero_apply, FunLike.coe_zero, zero_smul, integral_zero, neg_zero] at h
  unfold mom
  rw [← hd]; exact h

lemma mC {m n : ℕ} (c : ℝ) (a : ℂ) (P : PX m n) : mom c (C a * P) = a * mom c P := by
  unfold mom
  rw [← integral_const_mul]
  congr 1; funext x; simp [evX, mul_assoc]

lemma pdS {m n : ℕ} (c : ℝ) (k : Fin m × Fin n × Bool) : pderiv k (Sg c : PX m n) = -(C (c:ℂ) * X (k.1, k.2.1, !k.2.2)) := by
  classical
  obtain ⟨a0, i0, b⟩ := k
  unfold Sg
  rw [pderiv_C_mul]
  have : pderiv (a0, i0, b) (∑ a : Fin m, ∑ i : Fin n, (X (a, i, true) * X (a, i, false) : PX m n)) = X (a0, i0, !b) := by
    simp only [map_sum]
    rw [Finset.sum_eq_single a0]
    · rw [Finset.sum_eq_single i0]
      · rw [pderiv_mul, pderiv_X, pderiv_X]
        cases b <;> simp
      · intro i _ hi
        rw [pderiv_mul, pderiv_X, pderiv_X]
        simp [hi]
      · simp
    · intro a _ ha
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [pderiv_mul, pderiv_X, pderiv_X]
      simp [ha]
    · simp
  rw [this]
  simp

theorem _root_.solution (c : ℝ) (hc : 0 < c) (k : Fin m × Fin n × Bool) (P : PX m n) :
    mom c (pderiv k P - C (c : ℂ) * X (k.1, k.2.1, !k.2.2) * P) = 0  := by
  classical
  obtain ⟨a0, i0, b⟩ := k
  have hQ : ∀ z : ℂ, Qv c P (ev1 (a0, i0, false) z) =
      C z * (pderiv (a0, i0, false) P + P * pderiv (a0, i0, false) (Sg c)) +
      C ((starRingEnd ℂ) z) * (pderiv (a0, i0, true) P + P * pderiv (a0, i0, true) (Sg c)) := by
    intro z
    unfold Qv
    rw [← Finset.sum_subset (Finset.subset_univ {(a0, i0, false), (a0, i0, true)})]
    · rw [Finset.sum_pair (by simp)]
      simp [crd, ev1]
    · intro k _ hk
      have : crd k (ev1 (a0, i0, false) z) = 0 := by
        obtain ⟨a, i, b'⟩ := k
        have : ¬ (a = a0 ∧ i = i0) := by
          rintro ⟨rfl, rfl⟩
          cases b' <;> simp at hk
        cases b' <;> simp [crd, ev1, this]
      rw [this, map_zero, zero_mul]
  have h1 := mq c hc P (ev1 (a0, i0, false) 1)
  have h2 := mq c hc P (ev1 (a0, i0, false) Complex.I)
  rw [hQ, madd c hc, mC, mC] at h1 h2
  rw [map_one] at h1
  rw [Complex.conj_I] at h2
  have e : pderiv (a0, i0, b) P - C (c : ℂ) * X (a0, i0, !b) * P = pderiv (a0, i0, b) P + P * pderiv (a0, i0, b) (Sg c) := by
    rw [pdS]; ring
  simp only []
  rw [e]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  cases b
  · linear_combination (1/2 : ℂ) * h1 - (Complex.I/2) * h2 + (1/2 : ℂ) * (mom c (pderiv (a0, i0, false) P + P * pderiv (a0, i0, false) (Sg c)) - mom c (pderiv (a0, i0, true) P + P * pderiv (a0, i0, true) (Sg c))) * hI
  · linear_combination (1/2 : ℂ) * h1 + (Complex.I/2) * h2 - (1/2 : ℂ) * (mom c (pderiv (a0, i0, false) P + P * pderiv (a0, i0, false) (Sg c)) - mom c (pderiv (a0, i0, true) P + P * pderiv (a0, i0, true) (Sg c))) * hI
