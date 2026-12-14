-- Prove2me | solution 1 for RegAggregation.Posterior.fisher_det
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:52.754134+00:00
-- url     : https://prove2.me/submissions/9bdee935-835f-4b35-9120-2d50195aa98e

import Mathlib
import Definitions.hex_fc.hex_d0.Def_RegAggregation_Posterior_Model

open MeasureTheory ProbabilityTheory Matrix RegAggregation.Posterior Filter
open scoped NNReal Topology

noncomputable section

private def Evaluates {X : Type} [MeasureSpace X] (f : X → ℝ) (r : ℝ) : Prop :=
  Integrable f ∧ (∫ x, f x) = r

private def dens (m v x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x - m)^2 / (2 * v))

private def term (m v a b x : ℝ) : ℝ :=
  (a / v) * (x - m) + (b / (2 * v^2)) * ((x - m)^2 - v)

private lemma normalMoments (v : ℝ≥0) :
    (∫ x, x ^ 2 ∂gaussianReal 0 v) = v ∧
    (∫ x, x ^ 3 ∂gaussianReal 0 v) = 0 ∧
    (∫ x, x ^ 4 ∂gaussianReal 0 v) = 3 * (v : ℝ)^2 := by
  have H (n : ℕ) : (∫ x, x ^ n ∂gaussianReal 0 v) =
      iteratedDeriv n (fun t : ℝ => Real.exp (v * t^2 / 2)) 0 := by
    have h := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 v) (by simp) n
    simpa [mgf_fun_id_gaussianReal] using h.symm
  let F := fun t : ℝ => Real.exp (v * t^2 / 2)
  have d (t : ℝ) : HasDerivAt F (v * t * F t) t := by
    convert (((hasDerivAt_id' t).fun_pow 2).const_mul (v : ℝ) |>.div_const 2).exp using 1
    simp [F]; ring
  have d1 : deriv F = fun t => v * t * F t := funext fun t => (d t).deriv
  have d2 : deriv (fun t => v * t * F t) =
      fun t => (v + (v : ℝ)^2 * t^2) * F t := by
    ext t
    rw [(((hasDerivAt_id' t).const_mul (v : ℝ)).fun_mul (d t)).deriv]
    ring
  have d3 : deriv (fun t => (v + (v : ℝ)^2 * t^2) * F t) =
      fun t => (3 * (v : ℝ)^2 * t + (v : ℝ)^3 * t^3) * F t := by
    ext t
    rw [(((((hasDerivAt_id' t).fun_pow 2).const_mul ((v : ℝ)^2)).const_add (v : ℝ)).fun_mul
      (d t)).deriv]
    norm_num; ring
  rw [H 2, H 3, H 4]
  change iteratedDeriv 2 F 0 = _ ∧ iteratedDeriv 3 F 0 = _ ∧ iteratedDeriv 4 F 0 = _
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, d1, d2, d3]
  rw [((((hasDerivAt_id' (0 : ℝ)).const_mul (3 * (v : ℝ)^2)).fun_add
    (((hasDerivAt_id' (0 : ℝ)).fun_pow 3).const_mul ((v : ℝ)^3))).fun_mul (d 0)).deriv]
  norm_num [F]

private lemma evalNormal (m : ℝ) {v : ℝ} (hv : 0 < v) (f : ℝ → ℝ) (r : ℝ)
    (hi : Integrable f (gaussianReal 0 ⟨v, hv.le⟩))
    (he : (∫ x, f x ∂gaussianReal 0 ⟨v, hv.le⟩) = r) :
    Evaluates (fun x => dens m v x * f (x - m)) r := by
  let w : ℝ≥0 := ⟨v, hv.le⟩
  have hw : w ≠ 0 := ne_of_gt (show 0 < w from hv)
  change Integrable f (gaussianReal 0 w) at hi
  change (∫ x, f x ∂gaussianReal 0 w) = r at he
  rw [gaussianReal_of_var_ne_zero _ hw,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hi
  rw [integral_gaussianReal_eq_integral_smul hw] at he
  have h : (fun x => dens m v x * f (x - m)) =
      fun x => gaussianPDFReal 0 w (x - m) • f (x - m) := by
    ext x; simp only [dens, gaussianPDFReal, sub_zero]; rfl
  rw [h]
  constructor
  · simp only [toReal_gaussianPDF] at hi
    exact hi.comp_sub_right m
  · exact (integral_sub_right_eq_self (μ := volume) (fun x => gaussianPDFReal 0 w x • f x)
      m).trans he

private lemma evalPoly (m : ℝ) {v : ℝ} (hv : 0 < v) (p q r s t : ℝ) :
    Evaluates (fun x => dens m v x *
      (p + q * (x-m) + r * (x-m)^2 + s * (x-m)^3 + t * (x-m)^4))
      (p + r * v + t * (3 * v^2)) := by
  let w : ℝ≥0 := ⟨v, hv.le⟩
  have I (n : ℕ) (c : ℝ) : Integrable (fun x => c * x ^ n) (gaussianReal 0 w) :=
    (integrable_pow_of_mem_interior_integrableExpSet (X := fun x : ℝ => x) (by simp) n).const_mul c
  have I₁ : Integrable (fun x => q * x) (gaussianReal 0 w) := by simpa using I 1 q
  have J := (integrable_const (μ := gaussianReal 0 w) p).fun_add I₁
  have L := J.fun_add (I 2 r)
  have M := L.fun_add (I 3 s)
  refine evalNormal m hv (fun x => p + q*x + r*x^2 + s*x^3 + t*x^4) _ (M.add (I 4 t)) ?_
  obtain ⟨h₂,h₃,h₄⟩ := normalMoments w
  change (∫ x, p + q*x + r*x^2 + s*x^3 + t*x^4 ∂gaussianReal 0 w) = _
  rw [integral_add M (I 4 t), integral_add L (I 3 s), integral_add J (I 2 r),
    integral_add (integrable_const p) I₁, integral_const_mul q (fun x => x)]
  simp only [integral_const_mul, h₂, h₃, h₄, integral_id_gaussianReal, integral_const,
    probReal_univ, one_smul, mul_zero, add_zero]
  rfl

private lemma evalDens (m : ℝ) {v : ℝ} (hv : 0 < v) : Evaluates (dens m v) 1 := by
  simpa using evalPoly m hv 1 0 0 0 0

private lemma evalTerm (m : ℝ) {v : ℝ} (hv : 0 < v) (a b : ℝ) :
    Evaluates (fun x => dens m v x * term m v a b x) 0 := by
  let u := b / (2*v^2)
  convert evalPoly m hv (-u*v) (a/v) u 0 0 using 1
  · ext x; unfold term u; ring
  · ring

private lemma evalPair (m : ℝ) {v : ℝ} (hv : 0 < v) (a b c d : ℝ) :
    Evaluates (fun x => dens m v x * (term m v a b x * term m v c d x))
      (a*c/v + b*d/(2*v^2)) := by
  let A := a/v
  let B := b/(2*v^2)
  let C := c/v
  let D := d/(2*v^2)
  convert evalPoly m hv (B*D*v^2) (-(A*D+B*C)*v) (A*C-2*B*D*v) (A*D+B*C) (B*D) using 1
  · ext x; unfold term A B C D; ring
  · unfold A B C D; field_simp; ring

variable {K : ℕ}

private lemma evalTwo (m v a b c d : Fin K → ℝ) (hv : ∀ i, 0 < v i) (i j : Fin K) :
    Evaluates (fun y : Fin K → ℝ => (∏ k, dens (m k) (v k) (y k)) *
      (term (m i) (v i) (a i) (b i) (y i) * term (m j) (v j) (c j) (d j) (y j)))
      (if i = j then a i * c i / v i + b i * d i / (2 * v i ^ 2) else 0) := by
  let f (k : Fin K) (x : ℝ) := dens (m k) (v k) x *
    ((if i = k then term (m k) (v k) (a k) (b k) x else 1) *
      (if j = k then term (m k) (v k) (c k) (d k) x else 1))
  let r (k : Fin K) :=
    if i = k then (if j = k then a k*c k/v k + b k*d k/(2*v k^2) else 0)
    else if j = k then (0 : ℝ) else 1
  have H (k : Fin K) : Evaluates (f k) (r k) := by
    by_cases hi : i = k <;> by_cases hj : j = k <;> simp only [f, r, hi, hj, if_true,
      if_false, mul_one, one_mul]
    · exact evalPair _ (hv k) _ _ _ _
    · exact evalTerm _ (hv k) _ _
    · exact evalTerm _ (hv k) _ _
    · exact evalDens _ (hv k)
  have h : Evaluates (fun y : Fin K → ℝ => ∏ k, f k (y k)) (∏ k, r k) := by
    refine ⟨Integrable.fintype_prod (μ := fun _ => volume) (fun k => (H k).1), ?_⟩
    rw [integral_fintype_prod_volume_eq_prod (E := fun _ => ℝ) f]
    exact Finset.prod_congr rfl (fun k _ => (H k).2)
  convert h using 1
  · ext y
    simp only [f, Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_univ, if_true]
  · by_cases hij : i = j
    · subst j
      rw [Finset.prod_eq_single i]
      · simp [r]
      · exact fun k _ hk => by simp [r, Ne.symm hk]
      · simp
    · rw [if_neg hij]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [r, Ne.symm hij])).symm

private lemma evalScores (m v a b c d : Fin K → ℝ) (hv : ∀ i, 0 < v i) :
    (∫ y : Fin K → ℝ, (∑ i, term (m i) (v i) (a i) (b i) (y i)) *
      (∑ j, term (m j) (v j) (c j) (d j) (y j)) * ∏ k, dens (m k) (v k) (y k)) =
      ∑ i, (a i * c i / v i + b i * d i / (2 * v i ^ 2)) := by
  have H := evalTwo m v a b c d hv
  simp_rw [mul_comm _ (∏ k, dens _ _ _), Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (H i j).1))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => (H i j).1)]
  simp_rw [fun j => (H i j).2]
  simp

private lemma reflectVectors (x y : Fin K → ℝ) (h : x ⬝ᵥ x = y ⬝ᵥ y) :
    ∃ Q : Matrix (Fin K) (Fin K) ℝ, Qᵀ = Q ∧ Q * Q = 1 ∧ Q *ᵥ x = y := by
  by_cases he : x = y
  · exact ⟨1, by simp, by simp, by simp [he]⟩
  let u := x - y
  have hu : u ⬝ᵥ u = 2 * (u ⬝ᵥ x) := by
    simp only [u, sub_dotProduct, dotProduct_sub, h, dotProduct_comm y x]; ring
  have hn : u ⬝ᵥ x ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hu
    exact he (sub_eq_zero.mp (dotProduct_self_eq_zero.mp hu))
  let P := (u ⬝ᵥ x)⁻¹ • vecMulVec u u
  have hp : P * P = P + P := by
    unfold P
    rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, vecMulVec_smul,
      hu, smul_smul, smul_smul, ← add_smul]
    congr 1; field_simp; ring
  refine ⟨1 - P, by simp [P], ?_, ?_⟩
  · rw [sub_mul, one_mul, mul_sub, mul_one, hp]; abel
  · have hP : P *ᵥ x = u := by
      rw [show P = _ from rfl, smul_mulVec, vecMulVec_mulVec]
      ext i
      change (u ⬝ᵥ x)⁻¹ * (u i * (u ⬝ᵥ x)) = u i
      field_simp
    rw [sub_mulVec, one_mulVec, hP]
    exact sub_sub_cancel x y

private lemma absDetOne {Q : Matrix (Fin K) (Fin K) ℝ} (hQ : Q * Q = 1) :
    |Q.det| = 1 := by
  have h := congrArg Matrix.det hQ
  rw [det_mul, det_one, ← sq] at h
  rw [← Real.sqrt_sq_eq_abs, h, Real.sqrt_one]

private lemma rotationIntegral {Q : Matrix (Fin K) (Fin K) ℝ} (hQ : Q * Q = 1)
    (f : (Fin K → ℝ) → ℝ) : (∫ y, f (Q *ᵥ y)) = ∫ x, f x := by
  have hc := Q.toLin'.continuous_of_finiteDimensional
  have hinj : Function.Injective Q.toLin' := by
    apply Function.LeftInverse.injective (g := Q.toLin')
    intro y
    change Q *ᵥ Q *ᵥ y = y
    rw [mulVec_mulVec, hQ, one_mulVec]
  have hn : Q.det ≠ 0 := by
    intro hz
    simpa [hz] using absDetOne hQ
  have hp : MeasurePreserving Q.toLin' volume volume := by
    refine ⟨hc.measurable, ?_⟩
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hn, abs_inv, absDetOne hQ,
      inv_one, ENNReal.ofReal_one, one_smul]
  exact hp.integral_comp (hc.measurableEmbedding hinj) f

private lemma pdfProduct {Q C : Matrix (Fin K) (Fin K) ℝ} (ht : Qᵀ = Q)
    (hQ : Q * Q = 1) (m y v : Fin K → ℝ) (hv : ∀ i, 0 < v i)
    (hC : Q * C * Q = diagonal v) :
    DKFAsymptotics.gaussianPDF m C (Q *ᵥ y) =
      ∏ i, dens ((Q *ᵥ m) i) (v i) (y i) := by
  have hdet : C.det = ∏ i, v i := by
    have hc := congrArg Matrix.det hC
    have hd := congrArg Matrix.det hQ
    rw [det_mul, det_one] at hd
    rw [det_mul, det_mul, det_diagonal, mul_comm Q.det, mul_assoc, hd, mul_one] at hc
    exact hc
  have hinv : C⁻¹ = Q * diagonal (fun i => (v i)⁻¹) * Q := by
    have hc : C * Q = Q * diagonal v := by
      rw [← hC, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ, one_mul]
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.mul_assoc Q (diagonal v),
      diagonal_mul_diagonal]
    simp only [fun i => mul_inv_cancel₀ (hv i).ne', diagonal_one, mul_one, hQ]
  have hexp : -((Q *ᵥ y - m) ⬝ᵥ (C⁻¹ *ᵥ (Q *ᵥ y - m))) / 2 =
      ∑ i, -(y i - (Q *ᵥ m) i)^2 / (2 * v i) := by
    rw [hinv, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, ht, mulVec_sub, mulVec_mulVec, hQ, one_mulVec]
    rw [dotProduct, ← Finset.sum_neg_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [mulVec_diagonal, Pi.sub_apply]
    ring
  unfold DKFAsymptotics.gaussianPDF
  rw [hdet, hexp, Real.exp_sum]
  unfold dens
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, ← Real.sqrt_prod,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  intro i _
  exact mul_nonneg (by positivity) (hv i).le

private def wt (o k : Fin K) : ℝ := if k = o then (K : ℝ) - 1 else -1

private def amp (o : Fin K) (μ : ℝ) (k : Fin K) : ℝ :=
  if k = o then Real.sqrt K * μ else 0

private def mean (o : Fin K) (μ : ℝ) (θ : Fin 3 → ℝ) (k : Fin K) : ℝ :=
  amp o μ k / Real.sqrt (1 - θ 1)

private def vari (o : Fin K) (θ : Fin 3 → ℝ) (k : Fin K) : ℝ :=
  (θ 0 + wt o k * θ 2) / (1 - θ 1)

private lemma lamDiag (o : Fin K) {Q : Matrix (Fin K) (Fin K) ℝ}
    (ht : Qᵀ = Q) (hQ : Q * Q = 1) (ho : Q *ᵥ 1 = Pi.single o (Real.sqrt K))
    (θ : Fin 3 → ℝ) : Q * Lam K θ * Q = diagonal (vari o θ) := by
  have hJ : Matrix.of (fun _ _ : Fin K => (1 : ℝ)) = vecMulVec 1 1 := by
    ext i j; simp
  rw [Lam, hJ, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, mul_one, hQ, mul_vecMulVec,
    vecMulVec_mul, ← mulVec_transpose, ht, ho]
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i = o
    · subst i
      simp [vari, wt, vecMulVec_apply, Real.mul_self_sqrt (Nat.cast_nonneg K)]
      ring
    · simp [vari, wt, vecMulVec_apply, hi]; ring
  · by_cases hi : i = o
    · subst i
      simp [vecMulVec_apply, hij, Ne.symm hij]
    · simp [vecMulVec_apply, hij, hi]

private lemma likProduct (o : Fin K) {Q : Matrix (Fin K) (Fin K) ℝ}
    (ht : Qᵀ = Q) (hQ : Q * Q = 1) (ho : Q *ᵥ 1 = Pi.single o (Real.sqrt K))
    (μ : ℝ) (θ : Fin 3 → ℝ) (y : Fin K → ℝ) (hv : ∀ k, 0 < vari o θ k) :
    lik K μ θ (Q *ᵥ y) = ∏ k, dens (mean o μ θ k) (vari o θ k) (y k) := by
  have hm : Q *ᵥ (fun _ => μ / Real.sqrt (1 - θ 1)) = mean o μ θ := by
    rw [show (fun _ : Fin K => μ / Real.sqrt (1 - θ 1)) =
        (μ / Real.sqrt (1 - θ 1)) • (1 : Fin K → ℝ) by ext; simp, mulVec_smul, ho]
    ext i
    by_cases hi : i = o
    · subst i; simp [mean, amp]; ring
    · simp [mean, amp, hi]
  rw [lik, pdfProduct ht hQ _ _ _ hv (lamDiag o ht hQ ho θ), hm]

private lemma pkBounds (hK : 2 ≤ K) {θ : Fin 3 → ℝ} (hθ : θ ∈ PK K) :
    0 < 1 - θ 1 ∧ 0 < eta1 K θ ∧ 0 < eta2 θ := by
  obtain ⟨h,hr,hd⟩ := hθ
  obtain ⟨hr0,hrl⟩ := max_le_iff.mp h
  have hk : 2 ≤ (K : ℝ) := by exact_mod_cast hK
  have hk1 : 0 < (K : ℝ) - 1 := by linarith
  have hg := lt_of_le_of_lt hr0 hr
  have h₁ : 0 < 1 - θ 1 := by
    have hl := (div_lt_iff₀ hk1).mp (lt_of_le_of_lt hrl hr)
    apply pos_of_mul_pos_right (a := (K : ℝ) * θ 1) (by nlinarith) (by positivity)
  refine ⟨h₁, div_pos (add_pos_of_pos_of_nonneg (lt_of_lt_of_le hg hd)
    (mul_nonneg hk1.le hr0)) h₁, div_pos (sub_pos.mpr (hr.trans_le hd)) h₁⟩

private lemma varPos (o : Fin K) {θ : Fin 3 → ℝ} (h₁ : 0 < eta1 K θ)
    (h₂ : 0 < eta2 θ) (k : Fin K) : 0 < vari o θ k := by
  by_cases h : k = o
  · simpa [vari, wt, h, eta1] using h₁
  · simpa [vari, wt, h, eta2, sub_eq_add_neg] using h₂

private lemma logDensDeriv {m v : ℝ → ℝ} {a b t : ℝ}
    (hm : HasDerivAt m a t) (hv : HasDerivAt v b t) (hp : 0 < v t) (x : ℝ) :
    HasDerivAt (fun s => Real.log (dens (m s) (v s) x))
      (term (m t) (v t) a b x) t := by
  have h := (((hv.const_mul (2 * Real.pi)).log (by positivity)).div_const 2).neg.fun_add
    ((((hm.const_sub x).fun_pow 2).neg).fun_div (hv.const_mul 2) (by positivity))
  have hh : HasDerivAt
      (fun s => -(Real.log (2 * Real.pi * v s) / 2) + -(x - m s)^2 / (2 * v s))
      (term (m t) (v t) a b x) t := by
    convert h using 1 <;> try rfl
    unfold term; norm_num; field_simp; ring
  apply hh.congr_of_eventuallyEq
  filter_upwards [hv.continuousAt.eventually (lt_mem_nhds hp)] with s hs
  have hs' : 0 < v s := hs
  rw [dens, Real.log_mul (by positivity) (by positivity), Real.log_inv,
    Real.log_sqrt (by positivity), Real.log_exp]

private def dMean (u A : ℝ) : Fin 3 → ℝ := ![0, A / (2 * u * Real.sqrt u), 0]

private def dVar (u v w : ℝ) : Fin 3 → ℝ := ![1 / u, v / u, w / u]

private lemma updDeriv (θ : Fin 3 → ℝ) (i j : Fin 3) :
    HasDerivAt (fun t => Function.update θ i t j) (if j = i then 1 else 0) (θ i) := by
  by_cases h : j = i
  · subst j; simpa using hasDerivAt_id' (θ i)
  · simp only [Function.update_of_ne h, if_neg h]; exact hasDerivAt_const _ _

private lemma meanDeriv (o : Fin K) (μ : ℝ) (θ : Fin 3 → ℝ)
    (hu : 0 < 1 - θ 1) (i : Fin 3) (k : Fin K) :
    HasDerivAt (fun t => mean o μ (Function.update θ i t) k)
      (dMean (1-θ 1) (amp o μ k) i) (θ i) := by
  have h := ((updDeriv θ i 1).const_sub 1).sqrt (by simpa using hu.ne')
  have ht := (hasDerivAt_const (θ i) (amp o μ k)).fun_div h
    (by simpa using (Real.sqrt_pos.mpr hu).ne')
  convert ht using 1 <;> try rfl
  rw [Function.update_eq_self, Real.sq_sqrt hu.le]
  fin_cases i <;> norm_num [dMean]
  field_simp

private lemma varDeriv (o : Fin K) (θ : Fin 3 → ℝ)
    (hu : 0 < 1 - θ 1) (i : Fin 3) (k : Fin K) :
    HasDerivAt (fun t => vari o (Function.update θ i t) k)
      (dVar (1-θ 1) (vari o θ k) (wt o k) i) (θ i) := by
  have ht := ((updDeriv θ i 0).fun_add ((updDeriv θ i 2).const_mul (wt o k))).fun_div
    ((updDeriv θ i 1).const_sub 1) (by simpa using hu.ne')
  convert ht using 1 <;> try rfl
  rw [Function.update_eq_self]
  fin_cases i <;> simp +decide [dVar, vari] <;> field_simp

private lemma scoreSum (o : Fin K) {Q : Matrix (Fin K) (Fin K) ℝ}
    (ht : Qᵀ = Q) (hQ : Q * Q = 1) (ho : Q *ᵥ 1 = Pi.single o (Real.sqrt K))
    (μ : ℝ) (θ : Fin 3 → ℝ) (hu : 0 < 1 - θ 1) (hv : ∀ k, 0 < vari o θ k)
    (i : Fin 3) (y : Fin K → ℝ) :
    score K μ θ i (Q *ᵥ y) = ∑ k, term (mean o μ θ k) (vari o θ k)
      (dMean (1-θ 1) (amp o μ k) i) (dVar (1-θ 1) (vari o θ k) (wt o k) i) (y k) := by
  have hp (k : Fin K) : 0 < vari o (Function.update θ i (θ i)) k := by simpa using hv k
  have hd (k : Fin K) := logDensDeriv (meanDeriv o μ θ hu i k) (varDeriv o θ hu i k) (hp k) (y k)
  simp only [Function.update_eq_self] at hd
  unfold score
  apply HasDerivAt.deriv
  apply (HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hd k)).congr_of_eventuallyEq
  have hp' : ∀ᶠ t in 𝓝 (θ i), ∀ k, 0 < vari o (Function.update θ i t) k :=
    eventually_all.mpr fun k =>
      (varDeriv o θ hu i k).continuousAt.eventually (lt_mem_nhds (hp k))
  filter_upwards [hp'] with t h
  rw [likProduct o ht hQ ho μ _ y h, Real.log_prod]
  intro k _
  have hk := h k
  unfold dens; positivity

private def contribution (u A v w : ℝ) (i j : Fin 3) : ℝ :=
  dMean u A i * dMean u A j / v + dVar u v w i * dVar u v w j / (2 * v^2)

private lemma infoSum (o : Fin K) {Q : Matrix (Fin K) (Fin K) ℝ}
    (ht : Qᵀ = Q) (hQ : Q * Q = 1) (ho : Q *ᵥ 1 = Pi.single o (Real.sqrt K))
    (μ : ℝ) (θ : Fin 3 → ℝ) (hu : 0 < 1 - θ 1) (hv : ∀ k, 0 < vari o θ k)
    (i j : Fin 3) :
    fisherInfo K μ θ i j = ∑ k, contribution (1-θ 1) (amp o μ k) (vari o θ k) (wt o k) i j := by
  unfold fisherInfo
  rw [← rotationIntegral hQ]
  simp_rw [scoreSum o ht hQ ho μ θ hu hv, fun y => likProduct o ht hQ ho μ θ y hv]
  exact evalScores (mean o μ θ) (vari o θ)
    (fun k => dMean (1-θ 1) (amp o μ k) i) (fun k => dVar (1-θ 1) (vari o θ k) (wt o k) i)
    (fun k => dMean (1-θ 1) (amp o μ k) j) (fun k => dVar (1-θ 1) (vari o θ k) (wt o k) j) hv

private def infoForm (n μ u v z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => contribution u (Real.sqrt n * μ) v (n-1) i j +
    (n-1) * contribution u 0 z (-1) i j

private lemma infoEq (hK : 2 ≤ K) (μ : ℝ) (θ : Fin 3 → ℝ)
    (hu : 0 < 1 - θ 1) (h₁ : 0 < eta1 K θ) (h₂ : 0 < eta2 θ) :
    fisherInfo K μ θ = infoForm K μ (1 - θ 1) (eta1 K θ) (eta2 θ) := by
  let o : Fin K := ⟨0, by omega⟩
  have he : (1 : Fin K → ℝ) ⬝ᵥ 1 =
      Pi.single o (Real.sqrt K) ⬝ᵥ Pi.single o (Real.sqrt K) := by
    rw [single_dotProduct, Pi.single_eq_same, Real.mul_self_sqrt (Nat.cast_nonneg K)]
    simp [dotProduct]
  obtain ⟨Q, ht, hQ, ho⟩ := reflectVectors _ _ he
  ext i j
  rw [infoSum o ht hQ ho μ θ hu (varPos o h₁ h₂), ← Finset.add_sum_erase _ _ (Finset.mem_univ o)]
  unfold infoForm
  rw [Matrix.of_apply]
  apply congrArg₂ (· + ·)
  · simp [vari, amp, wt, eta1]
  · have hc : (∑ k ∈ Finset.univ.erase o,
        contribution (1-θ 1) (amp o μ k) (vari o θ k) (wt o k) i j) =
        ∑ _k ∈ Finset.univ.erase o, contribution (1-θ 1) 0 (eta2 θ) (-1) i j := by
      apply Finset.sum_congr rfl
      intro k hk
      have hko := (Finset.mem_erase.mp hk).1
      simp [vari, amp, wt, hko, eta2, sub_eq_add_neg]
    rw [hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ o),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ K),
      Nat.cast_one]

private def jac (n μ u v z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![dMean u (Real.sqrt n * μ), dVar u v (n-1), dVar u z (-1)]

private def weights (n v z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  diagonal ![1/v, 1/(2*v^2), (n-1)/(2*z^2)]

private lemma infoGram (n μ u v z : ℝ) :
    infoForm n μ u v z = (jac n μ u v z)ᵀ * (weights n v z * jac n μ u v z) := by
  have h (i : Fin 3) : dMean u 0 i = 0 := by fin_cases i <;> simp [dMean]
  ext i j
  rw [mul_apply, Fin.sum_univ_three]
  simp [infoForm, contribution, h, weights, diagonal_mul, jac]
  ring

private lemma detJac (n μ u v z : ℝ) (hu : 0 < u) :
    (jac n μ u v z).det = Real.sqrt n * μ * n / (2 * u^3 * Real.sqrt u) := by
  rw [det_fin_three]
  simp [jac, dMean, dVar]
  field_simp
  ring

private lemma detForm (n μ u v z : ℝ) (hn : 0 ≤ n) (hu : 0 < u) (hv : 0 < v) (hz : 0 < z) :
    (infoForm n μ u v z).det = μ^2 * (n-1) * n^3 / (16 * u^7 * v^3 * z^2) := by
  rw [infoGram, det_mul, det_mul, det_transpose, mul_comm (weights _ _ _).det, ← mul_assoc, ← sq,
    detJac _ _ _ _ _ hu, div_pow, mul_pow, mul_pow, Real.sq_sqrt hn,
    mul_pow, Real.sq_sqrt hu.le, weights, det_diagonal, Fin.prod_univ_three]
  simp
  field_simp
  ring

theorem solution (K : ℕ) (hK : 2 ≤ K) (μ0 : ℝ) (θ : Fin 3 → ℝ) (hθ : θ ∈ PK K) :
    (fisherInfo K μ0 θ).det =
      μ0 ^ 2 * ((K : ℝ) - 1) * (K : ℝ) ^ 3 /
        (16 * (1 - θ 1) ^ 7 * eta1 K θ ^ 3 * eta2 θ ^ 2) := by
  obtain ⟨hu,h₁,h₂⟩ := pkBounds hK hθ
  rw [infoEq hK μ0 θ hu h₁ h₂]
  exact detForm _ _ _ _ _ (Nat.cast_nonneg K) hu h₁ h₂
