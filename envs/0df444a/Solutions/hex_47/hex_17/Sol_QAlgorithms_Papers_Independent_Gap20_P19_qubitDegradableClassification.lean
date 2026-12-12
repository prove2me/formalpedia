-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap20.P19.qubitDegradableClassification
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T08:41:32.773062+00:00
-- url     : https://prove2.me/submissions/46e76d31-8f06-4b11-ba00-7efb54f3674c

import Definitions.hex_68.hex_26.Def_QAlgorithms_Papers_Independent_Gap20_P19
import Theorems.hex_a1.hex_ae.Thm_QAlgorithms_Papers_Independent_Claimed50_P48_complement_equivalence
import Theorems.hex_7f.hex_be.Thm_QAlgorithms_Papers_Independent_Gap20_P19_fullRankPureOutput
import Theorems.hex_0a.hex_ae.Thm_QAlgorithms_Papers_Independent_Gap20_P19_pureOutputDichotomy
import Theorems.hex_ec.hex_16.Thm_OAI_GAD_exists_unitary_singular_decomposition

noncomputable section

open QAlgorithms Matrix
open QAlgorithms.Papers.Independent.Gap20.P19
open QAlgorithms.Papers.Independent.Information100.P67
  (IsIsometry receiverChannel complementaryChannel IsDegradable)
open QAlgorithms.Papers.Independent.Claimed50.P48 (indexedKrausDilation)
open scoped BigOperators Matrix ComplexConjugate ComplexOrder

namespace QAlgorithms.Papers.Independent.Gap20.P19.QubitClassificationProof

private theorem receiver_indexed {A B E : Type*} [Fintype A] [Fintype B] [Fintype E]
    (K : E → Matrix B A ℂ) : receiverChannel (indexedKrausDilation K) = krausApply K := by
  funext ρ
  ext b c
  simp [receiverChannel, traceRight, indexedKrausDilation, krausApply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.sum_apply]

private theorem isometry_indexed {A B E : Type*} [Fintype B] [Fintype E] [DecidableEq A]
    (K : E → Matrix B A ℂ) : IsIsometry (indexedKrausDilation K) ↔ IsKrausFamily K := by
  unfold IsIsometry IsKrausFamily
  have h : (indexedKrausDilation K)ᴴ * indexedKrausDilation K = ∑ j, (K j)ᴴ * K j := by
    ext a c
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, indexedKrausDilation,
      Fintype.sum_prod_type, Matrix.sum_apply]
    exact Finset.sum_comm
  rw [h]

private theorem channel_of_kraus {A B E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [Fintype E]
    (K : E → Matrix B A ℂ) (hK : IsKrausFamily K) : IsChannel (krausApply K) := by
  let e := Fintype.equivFin E
  refine ⟨Fintype.card E, K ∘ e.symm, ?_, fun ρ => ?_⟩
  · simpa only [IsKrausFamily, Function.comp_apply,
      ← e.symm.sum_comp (fun i => (K i)ᴴ * K i)] using hK
  · exact (e.symm.sum_comp (fun i => K i * ρ * (K i)ᴴ)).symm

/-- The two real Kraus operators, with the first one diagonal. -/
private def form (a b c d : ℝ) (k : Bool) : Matrix Bool Bool ℂ :=
  Matrix.of fun i j => if k then
    if i = j then 0 else if i then c else d
  else if i = j then if i then b else a else 0

private abbrev dilation (a b c d : ℝ) := indexedKrausDilation (form a b c d)

private theorem normalized_form (a b c d : ℝ)
    (h₀ : a ^ 2 + c ^ 2 = 1) (h₁ : b ^ 2 + d ^ 2 = 1) :
    IsKrausFamily (form a b c d) := by
  have hc₀ : (a : ℂ) * a + (c : ℂ) * c = 1 := by exact_mod_cast (by nlinarith : a*a+c*c=1)
  have hc₁ : (b : ℂ) * b + (d : ℂ) * d = 1 := by exact_mod_cast (by nlinarith : b*b+d*d=1)
  unfold IsKrausFamily
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      form, hc₀, hc₁, add_comm]

private theorem canonical_is_form (u v : ℝ) : canonicalKraus u v =
    form (Real.cos ((v-u)/2)) (Real.cos ((u+v)/2))
      (Real.sin ((v-u)/2)) (Real.sin ((u+v)/2)) := by
  funext k i j
  cases k <;> cases i <;> cases j <;> rfl

private theorem angle_condition (u v : ℝ) :
    |Real.sin v| ≤ |Real.cos u| ↔
      0 ≤ (Real.cos ((v-u)/2)^2 - Real.sin ((v-u)/2)^2) *
        (Real.cos ((u+v)/2)^2 - Real.sin ((u+v)/2)^2) := by
  have h₀ : 2 * ((v-u)/2) = v-u := by ring
  have h₁ : 2 * ((u+v)/2) = v+u := by ring
  have hd (x : ℝ) : Real.cos x ^ 2 - Real.sin x ^ 2 = Real.cos (2*x) := by
    rw [Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq x]
  rw [hd, hd, h₀, h₁, Real.cos_sub, Real.cos_add]
  have h : (Real.cos v * Real.cos u + Real.sin v * Real.sin u) *
      (Real.cos v * Real.cos u - Real.sin v * Real.sin u) =
      Real.cos u ^ 2 - Real.sin v ^ 2 := by
    linear_combination
      Real.cos u ^ 2 * Real.sin_sq_add_cos_sq v -
      Real.sin v ^ 2 * Real.sin_sq_add_cos_sq u
  rw [h, sub_nonneg, sq_le_sq]

/-- The squared coefficients of a degrader solve a two-by-two stochastic interpolation. -/
private theorem scaling_factors (a b c d : ℝ)
    (h₀ : a^2+c^2=1) (h₁ : b^2+d^2=1)
    (h : 0 ≤ (a^2-c^2)*(b^2-d^2)) :
    ∃ x y : ℝ, b^2*x^2+c^2*y^2=1 ∧ d^2*x^2+a^2*y^2=1 := by
  let t := a^2+b^2-1
  by_cases ht : t = 0
  · have heq : a^2-c^2 = -(b^2-d^2) := by dsimp [t] at ht; linarith
    rw [heq, neg_mul, ← sq] at h
    have hb : b^2 = 1/2 := by nlinarith [sq_nonneg (b^2-d^2)]
    have hd : d^2 = 1/2 := by linarith
    refine ⟨Real.sqrt 2, 0, ?_, ?_⟩ <;>
      norm_num [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), hb, hd]
  · have hsum : 2*t = (a^2-c^2)+(b^2-d^2) := by dsimp [t]; linarith
    have hfirst : 0 ≤ (a^2-c^2)/t := by
      apply div_nonneg_iff.mpr
      rcases le_or_gt 0 t with ht' | ht'
      · exact Or.inl ⟨by nlinarith [sq_nonneg (a^2-c^2)], ht'⟩
      · exact Or.inr ⟨by nlinarith [sq_nonneg (a^2-c^2)], ht'.le⟩
    have hsecond : 0 ≤ (b^2-d^2)/t := by
      apply div_nonneg_iff.mpr
      rcases le_or_gt 0 t with ht' | ht'
      · exact Or.inl ⟨by nlinarith [sq_nonneg (b^2-d^2)], ht'⟩
      · exact Or.inr ⟨by nlinarith [sq_nonneg (b^2-d^2)], ht'.le⟩
    refine ⟨Real.sqrt ((a^2-c^2)/t), Real.sqrt ((b^2-d^2)/t), ?_, ?_⟩ <;>
      rw [Real.sq_sqrt hfirst, Real.sq_sqrt hsecond] <;> field_simp <;>
      dsimp [t]
    all_goals linear_combination (a^2-1)*h₁ - d^2*h₀

private theorem degradable_form (a b c d : ℝ)
    (h₀ : a^2+c^2=1) (h₁ : b^2+d^2=1)
    (h : 0 ≤ (a^2-c^2)*(b^2-d^2)) : IsDegradable (dilation a b c d) := by
  obtain ⟨x, y, hx, hy⟩ := scaling_factors a b c d h₀ h₁ h
  have hx' : ((b*x : ℝ) : ℂ)^2 + ((c*y : ℝ) : ℂ)^2 = 1 := by
    exact_mod_cast (show (b*x)^2+(c*y)^2=1 by linear_combination hx)
  have hy' : ((d*x : ℝ) : ℂ)^2 + ((a*y : ℝ) : ℂ)^2 = 1 := by
    exact_mod_cast (show (d*x)^2+(a*y)^2=1 by linear_combination hy)
  let D := krausApply (form (b*x) (d*x) (c*y) (a*y))
  refine ⟨(isometry_indexed _).mpr (normalized_form a b c d h₀ h₁), D,
    channel_of_kraus _ (normalized_form _ _ _ _ (by exact_mod_cast hx') (by exact_mod_cast hy')), ?_⟩
  intro ρ
  rw [receiver_indexed]
  ext i j
  cases i <;> cases j <;>
    simp [D, complementaryChannel, traceLeft, indexedKrausDilation, krausApply,
      Matrix.sum_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, form] <;>
    push_cast at hx' hy' ⊢ <;>
    first
    | linear_combination -(a:ℂ)^2 * ρ false false * hx' - (b:ℂ)^2 * ρ true true * hy'
    | linear_combination -(a:ℂ) * d * ρ false true * hx' - (c:ℂ) * b * ρ true false * hy'
    | linear_combination -(a:ℂ) * d * ρ true false * hx' - (c:ℂ) * b * ρ false true * hy'
    | linear_combination -(c:ℂ)^2 * ρ false false * hy' - (d:ℂ)^2 * ρ true true * hx'

private def population (p q : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun i : Bool => if i then (q:ℂ) else (p:ℂ)

private theorem weighted_norm (z : ℂ) (p : ℝ) :
    (z * (p:ℂ) * star z).re = p * Complex.normSq z := by
  change (z * (p:ℂ) * conj z).re = _
  rw [show z * (p:ℂ) * conj z = (p:ℂ) * (z * conj z) by ring, Complex.mul_conj]
  simp

private theorem kraus_population {E : Type*} [Fintype E]
    (K : E → Matrix Bool Bool ℂ) (p q : ℝ) :
    (krausApply K (population p q) false false).re =
      p * (∑ k, Complex.normSq (K k false false)) +
        q * (∑ k, Complex.normSq (K k false true)) := by
  unfold krausApply
  simp only [population, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_bool, Matrix.diagonal_apply, Bool.false_eq_true, Bool.true_eq_false,
    ↓reduceIte, mul_zero, add_zero, zero_add, Complex.re_sum, Complex.add_re,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [weighted_norm, weighted_norm, add_comm]

private theorem isometry_column_norm {E : Type*} [Fintype E]
    (K : E → Matrix Bool Bool ℂ) (hK : IsKrausFamily K) (j : Bool) :
    (∑ k, Complex.normSq (K k false j)) + (∑ k, Complex.normSq (K k true j)) = 1 := by
  have h := congrArg (fun M : Matrix Bool Bool ℂ => (M j j).re) hK
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_bool, Matrix.one_apply_eq, Complex.re_sum, Complex.add_re,
    ← Finset.sum_add_distrib, Complex.one_re] at h ⊢
  convert h using 1
  apply Finset.sum_congr rfl
  intro k _
  have hn (z : ℂ) : (star z * z).re = Complex.normSq z := by
    rw [mul_comm]
    simpa only [Complex.ofReal_one, mul_one, one_mul] using weighted_norm z 1
  rw [hn, hn, add_comm]

private theorem receiver_population (a b c d p q : ℝ) :
    receiverChannel (dilation a b c d) (population p q) =
      population (a^2*p+d^2*q) (c^2*p+b^2*q) := by
  rw [receiver_indexed]
  ext i j
  cases i <;> cases j <;>
    simp [krausApply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, form, population, pow_two] <;> ring

private theorem complement_population (a b c d p q : ℝ) :
    complementaryChannel (dilation a b c d) (population p q) =
      population (a^2*p+b^2*q) (c^2*p+d^2*q) := by
  ext i j
  cases i <;> cases j <;>
    simp [complementaryChannel, traceLeft, indexedKrausDilation,
      Matrix.mul_apply, Matrix.conjTranspose_apply, form, population, pow_two] <;> ring

private theorem population_necessary (a b c d : ℝ)
    (h₀ : a^2+c^2=1) (h₁ : b^2+d^2=1) (h : IsDegradable (dilation a b c d)) :
    0 ≤ (a^2-c^2)*(b^2-d^2) := by
  obtain ⟨_, D, ⟨m, K, hK, hD⟩, hdeg⟩ := h
  let x := ∑ k, Complex.normSq (K k false false)
  let y := ∑ k, Complex.normSq (K k false true)
  have bound (j : Bool) : (∑ k, Complex.normSq (K k false j)) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨Finset.sum_nonneg (fun k _ => Complex.normSq_nonneg _),
      le_of_add_le_of_nonneg_left (isometry_column_norm K hK j).le
        (Finset.sum_nonneg (fun k _ => Complex.normSq_nonneg _))⟩
  have hpop (p q : ℝ) : a^2*p+b^2*q = (a^2*p+d^2*q)*x + (c^2*p+b^2*q)*y := by
    have he := hdeg (population p q)
    rw [receiver_population, complement_population, hD] at he
    have he' := congrArg (fun M : Matrix Bool Bool ℂ => (M false false).re) he
    change (population (a^2*p+b^2*q) (c^2*p+d^2*q) false false).re = _ at he'
    rw [kraus_population] at he'
    simpa only [population, Matrix.diagonal_apply_eq, Bool.false_eq_true, if_false,
      Complex.ofReal_re] using he'
  have heq : a^2-b^2 = (a^2-d^2)*(x-y) := by
    linear_combination hpop 1 0 - hpop 0 1 + y*h₀ - y*h₁
  have hle : |a^2-b^2| ≤ |a^2-d^2| := by
    rw [heq, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr
      ⟨by linarith [(bound false).1, (bound true).2],
        by linarith [(bound false).2, (bound true).1]⟩)
  have hsq := sq_le_sq.mpr hle
  calc
    0 ≤ (a^2-d^2)^2-(a^2-b^2)^2 := sub_nonneg.mpr hsq
    _ = (a^2-c^2)*(b^2-d^2) := by linear_combination (b^2-d^2)*(h₀-h₁)


private theorem kraus_sandwich {A B C D K : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Fintype K] (F : K → Matrix B A ℂ) (P : Matrix A C ℂ) (Q : Matrix D B ℂ) :
    krausApply (fun k => Q * F k * P) =
      fun ρ => conjSuperop Q (krausApply F (conjSuperop P ρ)) := by
  funext ρ
  simp only [krausApply, conjSuperop, Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.mul_assoc]

private theorem kraus_post_iso {A B C K : Type*} [Fintype B] [Fintype C] [Fintype K]
    [DecidableEq A] [DecidableEq B] (F : K → Matrix B A ℂ) (Q : Matrix C B ℂ) (hQ : Qᴴ * Q = 1)
    (hF : IsKrausFamily F) : IsKrausFamily (fun k => Q * F k) := by
  have h (k : K) : (Q * F k)ᴴ * (Q * F k) = (F k)ᴴ * F k := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ Q, hQ, Matrix.one_mul]
  simpa only [IsKrausFamily, h] using hF

private theorem kraus_pre_unitary {A B K : Type*} [Fintype A] [Fintype B] [Fintype K]
    [DecidableEq A] (F : K → Matrix B A ℂ) (P : Matrix A A ℂ) (hP : Pᴴ * P = 1)
    (hF : IsKrausFamily F) : IsKrausFamily (fun k => F k * P) := by
  unfold IsKrausFamily at hF ⊢
  have h (k : K) : (F k * P)ᴴ * (F k * P) = Pᴴ * ((F k)ᴴ * F k) * P := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simp only [h, ← Matrix.sum_mul, ← Matrix.mul_sum, hF, Matrix.mul_one, hP]

private theorem kraus_comp {A B C K L : Type*} [Fintype A] [Fintype B] [Fintype K] [Fintype L]
    (F : K → Matrix B A ℂ) (G : L → Matrix C B ℂ) :
    krausApply (fun lk : L × K => G lk.1 * F lk.2) = krausApply G ∘ krausApply F := by
  funext ρ
  simp only [krausApply, Function.comp_apply, Fintype.sum_prod_type, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem channel_comp {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] {P : Superop A B} {Q : Superop B C}
    (hP : IsChannel P) (hQ : IsChannel Q) : IsChannel (Q ∘ P) := by
  obtain ⟨m, F, hF, hP⟩ := hP
  obtain ⟨n, G, hG, hQ⟩ := hQ
  rw [show P = krausApply F from funext hP, show Q = krausApply G from funext hQ, ← kraus_comp]
  apply channel_of_kraus
  unfold IsKrausFamily at hG ⊢
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  unfold IsKrausFamily at hF
  refine Eq.trans ?_ hF
  apply Finset.sum_congr rfl
  intro k _
  have h (i : Fin n) : (G i * F k)ᴴ * (G i * F k) = (F k)ᴴ * ((G i)ᴴ * G i) * F k := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simp only [h, ← Matrix.sum_mul, ← Matrix.mul_sum, hG, Matrix.mul_one]

private theorem channel_conj {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (U : Matrix B A ℂ) (hU : Uᴴ * U = 1) : IsChannel (conjSuperop U) := by
  refine ⟨1, fun _ => U, ?_, ?_⟩ <;> simp [IsKrausFamily, krausApply, conjSuperop, hU]

private theorem trace_both {A B E : Type*} [Fintype A] [Fintype B] [Fintype E]
    (W : Matrix (B × E) A ℂ) (ρ : Matrix A A ℂ) :
    (complementaryChannel W ρ).trace = (receiverChannel W ρ).trace := by
  simp only [receiverChannel, complementaryChannel, traceLeft, traceRight, Matrix.trace, Matrix.diag_apply,
    Matrix.of_apply]
  exact Finset.sum_comm

private theorem trace_kraus {A B E : Type*} [Fintype A] [Fintype B] [Fintype E]
    (F : E → Matrix B A ℂ) (ρ : Matrix A A ℂ) :
    (krausApply F ρ).trace = ((∑ e, (F e)ᴴ * F e) * ρ).trace := by
  simp only [krausApply, Matrix.sum_mul, Matrix.trace_sum]
  exact Finset.sum_congr rfl (fun e _ => Matrix.trace_mul_cycle (F e) ρ (F e)ᴴ)

private theorem receiver_normal {A B E : Type*} [Fintype A] [Fintype B] [Fintype E] [DecidableEq A]
    (W : Matrix (B × E) A ℂ) (h : IsChannel (receiverChannel W)) : IsIsometry W := by
  obtain ⟨m, K, hK, h⟩ := h
  let L : E → Matrix B A ℂ := fun e => Matrix.of fun b a => W (b,e) a
  have hW : indexedKrausDilation L = W := rfl
  rw [← hW, isometry_indexed]
  unfold IsKrausFamily at hK ⊢
  rw [← hK]
  ext a c
  have he := congrArg Matrix.trace (h (Matrix.single c a (1:ℂ)))
  rw [← hW, receiver_indexed, trace_kraus, trace_kraus] at he
  simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, ite_and] using he

private def resetRow {E F : Type*} [DecidableEq F] (P : Matrix E E ℂ) (f : F) (e : E) :
    Matrix F E ℂ := Matrix.of fun i j => if i = f then P e j else 0

private theorem resetRow_gram {E F : Type*} [Fintype E] [Fintype F] [DecidableEq F]
    (P : Matrix E E ℂ) (f : F) :
    (∑ e, (resetRow P f e)ᴴ * resetRow P f e) = Pᴴ * P := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, resetRow,
    Matrix.of_apply, apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem resetRow_apply {E F : Type*} [Fintype E] [DecidableEq F]
    (P σ : Matrix E E ℂ) (f : F) :
    krausApply (resetRow P f) σ = (P * σ * Pᴴ).trace • Matrix.single f f (1:ℂ) := by
  ext i j
  by_cases hi : i = f <;> by_cases hj : j = f <;>
    simp [hi, hj, Ne.symm, resetRow, krausApply, Matrix.trace, Matrix.diag_apply, Matrix.sum_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply]

/-- Compress to the initial space of a partial isometry and reset the discarded part. -/
private theorem partial_retraction {E F : Type*} [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F] [Nonempty F] (J : Matrix E F ℂ) (hJ : J * Jᴴ * J = J) :
    ∃ R : Superop E F, IsChannel R ∧ ∀ σ, σ.trace = (Jᴴ * σ * J).trace →
      R σ = Jᴴ * σ * J := by
  let P : Matrix E E ℂ := 1 - J * Jᴴ
  have hP : Pᴴ = P := by simp [P, Matrix.conjTranspose_sub]
  have hPP : P * P = P := by
    have hJJ : (J * Jᴴ) * (J * Jᴴ) = J * Jᴴ := by
      rw [← Matrix.mul_assoc, hJ]
    simp [P, Matrix.mul_sub, Matrix.sub_mul, hJJ]
  let f : F := Classical.choice inferInstance
  let K : Option E → Matrix F E ℂ := fun e => e.elim Jᴴ (resetRow P f)
  have hK : IsKrausFamily K := by
    unfold IsKrausFamily
    simp [K, Fintype.sum_option, resetRow_gram, hP, hPP, P]
  refine ⟨krausApply K, channel_of_kraus K hK, fun σ hσ => ?_⟩
  have hzero : (P * σ * Pᴴ).trace = 0 := by
    rw [Matrix.trace_mul_cycle, hP, hPP]
    have htrace : (J * Jᴴ * σ).trace = (Jᴴ * σ * J).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [P, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, htrace, hσ, sub_self]
  simp only [krausApply, K, Fintype.sum_option, Option.elim_none, Option.elim_some,
    Matrix.conjTranspose_conjTranspose]
  change Jᴴ * σ * J + krausApply (resetRow P f) σ = _
  simp [resetRow_apply, hzero]

private theorem degrade_same_receiver {A B E F : Type} [Fintype A] [Fintype B] [Fintype E]
    [Fintype F] [DecidableEq A] [DecidableEq B] [DecidableEq E] [DecidableEq F]
    [Nonempty A] [Nonempty F] (W : Matrix (B × E) A ℂ) (V : Matrix (B × F) A ℂ)
    (hW : IsDegradable W) (hV : IsIsometry V) (heq : receiverChannel W = receiverChannel V) :
    IsDegradable V := by
  obtain ⟨_, D, hD, hdegrade⟩ := hW
  obtain ⟨J, hJ, _, hcomp⟩ :=
    (QAlgorithms.Papers.Independent.Claimed50.P48.complement_equivalence
      (receiverChannel W) (complementaryChannel V) (complementaryChannel W)
      ⟨V, heq.symm, rfl⟩ ⟨W, rfl, rfl⟩).1
  obtain ⟨R, hR, hRapply⟩ := partial_retraction J hJ
  refine ⟨hV, R ∘ D, channel_comp hD hR, fun ρ => ?_⟩
  rw [hcomp ρ, Function.comp_apply, ← heq, ← hdegrade]
  symm
  apply hRapply
  rw [← hcomp ρ, trace_both W, trace_both V, heq]

private theorem complement_entry {A B E : Type*} [Fintype A] [Fintype B]
    (K : E → Matrix B A ℂ) (ρ : Matrix A A ℂ) (i j : E) :
    complementaryChannel (indexedKrausDilation K) ρ i j =
      (K i * ρ * (K j)ᴴ).trace := by
  simp [complementaryChannel, traceLeft, indexedKrausDilation, Matrix.trace,
    Matrix.mul_apply, Matrix.conjTranspose_apply]

private theorem unitary_cancel {B : Type*} [Fintype B] [DecidableEq B]
    (V : Matrix.unitaryGroup B ℂ) (ρ : Matrix B B ℂ) :
    conjSuperop ((V:Matrix B B ℂ)ᴴ) (conjSuperop (V:Matrix B B ℂ) ρ) = ρ := by
  change (V:Matrix B B ℂ)ᴴ * ((V:Matrix B B ℂ) * ρ * (V:Matrix B B ℂ)ᴴ) *
    (V:Matrix B B ℂ)ᴴᴴ = ρ
  have h : (V:Matrix B B ℂ)ᴴ * V = 1 := Unitary.coe_star_mul_self V
  rw [Matrix.conjTranspose_conjTranspose]
  calc
    _ = ((V:Matrix B B ℂ)ᴴ * V) * ρ * ((V:Matrix B B ℂ)ᴴ * V) := by
      simp only [Matrix.mul_assoc]
    _ = ρ := by simp [h]

private theorem transform_degradable {E : Type*} [Fintype E] [DecidableEq E]
    (K : E → Matrix Bool Bool ℂ) (P Q : Matrix.unitaryGroup Bool ℂ)
    (h : IsDegradable (indexedKrausDilation K)) :
    IsDegradable (indexedKrausDilation (fun e => (Q:Matrix Bool Bool ℂ) * K e * (P:Matrix Bool Bool ℂ))) := by
  obtain ⟨hK, D, hD, hdeg⟩ := h
  have hQ : (Q:Matrix Bool Bool ℂ)ᴴ * Q = 1 := Unitary.coe_star_mul_self Q
  have hQ' : (Q:Matrix Bool Bool ℂ) * (Q:Matrix Bool Bool ℂ)ᴴ = 1 := Unitary.coe_mul_star_self Q
  have hP : (P:Matrix Bool Bool ℂ)ᴴ * P = 1 := Unitary.coe_star_mul_self P
  refine ⟨(isometry_indexed _).mpr (kraus_pre_unitary _ _ hP
    (kraus_post_iso K _ hQ ((isometry_indexed K).mp hK))),
    D ∘ conjSuperop ((Q:Matrix Bool Bool ℂ)ᴴ),
    channel_comp (channel_conj _ (by simpa only [Matrix.conjTranspose_conjTranspose] using hQ')) hD,
    fun ρ => ?_⟩
  rw [Function.comp_apply, receiver_indexed, kraus_sandwich, unitary_cancel,
    ← receiver_indexed, ← hdeg]
  ext i j
  rw [complement_entry, complement_entry]
  have ht (X : Matrix Bool Bool ℂ) : ((Q:Matrix Bool Bool ℂ) * X * (Q:Matrix Bool Bool ℂ)ᴴ).trace = X.trace := by
    rw [Matrix.trace_mul_cycle, hQ, Matrix.one_mul]
  convert ht (K i * conjSuperop (P:Matrix Bool Bool ℂ) ρ * (K j)ᴴ) using 1
  simp only [Matrix.conjTranspose_mul, conjSuperop, Matrix.mul_assoc]

private theorem indexed_relabel {B C E F : Type*} [Fintype C] [Fintype E] [Fintype F]
    (K : E → Matrix B C ℂ) (e : E ≃ F) : krausApply (K ∘ e.symm) = krausApply K := by
  funext ρ
  exact e.symm.sum_comp (fun i => K i * ρ * (K i)ᴴ)


private abbrev QMatrix := Matrix Bool Bool ℂ

private theorem det_bool (M : QMatrix) :
    M.det = M false false * M true true - M false true * M true false := by
  rw [← Matrix.det_submatrix_equiv_self finTwoEquiv M, Matrix.det_fin_two]
  rfl

private theorem unitary_det_norm (U : Matrix.unitaryGroup Bool ℂ) : ‖(U:QMatrix).det‖ = 1 := by
  have h := congrArg Matrix.det (Unitary.coe_star_mul_self U)
  change ((U:QMatrix)ᴴ * (U:QMatrix)).det = (1:QMatrix).det at h
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h
  have hn := congrArg norm h
  simp only [norm_mul, norm_star, norm_one] at hn
  nlinarith [norm_nonneg ((U:QMatrix).det)]

private theorem quadratic_coefficient (b c : ℝ) (h : ∀ t : ℝ, b*t+c*t^2 ≤ 0) : b = 0 := by
  have hmax : IsLocalMax (fun t : ℝ => b*t+c*t^2) 0 :=
    Filter.Eventually.of_forall (fun t => by simpa using h t)
  have hD : HasDerivAt (fun t : ℝ => b*t+c*t^2) b 0 := by
    simpa [Pi.add_def] using (((hasDerivAt_id (0:ℝ)).const_mul b).add
      (((hasDerivAt_id (0:ℝ)).pow 2).const_mul c))
  exact hmax.hasDerivAt_eq_zero hD

/-- Stationarity of the larger Schmidt product annihilates the mixed determinant term. -/
private theorem determinant_mixed_zero (a b : ℝ) (N : QMatrix)
    (h : ∀ z : ℂ, ‖(population a b + z • N).det‖ ≤ (1 + Complex.normSq z) * (a*b)) :
    (a:ℂ) * N true true + (b:ℂ) * N false false = 0 := by
  let w : ℂ := (a:ℂ) * N true true + (b:ℂ) * N false false
  have hdet (z : ℂ) : (population a b + z • N).det = (a:ℂ)*b + z*w + z^2*N.det := by
    simp [det_bool, w, population, Matrix.smul_apply]
    ring
  have hd (t : ℝ) (z : ℂ) (hz : Complex.normSq z = 1) :
      (t:ℂ).re * (z*w).re + t^2*((z^2*N.det).re-a*b) ≤ 0 := by
    have h' := (Complex.re_le_norm ((population a b + ((t:ℂ)*z) • N).det)).trans (h ((t:ℂ)*z))
    rw [Complex.normSq_mul, Complex.normSq_ofReal, hz, mul_one, hdet] at h'
    rw [show (t:ℂ)*z*w = (t:ℂ)*(z*w) by ring, mul_pow,
      show (t:ℂ)^2*z^2*N.det = ((t^2:ℝ):ℂ)*(z^2*N.det) by push_cast; ring,
      ← Complex.ofReal_mul, Complex.add_re, Complex.add_re, Complex.ofReal_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h'
    simpa using (show t * (z*w).re + t^2*((z^2*N.det).re-a*b) ≤ 0 by linarith)
  apply Complex.ext
  · simpa [w] using quadratic_coefficient (w.re) (((1:ℂ)^2*N.det).re-a*b) (fun t => by
      simpa [mul_comm] using hd t 1 (by simp))
  · have hi := quadratic_coefficient ((Complex.I*w).re) ((Complex.I^2*N.det).re-a*b) (fun t => by
      simpa [mul_comm] using hd t Complex.I (by simp [Complex.normSq_apply]))
    simp [Complex.mul_re] at hi
    change w.im = 0
    linarith

private def slot (W : Matrix (Bool × Bool) Bool ℂ) (j : Bool) : QMatrix :=
  Matrix.of fun b e => W (b,e) j

private def slotVec (W : Matrix (Bool × Bool) Bool ℂ) (x : EuclideanSpace ℂ Bool) : QMatrix :=
  Matrix.of fun b e => ∑ j, W (b,e) j * x j

private def frame (x : EuclideanSpace ℂ Bool) : QMatrix :=
  Matrix.of fun i j => if j then (if i then star (x false) else -star (x true)) else x i

private theorem frame_unitary (x : EuclideanSpace ℂ Bool) (hx : ‖x‖ = 1) :
    frame x ∈ Matrix.unitaryGroup Bool ℂ := by
  have hn := EuclideanSpace.norm_sq_eq x
  rw [hx, one_pow, Fintype.sum_bool, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq] at hn
  have hc : x false * star (x false) + x true * star (x true) = (1:ℂ) := by
    change x false * conj (x false) + x true * conj (x true) = _
    rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, add_comm, ← hn, Complex.ofReal_one]
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (frame x)ᴴ * frame x = 1
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, frame] <;>
    simp [mul_comm, add_comm] at hc ⊢ <;> exact hc

private theorem slotVec_continuous (W : Matrix (Bool × Bool) Bool ℂ) :
    Continuous fun x : EuclideanSpace ℂ Bool => ‖(slotVec W x).det‖ := by
  have hc (b e : Bool) : Continuous fun x : EuclideanSpace ℂ Bool => slotVec W x b e := by
    simp only [slotVec, Matrix.of_apply]
    fun_prop
  simp only [det_bool]
  exact ((hc false false).mul (hc true true) |>.sub ((hc false true).mul (hc true false))).norm

private theorem input_maximizer (W : Matrix (Bool × Bool) Bool ℂ) :
    ∃ P : Matrix.unitaryGroup Bool ℂ,
      ∀ z : ℂ, ‖(slot (W * (P:QMatrix)) false + z • slot (W * (P:QMatrix)) true).det‖ ≤
        (1 + Complex.normSq z) * ‖(slot (W * (P:QMatrix)) false).det‖ := by
  obtain ⟨x, hx, hmax⟩ := (isCompact_sphere (0 : EuclideanSpace ℂ Bool) 1).exists_isMaxOn
    (show (Metric.sphere (0 : EuclideanSpace ℂ Bool) 1).Nonempty from
      ⟨EuclideanSpace.single false 1, by simp [PiLp.norm_single]⟩)
    (slotVec_continuous W).continuousOn
  have hnorm : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  let P : Matrix.unitaryGroup Bool ℂ := ⟨frame x, frame_unitary x hnorm⟩
  refine ⟨P, fun z => ?_⟩
  let v : EuclideanSpace ℂ Bool := WithLp.toLp 2 (fun i => if i then z else 1)
  let y : EuclideanSpace ℂ Bool := WithLp.toLp 2 ((P:QMatrix) *ᵥ (fun i => v i))
  have hn : ‖y‖ ^ 2 = 1 + Complex.normSq z := by
    have hu : (P:QMatrix)ᴴ * (P:QMatrix) = 1 := Unitary.coe_star_mul_self P
    have hdot : star (fun i => y i) ⬝ᵥ (fun i => y i) = star (fun i => v i) ⬝ᵥ (fun i => v i) := by
      change star ((P:QMatrix) *ᵥ (fun i => v i)) ⬝ᵥ ((P:QMatrix) *ᵥ (fun i => v i)) = _
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hu, Matrix.vecMul_one]
    have hre := congrArg Complex.re hdot
    simpa [EuclideanSpace.norm_sq_eq, dotProduct, mul_comm, v, Complex.mul_conj,
      ← Complex.normSq_eq_norm_sq, add_comm] using hre
  have hy : ‖y‖ ≠ 0 := by
    intro hh
    rw [hh, zero_pow (by norm_num : 2 ≠ 0)] at hn
    linarith [Complex.normSq_nonneg z]
  let yz := (↑(‖y‖⁻¹) : ℂ) • y
  have hunit : ‖yz‖ = 1 := by
    simp [yz, norm_smul, hy]
  have hslot : slot (W * (P:QMatrix)) false = slotVec W x := by
    ext b e
    simp [slot, slotVec, Matrix.mul_apply, P, frame]
  have hS : slotVec W yz = (↑(‖y‖⁻¹) : ℂ) •
      (slot (W * (P:QMatrix)) false + z • slot (W * (P:QMatrix)) true) := by
    ext b e
    simp [yz, y, v, slotVec, slot, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Matrix.smul_apply]
    ring
  have hle := hmax (show yz ∈ Metric.sphere 0 1 by simpa [Metric.mem_sphere, dist_zero_right] using hunit)
  change ‖(slotVec W yz).det‖ ≤ ‖(slotVec W x).det‖ at hle
  rw [hS, Matrix.det_smul, Fintype.card_bool, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_pow, hn] at hle
  rw [hslot]
  have hnpos : 0 < 1 + Complex.normSq z := by linarith [Complex.normSq_nonneg z]
  rw [← div_eq_inv_mul, div_le_iff₀ hnpos, mul_comm] at hle
  exact hle


private theorem pureDensity_trace {A : Type*} [Fintype A] (ψ : EuclideanSpace ℂ A) :
    (pureDensity ψ).trace = (‖ψ‖ ^ 2 : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  simp only [Matrix.trace, Matrix.diag_apply, pureDensity, Matrix.of_apply,
    ← Complex.normSq_eq_norm_sq, Complex.mul_conj]

private theorem channel_preserves_density {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    {Φ : Superop A B} (hΦ : IsChannel Φ) {ρ : Matrix A A ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (Φ ρ) := by
  obtain ⟨m, K, hK, hΦ⟩ := hΦ
  rw [hΦ]
  exact ⟨posSemidef_sum _ fun k _ => hρ.1.mul_mul_conjTranspose_same (K k), by
    rw [trace_kraus, show ∑ e, (K e)ᴴ * K e = 1 from hK, Matrix.one_mul, hρ.2]⟩

private theorem pure_of_rank_lt_two (ρ : QMatrix) (hρ : IsDensityMatrix ρ)
    (hr : ρ.rank ≠ 2) : QAlgorithms.Papers.Independent.Information100.P08.IsPure ρ := by
  have hdet : ρ.det = 0 := by
    by_contra hn
    have h := Matrix.rank_mul_eq_right_of_isUnit_det ρ (1:QMatrix) (isUnit_iff_ne_zero.mpr hn)
    simp [Fintype.card_bool] at h
    exact hr h
  let hH := hρ.1.isHermitian
  let f := hH.eigenvalues
  have hz : f false * f true = 0 := by
    rw [hH.det_eq_prod_eigenvalues, Fintype.prod_bool, mul_comm] at hdet
    change (↑(f false) : ℂ) * ↑(f true) = 0 at hdet
    exact_mod_cast hdet
  have ht : (f false : ℂ) + (f true : ℂ) = 1 := by
    have ht := hρ.2
    rw [hH.trace_eq_sum_eigenvalues, Fintype.sum_bool, add_comm] at ht
    exact ht
  have hs (i : Bool) (hi : f i = 1) (hj : f (!i) = 0) :
      ρ = pureDensity (hH.eigenvectorBasis i) := by
    let U := hH.eigenvectorUnitary
    have hdiag : Matrix.diagonal (RCLike.ofReal ∘ f : Bool → ℂ) = Matrix.single i i 1 := by
      ext a b
      cases i <;> cases a <;> cases b <;> simp_all
    conv_lhs => rw [hH.spectral_theorem]
    change (U:QMatrix) * Matrix.diagonal (RCLike.ofReal ∘ f : Bool → ℂ) * (U:QMatrix)ᴴ = _
    rw [hdiag]
    ext b c
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, pureDensity, Matrix.single_apply,
      U, ite_and]
  rcases mul_eq_zero.mp hz with h | h
  · refine ⟨hH.eigenvectorBasis true, hH.eigenvectorBasis.orthonormal.1 true, hs true ?_ h⟩
    simpa [h] using ht
  · refine ⟨hH.eigenvectorBasis false, hH.eigenvectorBasis.orthonormal.1 false, hs false ?_ h⟩
    simpa [h] using ht

private theorem constant_not_degradable {E : Type} [Fintype E] [DecidableEq E]
    (W : Matrix (Bool × E) Bool ℂ) (hW : IsDegradable W)
    (φ : EuclideanSpace ℂ Bool) (hφ : IsState φ)
    (h : ∀ ρ : QMatrix, receiverChannel W ρ = ρ.trace • pureDensity φ) : False := by
  let V : Matrix (Bool × Bool) Bool ℂ := Matrix.of fun p a => if p.2 = a then φ p.1 else 0
  have hrec : receiverChannel V = receiverChannel W := by
    funext ρ
    rw [h]
    ext i j
    simp [receiverChannel, traceRight, Matrix.mul_apply, Matrix.conjTranspose_apply, V,
      Matrix.trace, Matrix.diag_apply, pureDensity, Matrix.smul_apply]
    ring
  have hn : φ false * conj (φ false) + φ true * conj (φ true) = 1 := by
    have ht := pureDensity_trace φ
    change ‖φ‖ = 1 at hφ
    rw [hφ] at ht
    simpa [Matrix.trace, Matrix.diag_apply, pureDensity, add_comm] using ht
  have hcomp : complementaryChannel V = id := by
    funext ρ
    ext i j
    have hh := congrArg (fun z : ℂ => ρ i j * z) hn
    cases i <;> cases j <;>
      simp [complementaryChannel, traceLeft, Matrix.mul_apply, Matrix.conjTranspose_apply, V] <;>
      linear_combination hh
  have hWchannel : IsChannel (receiverChannel W) := by
    let K : E → QMatrix := fun e => Matrix.of fun b a => W (b,e) a
    rw [show receiverChannel W = krausApply K from receiver_indexed K]
    exact channel_of_kraus K ((isometry_indexed _).1 hW.1)
  obtain ⟨_, D, _, hD⟩ := degrade_same_receiver W V hW
    (receiver_normal V (hrec.symm ▸ hWchannel)) hrec.symm
  have hdist (i : Bool) := hD (Matrix.single i i 1)
  simp_rw [hcomp, hrec, h, Matrix.trace_single_eq_same, one_smul, id_eq] at hdist
  have hfalse := (hdist false).trans ((hdist true).symm)
  simpa using congrArg (fun X : QMatrix => X false false) hfalse

private theorem dichotomy_degradable (Φ : Superop Bool Bool) (hΦ : IsChannel Φ)
    (hdeg : ∃ n : ℕ, ∃ W : Matrix (Bool × Fin n) Bool ℂ,
      receiverChannel W = Φ ∧ IsDegradable W) :
    (∃ V : QMatrix, IsIsometry V ∧ Φ = conjSuperop V) ∨
      ∃ W : Matrix (Bool × Fin 2) Bool ℂ, receiverChannel W = Φ := by
  classical
  let P (n : ℕ) := ∃ W : Matrix (Bool × Fin n) Bool ℂ, receiverChannel W = Φ
  have hP : ∃ n, P n := by
    obtain ⟨n, W, hW, _⟩ := hdeg
    exact ⟨n, W, hW⟩
  obtain ⟨V, hV⟩ := Nat.find_spec hP
  by_cases he : Nat.find hP = 0
  · have hi := receiver_normal V (hV.symm ▸ hΦ)
    have : IsEmpty (Fin (Nat.find hP)) := he.symm ▸ (inferInstance : IsEmpty (Fin 0))
    have hh := congrArg (fun M : QMatrix => M false false) hi
    simp [Matrix.mul_apply] at hh
  have : Nonempty (Fin (Nat.find hP)) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero he)
  obtain ⟨n, W, hW, hd⟩ := hdeg
  have hmin : QAlgorithms.Papers.Independent.Claimed50.P48.MinimalDilation (receiverChannel V) V :=
    ⟨rfl, fun r X hr => by simpa using Nat.find_min' hP ⟨X, hr.trans hV⟩⟩
  have hvdeg := degrade_same_receiver W V hd (receiver_normal V (hV.symm ▸ hΦ)) (hW.trans hV.symm)
  by_cases hfull : ∃ ψ : EuclideanSpace ℂ Bool, IsState ψ ∧ (Φ (pureDensity ψ)).rank = 2
  · have hr := fullRankPureOutput V hvdeg hmin (by simpa [hV, Fintype.card_bool] using hfull)
    have heq : Nat.find hP = 2 := by simpa [Fintype.card_bool] using hr
    exact Or.inr (heq ▸ (show P (Nat.find hP) from ⟨V,hV⟩))
  · have hpure (ψ : EuclideanSpace ℂ Bool) (hψ : IsState ψ) :
        QAlgorithms.Papers.Independent.Information100.P08.IsPure (Φ (pureDensity ψ)) := by
      have ht := pureDensity_trace ψ
      change ‖ψ‖ = 1 at hψ
      rw [hψ] at ht
      have hh : (Φ (pureDensity ψ)).rank ≠ 2 := fun he => hfull ⟨ψ,hψ,he⟩
      exact pure_of_rank_lt_two _ (channel_preserves_density hΦ
        ⟨Matrix.posSemidef_vecMulVec_self_star (fun i => ψ i), by simpa using ht⟩) hh
    rcases pureOutputDichotomy Φ hΦ hpure with h | ⟨φ,hφ,hconst,_⟩
    · exact Or.inl h.2.1
    · exact (constant_not_degradable W hd φ hφ (by simpa [hW] using hconst)).elim


private theorem conj_comp {A : Type*} [Fintype A] (P Q ρ : Matrix A A ℂ) :
    conjSuperop P (conjSuperop Q ρ) = conjSuperop (P*Q) ρ := by
  simp only [conjSuperop, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem orbit_symm {Φ Ψ : Superop Bool Bool} (h : RectangularUnitaryConjugate Φ Ψ) :
    RectangularUnitaryConjugate Ψ Φ := by
  obtain ⟨P,Q,h⟩ := h
  refine ⟨star P, star Q, fun ρ => ?_⟩
  rw [h]
  change Ψ ρ = conjSuperop ((Q:QMatrix)ᴴ)
    (conjSuperop (Q:QMatrix) (Ψ (conjSuperop (P:QMatrix) (conjSuperop ((P:QMatrix)ᴴ) ρ))))
  rw [unitary_cancel, conj_comp, show (P:QMatrix) * (P:QMatrix)ᴴ = 1 from Unitary.coe_mul_star_self P]
  simp [conjSuperop]

private theorem orbit_trans {Φ Ψ Ω : Superop Bool Bool} (h₀ : RectangularUnitaryConjugate Φ Ψ)
    (h₁ : RectangularUnitaryConjugate Ψ Ω) : RectangularUnitaryConjugate Φ Ω := by
  obtain ⟨P,Q,h₀⟩ := h₀
  obtain ⟨P',Q',h₁⟩ := h₁
  refine ⟨P'*P,Q*Q', fun ρ => ?_⟩
  rw [h₀,h₁,conj_comp,conj_comp]
  rfl

private def slices {E : Type*} (W : Matrix (Bool × E) Bool ℂ) (e : E) : QMatrix :=
  Matrix.of fun i j => W (i,e) j

private theorem receiver_slices {E : Type*} [Fintype E] (W : Matrix (Bool × E) Bool ℂ) :
    receiverChannel W = krausApply (slices W) := receiver_indexed (slices W)

private theorem receiver_input {E : Type*} [Fintype E] (W : Matrix (Bool × E) Bool ℂ)
    (P : QMatrix) : receiverChannel (W * P) = receiverChannel W ∘ conjSuperop P := by
  have h (e : E) : slices (W * P) e = slices W e * P := by ext i j; rfl
  rw [receiver_slices (W * P), receiver_slices W]
  rw [funext h]
  simpa [conjSuperop, Function.comp_def] using kraus_sandwich (slices W) P (1:QMatrix)

private theorem receiver_output {E : Type*} [Fintype E] (W : Matrix (Bool × E) Bool ℂ)
    (Q : QMatrix) : receiverChannel (indexedKrausDilation (fun e => Q * slices W e)) =
      conjSuperop Q ∘ receiverChannel W := by
  rw [receiver_indexed, receiver_slices]
  simpa [conjSuperop, Function.comp_def] using kraus_sandwich (slices W) (1:QMatrix) Q

private def outSlots (L R : QMatrix) (W : Matrix (Bool × Bool) Bool ℂ) :
    Matrix (Bool × Bool) Bool ℂ := Matrix.of fun p j => (L * slot W j * R) p.1 p.2

private theorem kraus_rotate (K : Bool → QMatrix) (R : Matrix.unitaryGroup Bool ℂ) :
    krausApply (fun e => ∑ f : Bool, (R:QMatrix) f e • K f) = krausApply K := by
  have hR : (R:QMatrix) * (R:QMatrix)ᴴ = 1 := Unitary.coe_mul_star_self R
  have hj (i j : Bool) := congrArg (fun M : QMatrix => M i j) hR
  funext ρ
  ext i j
  have hs (r s : Bool) :
      (R:QMatrix) r true * star ((R:QMatrix) s true) +
        (R:QMatrix) r false * star ((R:QMatrix) s false) = if r = s then 1 else 0 := by
    simpa only [Matrix.mul_apply, Fintype.sum_bool, Matrix.conjTranspose_apply, Matrix.one_apply]
      using hj r s
  simp only [krausApply, Fintype.sum_bool, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (norm := (simp; ring))
    (K true * ρ * (K true)ᴴ) i j * hs true true +
    (K true * ρ * (K false)ᴴ) i j * hs true false +
    (K false * ρ * (K true)ᴴ) i j * hs false true +
    (K false * ρ * (K false)ᴴ) i j * hs false false

private theorem receiver_outSlots (L : QMatrix) (R : Matrix.unitaryGroup Bool ℂ)
    (W : Matrix (Bool × Bool) Bool ℂ) : receiverChannel (outSlots L (R:QMatrix) W) =
      conjSuperop L ∘ receiverChannel W := by
  let W' := indexedKrausDilation (fun e => L * slices W e)
  have h (e : Bool) : slices (outSlots L (R:QMatrix) W) e =
      ∑ f : Bool, (R:QMatrix) f e • slices W' f := by
    ext b j
    simp [outSlots, slices, slot, W', indexedKrausDilation, Matrix.mul_apply]
    ring
  rw [receiver_slices (outSlots L (R:QMatrix) W), funext h, kraus_rotate,
    ← receiver_slices W', show receiverChannel W' = _ from receiver_output W L]

private theorem orbit_gauge (L R P : Matrix.unitaryGroup Bool ℂ)
    (W : Matrix (Bool × Bool) Bool ℂ) :
    RectangularUnitaryConjugate (receiverChannel (outSlots (L:QMatrix) (R:QMatrix) (W * (P:QMatrix))))
      (receiverChannel W) := by
  refine ⟨P,L,fun ρ => ?_⟩
  rw [receiver_outSlots, receiver_input]
  rfl

private theorem channel_of_orbit {Φ Ψ : Superop Bool Bool}
    (h : RectangularUnitaryConjugate Φ Ψ) (hΨ : IsChannel Ψ) : IsChannel Φ := by
  obtain ⟨P,Q,h⟩ := h
  rw [show Φ = conjSuperop (Q:QMatrix) ∘ Ψ ∘ conjSuperop (P:QMatrix) from funext h]
  exact channel_comp (channel_comp (channel_conj _ (Unitary.coe_star_mul_self P)) hΨ)
    (channel_conj _ (Unitary.coe_star_mul_self Q))

private theorem unitary_left_right (L R : Matrix.unitaryGroup Bool ℂ) (X Y : QMatrix) (z : ℂ) :
    ‖((L:QMatrix) * X * (R:QMatrix) + z • ((L:QMatrix) * Y * (R:QMatrix))).det‖ =
      ‖(X + z • Y).det‖ := by
  rw [show (L:QMatrix) * X * (R:QMatrix) + z • ((L:QMatrix) * Y * (R:QMatrix)) =
    (L:QMatrix) * (X + z • Y) * (R:QMatrix) by simp [Matrix.mul_add, Matrix.add_mul],
    Matrix.det_mul, Matrix.det_mul, norm_mul, norm_mul, unitary_det_norm, unitary_det_norm,
    one_mul, mul_one]


private theorem exists_phase (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ z = u * (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  refine ⟨z / (‖z‖ : ℂ), ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]
  · rw [div_mul_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hz)]

private theorem phase_unit (u : ℂ) (h : ‖u‖ = 1) : u * star u = 1 := by
  change u * conj u = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h, one_pow, Complex.ofReal_one]

private def diagPhase (u : ℂ) (h : ‖u‖ = 1) : Matrix.unitaryGroup Bool ℂ :=
  ⟨Matrix.diagonal (fun i : Bool => if i then u else 1), Matrix.mem_unitaryGroup_iff.mpr (by
    change Matrix.diagonal _ * (Matrix.diagonal _)ᴴ = _
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j
    cases i <;> cases j <;> simp
    exact phase_unit u h)⟩

private theorem traceless_offdiag (B : QMatrix) (hB : B.trace = 0) :
    ∃ U : Matrix.unitaryGroup Bool ℂ,
      (((U:QMatrix)ᴴ * B * (U:QMatrix)) false false = 0) ∧
        (((U:QMatrix)ᴴ * B * (U:QMatrix)) true true = 0) := by
  let H := B + Bᴴ
  have hH : H.IsHermitian := by
    change (B+Bᴴ)ᴴ = B+Bᴴ
    simp [add_comm]
  let V := hH.eigenvectorUnitary
  let C := (V:QMatrix)ᴴ * B * (V:QMatrix)
  have hV : (V:QMatrix) * (V:QMatrix)ᴴ = 1 := Unitary.coe_mul_star_self V
  have hdiag : (C + Cᴴ) false true = 0 := by
    have heq : C + Cᴴ = (V:QMatrix)ᴴ * H * (V:QMatrix) := by
      simp [C, H, Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul]
    rw [heq]
    have hspec := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at hspec
    change (V:QMatrix)ᴴ * H * (V:QMatrix) = _ at hspec
    rw [hspec]
    simp
  have hc : C true false = -star (C false true) := by
    rw [Matrix.add_apply, Matrix.conjTranspose_apply, add_eq_zero_iff_eq_neg] at hdiag
    simpa using (congrArg (fun t : ℂ => -star t) hdiag).symm
  have hct : C.trace = 0 := by
    change ((V:QMatrix)ᴴ * B * (V:QMatrix)).trace = 0
    rw [Matrix.trace_mul_cycle, hV, Matrix.one_mul, hB]
  have hCT : C false false + C true true = 0 := by
    simpa [Matrix.trace, Matrix.diag_apply, add_comm] using hct
  obtain ⟨z,hz,he⟩ := exists_phase (C false true)
  have hk : C false true * star z + C true false * z = 0 := by
    rw [hc, he, star_mul]
    simp only [Complex.star_def, Complex.conj_ofReal]
    ring
  let t := (Real.sqrt 2)⁻¹
  let x : EuclideanSpace ℂ Bool := WithLp.toLp 2 (fun i => (t:ℂ) * (if i then star z else 1))
  have htx : t^2 = 1/2 := by
    simp [t, inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), one_div]
  have hx : ‖x‖ = 1 := by
    have h := EuclideanSpace.norm_sq_eq x
    have ht : 0 ≤ t := inv_nonneg.mpr (Real.sqrt_nonneg _)
    simp only [x, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false,
      norm_mul, norm_star, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht,
      hz, mul_one] at h
    nlinarith [norm_nonneg x]
  let F : Matrix.unitaryGroup Bool ℂ := ⟨frame x, frame_unitary x hx⟩
  let D := (F:QMatrix)ᴴ * C * (F:QMatrix)
  have hD : D false false = 0 := by
    have hZZ : z * star z = 1 := phase_unit z hz

    calc
      _ = (t:ℂ)^2 * ((C false false + C true true) +
          (C false true * star z + C true false * z)) := by
        simp [D, F, frame, x, Matrix.mul_apply, Matrix.conjTranspose_apply]
        change z * star z = 1 at hZZ
        simp only [Complex.star_def] at hZZ
        linear_combination (t:ℂ)^2 * C true true * hZZ
      _ = 0 := by rw [hCT, hk, add_zero, mul_zero]
  have hD' : D true true = 0 := by
    have hf : (F:QMatrix) * (F:QMatrix)ᴴ = 1 := Unitary.coe_mul_star_self F
    have hd : D.trace = 0 := by dsimp [D]; rw [Matrix.trace_mul_cycle, hf, Matrix.one_mul, hct]
    simpa [Matrix.trace, Matrix.diag_apply, hD] using hd
  have hE (i : Bool) : (((↑(V*F) : QMatrix)ᴴ * B * (↑(V*F):QMatrix))) i i = D i i := by
    simp only [D,C,Submonoid.coe_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  exact ⟨V*F,(hE false).trans hD,(hE true).trans hD'⟩

private theorem slot_scaled_pair (a b : ℝ) (W : Matrix (Bool × Bool) Bool ℂ)
    (hA : slot W false = population a b)
    (hB₀ : slot W true false false = 0) (hB₁ : slot W true true true = 0) :
    ∃ (L P : Matrix.unitaryGroup Bool ℂ) (c d : ℝ), 0 ≤ c ∧ 0 ≤ d ∧
      outSlots (L:QMatrix) ((L:QMatrix)ᴴ) (W * (P:QMatrix)) = dilation a c b d := by
  let p := slot W true false true
  let q := slot W true true false
  obtain ⟨u, hu, hp⟩ := exists_phase p
  obtain ⟨v, hv, hq⟩ := exists_phase q
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (star (u*v)) (by norm_num : 0 < 2)
  have hw' : ‖w‖ = 1 := by
    have h := congrArg norm hw
    simp only [norm_pow, norm_star, norm_mul, hu, hv, mul_one] at h
    nlinarith [norm_nonneg w]
  let z := w*u
  have hz : ‖z‖ = 1 := by simp [z, hw', hu]
  let L := diagPhase z hz
  let P := diagPhase w hw'
  have hL : z * star z = 1 := phase_unit z hz
  have hu' : u * star u = 1 := phase_unit u hu
  have hw'' : w * star w = 1 := phase_unit w hw'
  have hfirst (i j : Bool) : slot (W * (P:QMatrix)) false i j = slot W false i j := by
    simp [slot, Matrix.mul_apply, P, diagPhase]
  have hsecond (i j : Bool) : slot (W * (P:QMatrix)) true i j = w * slot W true i j := by
    simp [slot, Matrix.mul_apply, P, diagPhase, mul_comm]
  have hbphase : z * (b:ℂ) * star z = (b:ℂ) := by
    calc
      _ = (b:ℂ) * (z * star z) := by ring
      _ = _ := by rw [hL, mul_one]
  have hp' : (w*p)*star z = (‖p‖:ℂ) := by
    calc
      _ = (w*star w)*(u*star u)*(‖p‖:ℂ) := by
        conv_lhs => rw [hp]
        simp only [z, star_mul]
        ring
      _ = _ := by rw [hu',hw'',one_mul,one_mul]
  have hq' : z*(w*q) = (‖q‖:ℂ) := by
    have hunit := phase_unit (u*v) (by simp [hu,hv])
    calc
      _ = (u*v)*w^2*(‖q‖:ℂ) := by
        conv_lhs => rw [hq]
        dsimp [z]
        ring
      _ = _ := by rw [hw,hunit,one_mul]
  refine ⟨L,P,‖q‖,‖p‖,norm_nonneg _,norm_nonneg _,?_⟩
  ext ⟨i,j⟩ k
  change ((L:QMatrix) * slot (W * (P:QMatrix)) k * (L:QMatrix)ᴴ) i j = form _ _ _ _ j i k
  cases k <;> cases i <;> cases j <;>
    simp [L, diagPhase, Matrix.mul_apply, hfirst, hsecond,
      hA, population, form, hB₀, hB₁] <;>
    first | exact hbphase | exact hp' | exact hq'

private theorem slot_diag_orthogonal (W : Matrix (Bool × Bool) Bool ℂ) (a b : ℝ)
    (hIso : IsIsometry W) (hA : slot W false = population a b) :
    a^2+b^2=1 ∧ (a:ℂ) * slot W true false false + (b:ℂ) * slot W true true true = 0 := by
  have he (i j : Bool) : (Wᴴ * W) i j = (1:QMatrix) i j := congrArg (fun M : QMatrix => M i j) hIso
  have hfirst (i j : Bool) : W (i,j) false = population a b i j :=
    congrArg (fun M : QMatrix => M i j) hA
  refine ⟨?_,?_⟩
  · have h := he false false
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      hfirst] at h
    have h' : (a:ℂ)^2+(b:ℂ)^2=1 := by simpa [population, pow_two, add_comm] using h
    exact_mod_cast h'
  · have h := he false true
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      hfirst, population, slot, add_comm] using h

private theorem slot_form_normalization (a b c d : ℝ) (h : IsIsometry (dilation a b c d)) :
    a^2+c^2=1 ∧ b^2+d^2=1 := by
  have hK := (isometry_indexed (form a b c d)).mp h
  have h₀ := isometry_column_norm _ hK false
  have h₁ := isometry_column_norm _ hK true
  exact ⟨by simpa [form, Complex.normSq_ofReal, pow_two, add_comm] using h₀,
    by simpa [form, Complex.normSq_ofReal, pow_two, add_comm] using h₁⟩

set_option maxHeartbeats 600000 in
/-- A two-dimensional dilation can be put in even/odd form by changes of local bases. -/
private theorem normal_form (W : Matrix (Bool × Bool) Bool ℂ) (hW : IsChannel (receiverChannel W)) :
    ∃ a b c d : ℝ, a^2+c^2=1 ∧ b^2+d^2=1 ∧ 0 ≤ c ∧ 0 ≤ d ∧
      RectangularUnitaryConjugate (receiverChannel W) (receiverChannel (dilation a b c d)) := by
  obtain ⟨P, hmax⟩ := input_maximizer W
  let W₀ := W * (P:QMatrix)
  obtain ⟨L,R,f,hf,hsvd⟩ := OAI.GAD.exists_unitary_singular_decomposition (slot W₀ false)
  let a := f false
  let b := f true
  let T := outSlots ((L:QMatrix)ᴴ) (R:QMatrix) W₀
  have hT : RectangularUnitaryConjugate (receiverChannel T) (receiverChannel W) := orbit_gauge (star L) R P W
  have hA : slot T false = population a b := by
    change (L:QMatrix)ᴴ * slot W₀ false * (R:QMatrix) = _
    rw [hsvd]
    have hL : (L:QMatrix)ᴴ * (L:QMatrix) = 1 := Unitary.coe_star_mul_self L
    have hR : (R:QMatrix)ᴴ * (R:QMatrix) = 1 := Unitary.coe_star_mul_self R
    change (L:QMatrix)ᴴ * ((L:QMatrix) * (Matrix.diagonal (fun i => (f i:ℂ))) * (R:QMatrix)ᴴ) * R = _
    calc
      _ = ((L:QMatrix)ᴴ * L) * Matrix.diagonal (fun i => (f i:ℂ)) * ((R:QMatrix)ᴴ * R) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hL,hR,Matrix.one_mul,Matrix.mul_one]
        ext i j
        cases i <;> rfl
  have hmaxT (z : ℂ) : ‖(population a b + z • slot T true).det‖ ≤
      (1+Complex.normSq z)*(a*b) := by
    have hd : ‖(population a b).det‖ = a*b := by
      rw [det_bool]
      simp [population, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hf false), abs_of_nonneg (hf true), a, b]
    rw [← hA, ← hd, ← hA]
    change ‖((L:QMatrix)ᴴ * slot W₀ false * (R:QMatrix) + z •
      ((L:QMatrix)ᴴ * slot W₀ true * (R:QMatrix))).det‖ ≤
      (1+Complex.normSq z)*‖((L:QMatrix)ᴴ * slot W₀ false * (R:QMatrix)).det‖
    rw [show ‖((L:QMatrix)ᴴ * slot W₀ false * (R:QMatrix)).det‖ = ‖(slot W₀ false).det‖ by
      have hd := unitary_left_right (star L) R (slot W₀ false) 0 0
      simpa only [zero_smul, add_zero, Unitary.coe_star, Matrix.star_eq_conjTranspose] using hd]
    rw [show (L:QMatrix)ᴴ = (↑(star L):QMatrix) from rfl, unitary_left_right]
    exact hmax z
  obtain ⟨hn,horth⟩ := slot_diag_orthogonal T a b (receiver_normal T (channel_of_orbit hT hW)) hA
  have hmix := determinant_mixed_zero a b (slot T true) hmaxT
  have hoff : ∃ S : Matrix (Bool × Bool) Bool ℂ,
      RectangularUnitaryConjugate (receiverChannel S) (receiverChannel T) ∧
      slot S false = population a b ∧ slot S true false false = 0 ∧ slot S true true true = 0 := by
    by_cases hab : a = b
    · have ha : (a:ℂ) ≠ 0 := by
        exact_mod_cast (show a ≠ 0 by intro ha; rw [← hab,ha] at hn; norm_num at hn)
      have ht : (slot T true).trace = 0 := by
        have h0 : (a:ℂ) * (slot T true).trace = 0 := by
          simpa [Matrix.trace, Matrix.diag_apply, ← hab, mul_add, add_comm] using horth
        exact (mul_eq_zero.mp h0).resolve_left ha
      obtain ⟨U, h₀, h₁⟩ := traceless_offdiag (slot T true) ht
      let S := outSlots ((U:QMatrix)ᴴ) (U:QMatrix) T
      have hS : RectangularUnitaryConjugate (receiverChannel S) (receiverChannel T) := by
        have hg := orbit_gauge (star U) U (1:Matrix.unitaryGroup Bool ℂ) T
        rw [show ((1:Matrix.unitaryGroup Bool ℂ):QMatrix) = 1 from rfl, Matrix.mul_one] at hg
        exact hg
      refine ⟨S,hS,?_,h₀,h₁⟩
      change (U:QMatrix)ᴴ * slot T false * (U:QMatrix) = population a b
      have hp : population a b = (a:ℂ) • (1:QMatrix) := by
        rw [← hab]
        ext i j
        simp [population, Matrix.one_apply, Matrix.diagonal_apply]
      rw [hA, hp, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      rw [show (U:QMatrix)ᴴ * (U:QMatrix) = 1 from Unitary.coe_star_mul_self U]
    · have hd : (a:ℂ)^2-(b:ℂ)^2 ≠ 0 := by
        have h₀ : a-b ≠ 0 := sub_ne_zero.mpr hab
        have h₁ : a+b ≠ 0 := by
          have hfa : 0 ≤ a := hf false
          have hfb : 0 ≤ b := hf true
          intro hh
          have : a=0 ∧ b=0 := ⟨by linarith,by linarith⟩
          norm_num [this.1,this.2] at hn
        exact_mod_cast (show a^2-b^2 ≠ 0 by rw [sq_sub_sq]; exact mul_ne_zero h₁ h₀)
      refine ⟨T, ⟨1,1,by simp [conjSuperop]⟩, hA, ?_, ?_⟩
      · have hzero : ((a:ℂ)^2-(b:ℂ)^2) * slot T true false false = 0 := by
          linear_combination (a:ℂ)*horth - (b:ℂ)*hmix
        exact (mul_eq_zero.mp hzero).resolve_left hd
      · have hzero : ((a:ℂ)^2-(b:ℂ)^2) * slot T true true true = 0 := by
          linear_combination (a:ℂ)*hmix - (b:ℂ)*horth
        exact (mul_eq_zero.mp hzero).resolve_left hd
  obtain ⟨S,hS,hAS,hBS₀,hBS₁⟩ := hoff
  obtain ⟨U,V,c,d,hc,hd,hUV⟩ := slot_scaled_pair a b S hAS hBS₀ hBS₁
  have hF := orbit_gauge U (star U) V S
  change RectangularUnitaryConjugate
    (receiverChannel (outSlots (U:QMatrix) ((U:QMatrix)ᴴ) (S * (V:QMatrix)))) _ at hF
  rw [hUV] at hF
  have hFW := orbit_trans hF (orbit_trans hS hT)
  obtain ⟨h₀,h₁⟩ := slot_form_normalization _ _ _ _
    (receiver_normal _ (channel_of_orbit hFW hW))
  exact ⟨a,c,b,d,h₀,h₁,by linarith [hf true],hd,orbit_symm hFW⟩

private theorem angle_of_pair (x y : ℝ) (h : x^2+y^2=1) (hy : 0 ≤ y) :
    ∃ θ : ℝ, Real.cos θ = x ∧ Real.sin θ = y := by
  have hx : |x| ≤ 1 := by
    rw [← abs_one, ← sq_le_sq]
    nlinarith [sq_nonneg y]
  obtain ⟨h₀,h₁⟩ := abs_le.mp hx
  refine ⟨Real.arccos x, Real.cos_arccos h₀ h₁, ?_⟩
  rw [Real.sin_arccos, show 1-x^2 = y^2 by linarith, Real.sqrt_sq_eq_abs, abs_of_nonneg hy]


private abbrev HasDegradableDilation (Φ : Superop Bool Bool) : Prop :=
  ∃ n : ℕ, ∃ W : Matrix (Bool × Fin n) Bool ℂ, receiverChannel W = Φ ∧ IsDegradable W

private theorem to_finite_dilation {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    (W : Matrix (Bool × E) Bool ℂ) (hW : IsDegradable W) : HasDegradableDilation (receiverChannel W) := by
  let e := Fintype.equivFin E
  let K := slices W ∘ e.symm
  let V := indexedKrausDilation K
  have hK : IsKrausFamily (slices W) := (isometry_indexed _).mp hW.1
  have hΦ := channel_of_kraus (slices W) hK
  have he : receiverChannel V = receiverChannel W := by
    rw [receiver_slices W, show receiverChannel V = krausApply K from receiver_indexed K]
    exact indexed_relabel (slices W) e
  have hn : Nonempty (Fin (Fintype.card E)) := ⟨e (Classical.choice inferInstance)⟩
  exact ⟨Fintype.card E,V,he,degrade_same_receiver W V hW
    (receiver_normal V (he.symm ▸ (receiver_slices W).symm ▸ hΦ)) he.symm⟩

private theorem degrade_orbit {Φ Ψ : Superop Bool Bool}
    (h : RectangularUnitaryConjugate Φ Ψ) (hΨ : HasDegradableDilation Ψ) :
    HasDegradableDilation Φ := by
  obtain ⟨P,Q,h⟩ := h
  obtain ⟨n,W,hW,hd⟩ := hΨ
  let K := slices W
  let V := indexedKrausDilation (fun e => (Q:QMatrix) * K e * (P:QMatrix))
  refine ⟨n,V,?_,transform_degradable K P Q hd⟩
  rw [show receiverChannel V = _ from receiver_indexed _, kraus_sandwich, ← receiver_slices W, hW]
  exact (funext h).symm

private theorem canonical_criterion (u v : ℝ) :
    HasDegradableDilation (rankTwoQubitMap u v) ↔ |Real.sin v| ≤ |Real.cos u| := by
  let α := (v-u)/2
  let β := (u+v)/2
  let T := dilation (Real.cos α) (Real.cos β) (Real.sin α) (Real.sin β)
  have hT : receiverChannel T = rankTwoQubitMap u v := by
    rw [rankTwoQubitMap, canonical_is_form]
    exact receiver_indexed _
  have ha := Real.cos_sq_add_sin_sq α
  have hb := Real.cos_sq_add_sin_sq β
  rw [← hT, angle_condition u v]
  constructor
  · rintro ⟨n,W,hW,hd⟩
    have hiso : IsIsometry T := (isometry_indexed _).mpr (normalized_form _ _ _ _ ha hb)
    exact population_necessary _ _ _ _ ha hb (degrade_same_receiver W T hd hiso hW)
  · intro h
    exact to_finite_dilation T (degradable_form _ _ _ _ ha hb h)

private theorem classification (Φ : Superop Bool Bool) (hΦ : IsChannel Φ) :
    HasDegradableDilation Φ ↔ ∃ u v : ℝ, |Real.sin v| ≤ |Real.cos u| ∧
      RectangularUnitaryConjugate Φ (rankTwoQubitMap u v) := by
  constructor
  · intro hdeg
    rcases dichotomy_degradable Φ hΦ hdeg with ⟨V,hV,h⟩ | ⟨W,hW⟩
    · refine ⟨0,0,by simp,1,⟨V,Matrix.mem_unitaryGroup_iff'.mpr hV⟩,fun ρ => ?_⟩
      have he : rankTwoQubitMap 0 0 = id := by
        have hK : canonicalKraus 0 0 = fun i : Bool => if i then 0 else 1 := by
          funext k b a
          cases k <;> cases b <;> cases a <;> simp [canonicalKraus]
        rw [rankTwoQubitMap,hK]
        funext X
        simp [krausApply]
      simp [h, he, conjSuperop]
    · let T := indexedKrausDilation (slices W ∘ finTwoEquiv.symm)
      have hT : receiverChannel T = Φ := by
        rw [show receiverChannel T = _ from receiver_indexed _, indexed_relabel, ← receiver_slices W, hW]
      obtain ⟨a,b,c,d,h₀,h₁,hc,hd,hn⟩ := normal_form T (hT.symm ▸ hΦ)
      obtain ⟨α,ha,hα⟩ := angle_of_pair a c h₀ hc
      obtain ⟨β,hb,hβ⟩ := angle_of_pair b d h₁ hd
      let u := β-α
      let v := α+β
      have hC : rankTwoQubitMap u v = receiverChannel (dilation a b c d) := by
        rw [receiver_indexed, rankTwoQubitMap, canonical_is_form,
          show (v-u)/2 = α by dsimp [u,v]; ring, show (u+v)/2 = β by dsimp [u,v]; ring,
          ha,hb,hα,hβ]
      rw [hT, ← hC] at hn
      exact ⟨u,v,(canonical_criterion u v).mp (degrade_orbit (orbit_symm hn) hdeg), hn⟩
  · rintro ⟨u,v,h,horbit⟩
    exact degrade_orbit horbit ((canonical_criterion u v).mpr h)

end QAlgorithms.Papers.Independent.Gap20.P19.QubitClassificationProof

/-- Cubitt–Ruskai–Smith, Corollary 6, including the unitary boundary. -/
theorem solution (Phi : Superop Bool Bool) (hPhi : IsChannel Phi) :
    (∃ envSize : ℕ, ∃ witness : Matrix (_ × Fin envSize) _ ℂ,
      receiverChannel witness = Phi ∧ IsDegradable witness) ↔
      ∃ u v : ℝ, |Real.sin v| ≤ |Real.cos u| ∧
        RectangularUnitaryConjugate Phi (rankTwoQubitMap u v) :=
  QAlgorithms.Papers.Independent.Gap20.P19.QubitClassificationProof.classification Phi hPhi
