-- Prove2me | solution 1 for FourierDimTesting102.Quantum.fourier_state_one_query
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:37:33.851477+00:00
-- url     : https://prove2.me/submissions/1404d20d-ec4a-47bd-84cd-907de7d83004

import Definitions.hex_5c.hex_14.Def_FourierDimTesting102_Quantum_Algorithm

namespace FourierDimTesting102.Quantum
namespace AmpA

open QAlgorithms

theorem neg_boolfn {n : ℕ} (f : BoolFn n) : (-f : V n → Bool) = f := by
  funext x; simp only [Pi.neg_apply]; cases f x <;> rfl

theorem xor_mul_self {n : ℕ} (f : BoolFn n) : xorOracle f * xorOracle f = 1 := by
  have h := xorOracle_mul_neg f
  rwa [neg_boolfn] at h

/-- the oracle extended by the one-point workspace -/
noncomputable abbrev Ox {n : ℕ} (f : BoolFn n) : Matrix (Reg n) (Reg n) ℂ :=
  Matrix.kronecker (xorOracle f) (1 : Matrix (Fin 1) (Fin 1) ℂ)

theorem Ox_mul_self {n : ℕ} (f : BoolFn n) : Ox f * Ox f = 1 := by
  simp [Ox, ← Matrix.mul_kronecker_mul, xor_mul_self]

theorem prepOp_mul_self {n : ℕ} (f : BoolFn n) : prepOp f * prepOp f = 1 := by
  unfold prepOp
  have h1 := hadAll_mul_self n
  have h2 := Ox_mul_self f
  simp only [Ox] at h2
  calc hadAll n * Matrix.kronecker (xorOracle f) 1 * hadAll n *
        (hadAll n * Matrix.kronecker (xorOracle f) 1 * hadAll n)
      = hadAll n * (Matrix.kronecker (xorOracle f) 1 * (hadAll n * hadAll n) *
          Matrix.kronecker (xorOracle f) 1) * hadAll n := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h1, Matrix.mul_one, h2, Matrix.mul_one, h1]

theorem Ox_apply {n : ℕ} (f : BoolFn n) (y x : V n) (d c : Bool) (v w : Fin 1) :
    Ox f ((y, d), v) ((x, c), w) = if y = x ∧ d = c + f x then 1 else 0 := by
  have h3 : v = w := Subsingleton.elim _ _
  subst h3
  show xorOracle f (y, d) (x, c) * (1 : Matrix (Fin 1) (Fin 1) ℂ) v v = _
  simp [xorOracle]

theorem hadAll_apply (n : ℕ) (s x : V n) (b c : Bool) (v w : Fin 1) :
    hadAll n ((s, b), v) ((x, c), w) = hadV n s x * hadamard b c := by
  have h3 : v = w := Subsingleton.elim _ _
  subst h3
  show hadV n s x * hadamard b c * (1 : Matrix (Fin 1) (Fin 1) ℂ) v v = _
  simp

theorem hadamard_inner (b b' e : Bool) :
    ∑ c : Bool, hadamard b (c + e) * hadamard c b' =
      if b = b' then (if b && e then -1 else 1) else 0 := by
  have hs : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  have t1 : (true + false : Bool) = true := rfl
  have t2 : (false + true : Bool) = true := rfl
  have t3 : (true + true : Bool) = false := rfl
  have t4 : (false + false : Bool) = false := rfl
  cases b <;> cases b' <;> cases e <;>
    simp only [Fintype.sum_bool, t1, t2, t3, t4, hadamard, Matrix.of_apply] <;>
    simp <;> first | linear_combination 2 * hs | linear_combination (-2) * hs | linear_combination hs | linear_combination (-1) * hs

/-- Explicit block form of the preparation operator. -/
theorem prepOp_apply {n : ℕ} (f : BoolFn n) (p q : Reg n) :
    prepOp f p q = if p.1.2 = q.1.2 then
      (if p.1.2 then ((coeff f (p.1.1 + q.1.1) : ℝ) : ℂ) else if p.1.1 = q.1.1 then 1 else 0)
      else 0 := by
  have hOx : ∀ (M : Matrix (Reg n) (Reg n) ℂ) (p t : Reg n),
      (M * Ox f) p t = M p ((t.1.1, t.1.2 + f t.1.1), t.2) := by
    rintro M p ⟨⟨x, c⟩, w⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single ((x, c + f x), w)]
    · rw [Ox_apply, if_pos ⟨rfl, rfl⟩, mul_one]
    · rintro ⟨⟨y, d⟩, v⟩ _ hr
      have : Ox f ((y, d), v) ((x, c), w) = 0 := by
        rw [Ox_apply, if_neg]
        rintro ⟨h1, h2⟩
        apply hr
        have h3 : v = w := Subsingleton.elim _ _
        rw [h1, h2, h3]
      rw [this, mul_zero]
    · simp
  have hsq : ∀ (s s' x : V n), hadV n s x * hadV n x s' =
      ((((2 : ℝ) ^ n)⁻¹ * chi (s + s') x : ℝ) : ℂ) := by
    intro s s' x
    have hsq' : ((Real.sqrt (2 ^ n))⁻¹ * (Real.sqrt (2 ^ n))⁻¹ : ℝ) = (2 ^ n : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    simp only [hadV, Matrix.of_apply]
    rw [← Complex.ofReal_mul, chi_comm x s', chi_add_left, ← hsq']
    congr 1; ring
  have hexp : prepOp f p q = ∑ x : V n, hadV n p.1.1 x * hadV n x q.1.1 *
      (if p.1.2 = q.1.2 then (if p.1.2 && f x then -1 else 1) else 0) := by
    unfold prepOp
    rw [Matrix.mul_apply]
    simp only [show Matrix.kronecker (xorOracle f) (1 : Matrix (Fin 1) (Fin 1) ℂ) = Ox f from rfl,
      hOx]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    obtain ⟨⟨s, b⟩, w⟩ := p
    obtain ⟨⟨s', b'⟩, w'⟩ := q
    simp only [Fintype.sum_unique, hadAll_apply]
    rw [← hadamard_inner b b' (f x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [hexp]
  by_cases hb : p.1.2 = q.1.2
  · simp only [if_pos hb]
    cases hp : p.1.2
    · simp only [Bool.false_and, Bool.false_eq_true, if_false, mul_one]
      have := congrFun (congrFun (hadV_mul_self n) p.1.1) q.1.1
      rw [Matrix.mul_apply] at this
      rw [this, Matrix.one_apply]
    · simp only [Bool.true_and, if_true]
      simp only [hsq]
      rw [coeff, boolFourier, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [toSign, signOf, chi]
      cases f x <;> simp <;> ring
  · simp [hb]


theorem act_apply {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) (p : ι) :
    (act M v) p = ∑ q, M p q * v q := rfl

theorem act_mul {ι : Type} [Fintype ι] (M N : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    act (M * N) v = act M (act N v) := by
  simp [act, Matrix.mulVec_mulVec]

theorem prepOp_act_act {n : ℕ} (f : BoolFn n) (v : EuclideanSpace ℂ (Reg n)) :
    act (prepOp f) (act (prepOp f) v) = v := by
  rw [← act_mul, prepOp_mul_self]; simp [act]

theorem prepOp_star {n : ℕ} (f : BoolFn n) : star (prepOp f) = prepOp f := by
  ext p q
  rw [Matrix.star_apply, prepOp_apply, prepOp_apply]
  by_cases hb : q.1.2 = p.1.2
  · rw [if_pos hb, if_pos hb.symm, hb]
    cases p.1.2
    · by_cases h : q.1.1 = p.1.1
      · simp [h]
      · simp [h, Ne.symm h]
    · simp [add_comm]
  · rw [if_neg hb, if_neg (Ne.symm hb)]; simp

open Classical in
/-- The two-parameter family `α Ψ_G + β Ψ_B` (target bit `1`). -/
noncomputable def vec2 {n : ℕ} (f : BoolFn n) (W : Submodule (ZMod 2) (V n)) (α β : ℝ) :
    EuclideanSpace ℂ (Reg n) :=
  WithLp.toLp 2 fun p => if p.1.2 then ((coeff f p.1.1 * (if p.1.1 ∈ W then β else α) : ℝ) : ℂ)
    else 0

theorem vec2_apply {n : ℕ} (f : BoolFn n) (W : Submodule (ZMod 2) (V n)) (α β : ℝ) (p : Reg n) :
    open Classical in
    vec2 f W α β p = if p.1.2 then ((coeff f p.1.1 * (if p.1.1 ∈ W then β else α) : ℝ) : ℂ)
      else 0 := rfl

theorem prep_init {n : ℕ} (f : BoolFn n) (W : Submodule (ZMod 2) (V n)) :
    act (prepOp f) (ket (initIndex n)) = vec2 f W 1 1 := by
  ext p
  rw [act_apply, Finset.sum_eq_single (initIndex n)]
  · rw [vec2_apply, prepOp_apply]
    simp only [initIndex, ket, PiLp.single_apply, if_true, mul_one, add_zero]
    cases p.1.2 <;> simp
  · intro q _ hq
    simp [ket, PiLp.single_apply, hq]
  · simp


theorem prepAlg_final {n : ℕ} (f : BoolFn n) :
    (prepAlg n).finalState (xorOracle f) = act (prepOp f) (ket (initIndex n)) := by
  show act (hadAll n) (act (Ox f) (act (hadAll n) (ket (initIndex n)))) = _
  rw [← act_mul, ← act_mul]; rfl

theorem lemma_3_1 (n : ℕ) (f : BoolFn n) :
    (prepAlg n).finalState (xorOracle f) =
      tensorVec (tensorVec (fourierState f) (ket true)) (ket (0 : Fin 1)) := by
  rw [prepAlg_final, prep_init f ⊥]
  ext p
  obtain ⟨⟨s, b⟩, w⟩ := p
  have hw : w = 0 := Subsingleton.elim _ _
  subst hw
  rw [vec2_apply]
  simp only [tensorVec, fourierState, ket, PiLp.single_apply, mul_one]
  cases b <;> simp

end AmpA
end FourierDimTesting102.Quantum

open FourierDimTesting102.Quantum QAlgorithms in
theorem solution (n : ℕ) (f : BoolFn n) :
    (prepAlg n).finalState (xorOracle f) =
      tensorVec (tensorVec (fourierState f) (ket true)) (ket (0 : Fin 1)) :=
  FourierDimTesting102.Quantum.AmpA.lemma_3_1 n f
