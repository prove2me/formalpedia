-- Prove2me | solution 1 for SymBreakQGT.lemma_B_1
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T06:12:38.057016+00:00
-- url     : https://prove2.me/submissions/b956e7cd-a3d6-43eb-8b70-6dd51888c8d7

import Mathlib
import Definitions.hex_03.hex_d7.Def_SymBreakQGT_Cutoff

open Matrix SymBreakQGT ShadowTomography.UpperBound
open scoped ComplexOrder Matrix.Norms.L2Operator
noncomputable section

namespace CutoffTail
variable {d : Type} [Fintype d]
def avg (p v : d → ℝ) (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ x : Fin n → d, (∏ i, p (x i)) * f (∑ i, v (x i))

lemma splitAvg (p v : d → ℝ) (n : ℕ) (f : ℝ → ℝ) :
    avg p v (n+1) f = ∑ a, p a * avg p v n (fun u => f (v a + u)) := by
  unfold avg
  rw [← (Fin.consEquiv (n := n) (fun _ => d)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.consEquiv, mul_assoc]

lemma moments (p v : d → ℝ) (h1 : ∑ a, p a = 1) (h0 : ∑ a, p a * v a = 0)
    (a b : ℝ) (ha : ∑ i, p i * v i ^ 2 = a) (hb : ∑ i, p i * v i ^ 4 = b) (n : ℕ) :
    avg p v n (fun _ => 1) = 1 ∧ avg p v n id = 0 ∧
    avg p v n (fun x => x ^ 2) = n * a ∧
    avg p v n (fun x => x ^ 4) = 3 * (n : ℝ)^2 * a^2 + n * (b - 3 * a^2) := by
  induction n with
  | zero => simp [avg]
  | succ n ih =>
    obtain ⟨hN,hM,hS,hF⟩ := ih
    let m := avg p v n (fun t => t^3)
    have hfirst (z : ℝ) : avg p v n (fun t => z + t) = z := by
      calc
        _ = z * avg p v n (fun _ => 1) + avg p v n id := by
          unfold avg
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by simp only [id_eq]; ring
        _ = _ := by rw [hN,hM]; ring
    have hsecond (z : ℝ) : avg p v n (fun t => (z + t)^2) = z^2 + n * a := by
      calc
        _ = z^2 * avg p v n (fun _ => 1) + 2 * z * avg p v n id + avg p v n (fun t => t^2) := by
          unfold avg
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, id_eq]
          exact Finset.sum_congr rfl fun i _ => by simp only [← Finset.mul_sum]; ring
        _ = _ := by rw [hN,hM,hS]; ring
    have hfourth (z : ℝ) : avg p v n (fun t => (z + t)^4) =
        z^4 + z^2 * (6 * n * a) + z * (4*m) + avg p v n (fun t => t^4) := by
      calc
        _ = z^4 * avg p v n (fun _ => 1) + 4 * z^3 * avg p v n id +
          6 * z^2 * avg p v n (fun t => t^2) + 4*z*m + avg p v n (fun t => t^4) := by
          unfold m avg
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, id_eq]
          exact Finset.sum_congr rfl fun i _ => by simp only [← Finset.mul_sum]; ring
        _ = _ := by rw [hN,hM,hS]; ring
    refine ⟨?_,?_,?_,?_⟩
    · rw [splitAvg]; simpa only [hN, mul_one]
    · rw [splitAvg]; simp only [id_eq, hfirst, h0]
    · rw [splitAvg]
      simp only [hsecond, mul_add, Finset.sum_add_distrib, ha, ← Finset.sum_mul, h1, Nat.cast_add, Nat.cast_one]
      ring
    · rw [splitAvg]
      simp only [hfourth, mul_add, Finset.sum_add_distrib, hb, ← mul_assoc, ← Finset.sum_mul, h1, h0, ha,
        hF, Nat.cast_add, Nat.cast_one]
      ring

end CutoffTail
namespace CutoffTail
variable {d : Type} [Fintype d] [DecidableEq d]

omit [DecidableEq d] in
lemma tensor_apply_mul {n : ℕ} (A : Fin n → Matrix d d ℂ)
    (P : Matrix (Fin n → d) (Fin n → d) ℂ)
    (hp : ∀ x y, P x y = ∏ j, A j (x j) (y j))
    (B : Matrix d d ℂ) (x y : Fin n → d) :
    (P * tensorPow B n) x y = ∏ j, (A j * B) (x j) (y j) := by
  simp only [Matrix.mul_apply, hp, tensorPow, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

omit [DecidableEq d] in
lemma tensor_mul (A B : Matrix d d ℂ) (n : ℕ) :
    tensorPow (A * B) n = tensorPow A n * tensorPow B n := by
  ext x y
  exact (tensor_apply_mul (fun _ => A) _ (fun _ _ => rfl) B x y).symm

omit [Fintype d] [DecidableEq d] in
lemma tensor_star (A : Matrix d d ℂ) (n : ℕ) :
    tensorPow (Aᴴ) n = (tensorPow A n)ᴴ := by
  ext x y
  simp [tensorPow, star_prod]

omit [Fintype d] in
lemma tensor_one (n : ℕ) : tensorPow (1 : Matrix d d ℂ) n = 1 := by
  ext x y
  simp [tensorPow, Matrix.one_apply, Finset.prod_ite_zero, funext_iff]

omit [Fintype d] in
lemma site_prod (A : Matrix d d ℂ) {n : ℕ} (k : Fin n) (x y : Fin n → d) :
    siteOp A n k x y = ∏ j, (if j = k then A else 1) (x j) (y j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), if_pos rfl]
  simp only [siteOp, Matrix.of_apply]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [if_neg (Finset.mem_erase.mp hj).1, Matrix.one_apply]

lemma tensor_site (A U : Matrix d d ℂ) (v : d → ℝ)
    (h : A * U = U * diagonal (fun i => (v i : ℂ))) (n : ℕ) :
    siteSum A n * tensorPow U n =
      tensorPow U n * diagonal (fun y => (((∑ i, v (y i)) : ℝ) : ℂ)) := by
  ext x y
  rw [siteSum, Finset.sum_mul, Matrix.sum_apply, Matrix.mul_diagonal, Complex.ofReal_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tensor_apply_mul (fun j => if j = k then A else 1) _ (site_prod A k) U,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), if_pos rfl, h, Matrix.mul_diagonal]
  unfold tensorPow
  rw [← Finset.mul_prod_erase _ (fun j => U (x j) (y j)) (Finset.mem_univ k), mul_right_comm]
  congr 2
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [if_neg (Finset.mem_erase.mp hj).1, one_mul]

end CutoffTail
namespace CutoffTail
variable {d : Type} [Fintype d] [DecidableEq d] {A U σ : Matrix d d ℂ} {v : d → ℝ}

def diagR (v : d → ℝ) : Matrix d d ℂ := diagonal fun i => (v i : ℂ)

lemma spectral (h : A.IsHermitian) :
    A * (h.eigenvectorUnitary : Matrix d d ℂ) =
      (h.eigenvectorUnitary : Matrix d d ℂ) * diagR h.eigenvalues := by
  conv_lhs => lhs; rw [h.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rw [Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.mul_one]
  rfl

lemma hermAct (hu : U * Uᴴ = 1) (h : A * U = U * diagR v) (f : ℝ → ℝ) :
    hermFun f A * U = U * diagR (f ∘ v) := by
  have ha : A.IsHermitian := by
    have hh : A = U * diagR v * Uᴴ := by rw [← h, Matrix.mul_assoc, hu, Matrix.mul_one]
    rw [hh]
    have he : (diagR v)ᴴ = diagR v := by simp [diagR]
    change (U * diagR v * Uᴴ)ᴴ = _
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, he, Matrix.mul_assoc]
  rw [hermFun, dif_pos ha, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  let W : Matrix d d ℂ := ha.eigenvectorUnitary
  have hw : W * Wᴴ = 1 := Unitary.coe_mul_star_self _
  have he : diagR ha.eigenvalues * (Wᴴ * U) = Wᴴ * U * diagR v := by
    have he' : diagR ha.eigenvalues * Wᴴ = Wᴴ * A := by
      have x := congrArg Matrix.conjTranspose (spectral ha)
      rw [conjTranspose_mul, ha.eq, conjTranspose_mul] at x
      have hD : (diagR ha.eigenvalues)ᴴ = diagR ha.eigenvalues := by
        simp [diagR]
      rw [hD] at x
      exact x.symm
    rw [← Matrix.mul_assoc, he', Matrix.mul_assoc, h, Matrix.mul_assoc]
  have hf : diagR (f ∘ ha.eigenvalues) * (Wᴴ * U) = Wᴴ * U * diagR (f ∘ v) := by
    ext i j
    have hh := congrArg (fun M : Matrix d d ℂ => M i j) he
    simp only [diagR, diagonal_mul, mul_diagonal, Function.comp_apply] at hh ⊢
    by_cases hz : (Wᴴ * U) i j = 0
    · simp [hz]
    rw [mul_comm] at hh
    have heq := Complex.ofReal_injective (mul_left_cancel₀ hz hh)
    rw [heq, mul_comm]
  change W * diagR (f ∘ ha.eigenvalues) * Wᴴ * U = _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hf, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hw, Matrix.one_mul]

lemma traceDiag (hu : U * Uᴴ = 1) (h : A * U = U * diagR v)
    (p : d → ℝ) (hp : ∀ i, (Uᴴ * σ * U) i i = (p i : ℂ)) (r : ℕ) :
    (σ * A^r).trace.re = ∑ i, p i * v i ^ r := by
  have hpow : ∀ k : ℕ, A ^ k * U = U * diagR v ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih,
        Matrix.mul_assoc, pow_succ]
  have he : A^r = U * diagR v ^ r * Uᴴ := by
    rw [← hpow, Matrix.mul_assoc, hu, Matrix.mul_one]
  rw [he, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc,
    diagR, diagonal_pow, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.mul_diagonal, hp, ← Complex.ofReal_pow]

end CutoffTail
namespace CutoffTail

lemma pointwise {η : ℝ → ℝ} {R x : ℝ} {n : ℕ} (hη : IsCutoff η R) (hn : 0 < n)
    (hx : 0 < x) (t : ℝ) :
    (tauCut η n x t - t)^2 ≤ (R+1)^2 / (x^2*n) * t^4 := by
  let r := x * Real.sqrt n
  have hr : 0 < r := by unfold r; positivity
  have hR := hη.2.2.2.2
  have hr' : x^2 * n = r^2 := by unfold r; rw [mul_pow, Real.sq_sqrt (by positivity)]
  change (r * η (t/r) - t)^2 ≤ _
  rw [hr']
  rcases le_total |t| r with ht|ht
  · rw [hη.2.2.1 _ (by rw [abs_div, abs_of_pos hr, div_le_iff₀ hr, one_mul]; exact ht),
        mul_div_cancel₀ _ hr.ne', sub_self, zero_pow (by decide : 2 ≠ 0)]
    positivity
  have hb : |r * η (t/r) - t| ≤ (R+1)*|t| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hr, add_mul, one_mul, mul_comm R]
    apply add_le_add_left; exact (mul_le_mul ht (hη.2.2.2.1 _) (abs_nonneg _) (abs_nonneg _))
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans ?_
  rw [mul_pow, sq_abs, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc,
    show t ^ 4 = t ^ 2 * t ^ 2 by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (by simpa only [sq_abs] using pow_le_pow_left₀ hr.le ht 2) (sq_nonneg _)) (sq_nonneg _)

variable {d : Type} [Fintype d]

lemma scalarTail {p v : d → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (h0 : ∑ i, p i * v i = 0) {a b : ℝ} (ha : ∑ i, p i * v i^2 = a)
    (hb : ∑ i, p i * v i^4 = b) {η : ℝ → ℝ} {R x : ℝ} {n : ℕ} (hη : IsCutoff η R)
    (hn : 0 < n) (hx : 0 < x) :
    avg p v n (fun t => (tauCut η n x t - t)^2) ≤
      ((R + 1)^2 * (3 * a^2 + |b - 3 * a^2|)) / x^2 * n := by
  calc
    _ ≤ ((R+1)^2 / (x^2*n)) * avg p v n (fun t => t^4) := by
      unfold avg
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (pointwise hη hn hx _) (Finset.prod_nonneg fun _ _ => hp _)
    _ ≤ ((R+1)^2 / (x^2*n)) * ((n : ℝ)^2 * (3 * a^2 + |b - 3 * a^2|)) := by
      rw [(moments p v h1 h0 a b ha hb n).2.2.2]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
      have hh := mul_le_mul_of_nonneg_left (le_abs_self (b - 3 * a^2)) (Nat.cast_nonneg (α := ℝ) n)
      linarith [mul_le_mul_of_nonneg_right (show (n : ℝ) ≤ (n : ℝ)^2 by nlinarith)
        (abs_nonneg (b - 3 * a^2))]
    _ = _ := by field_simp

lemma scalarConstant {p v : d → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    {a b M R : ℝ} (ha : ∑ i, p i * v i^2 = a)
    (hb : ∑ i, p i * v i^4 = b) (hM : ∀ i, |v i| ≤ M) :
    (R + 1)^2 * (3 * a^2 + |b - 3 * a^2|) ≤ 5 * (R + 1)^2 * M^4 := by
  have ha0 : 0 ≤ a := ha ▸ Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
  have ha' : a ≤ M^2 := by
    rw [← ha, ← one_mul (M^2), ← h1, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (by simpa using pow_le_pow_left₀ (abs_nonneg _) (hM i) 2) (hp i)
  have hb' : b ≤ M^4 := by
    rw [← hb, ← one_mul (M^4), ← h1, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (by rw [show (4:ℕ)=2*2 by decide, pow_mul, pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) (by simpa using pow_le_pow_left₀ (abs_nonneg _) (hM i) 2) 2) (hp i)
  have hvar : a^2 ≤ b := by
    have h := Finset.sum_nonneg (s := Finset.univ) (fun i _ => mul_nonneg (hp i) (sq_nonneg (v i^2-a)))
    simp_rw [show ∀ i, p i * (v i^2-a)^2 = p i*v i^4 - p i*v i^2*(2*a) + p i*a^2
      from fun _ => by ring] at h
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hb, ha, h1] at h
    linarith
  rw [mul_comm 5, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hs := pow_le_pow_left₀ ha0 ha' 2
  rcases le_total 0 (b - 3*a^2) with h|h
  · rw [abs_of_nonneg h]
    linarith [show 0 ≤ M^4 by positivity]
  · rw [abs_of_nonpos h]
    linarith
end CutoffTail
open CutoffTail
namespace CutoffTail

lemma reduceToAvg {d : Type} [Fintype d] [DecidableEq d] {A U σ : Matrix d d ℂ} {v : d → ℝ}
    (hu : U * Uᴴ = 1) (h : A * U = U * diagR v)
    (p : d → ℝ) (hp : ∀ i, (Uᴴ * σ * U) i i = (p i : ℂ)) (n : ℕ) (f : ℝ → ℝ) :
    (tensorPow σ n * (hermFun f (siteSum A n) - siteSum A n)^2).trace.re =
      avg p v n (fun t => (f t - t)^2) := by
  let S := fun y : Fin n → d => ∑ i, v (y i)
  let P := fun y : Fin n → d => ∏ i, p (y i)
  let W := tensorPow U n
  have hw : W * Wᴴ = 1 := by
    unfold W
    rw [← tensor_star, ← tensor_mul, hu, tensor_one]
  have he : siteSum A n * W = W * diagR S := tensor_site A U v h n
  have hf : (hermFun f (siteSum A n) - siteSum A n) * W =
      W * diagR (fun i => f (S i) - S i) := by
    rw [Matrix.sub_mul, hermAct hw he, he, ← Matrix.mul_sub, diagR, diagR, diagonal_sub]
    simp [diagR]
  have hP : ∀ i, (Wᴴ * tensorPow σ n * W) i i = (P i : ℂ) := by
    intro i
    unfold W
    rw [← tensor_star, ← tensor_mul, ← tensor_mul]
    simp [tensorPow, P, hp]
  exact traceDiag hw hf P hP 2
end CutoffTail
theorem solution {d : Type} [Fintype d] [DecidableEq d] (η : ℝ → ℝ) (R : ℝ) (hη : IsCutoff η R)
    (σ C : Matrix d d ℂ) (hσ : IsState σ) (hC : C.IsHermitian) (hσC : (σ * C).trace = 0) :
    let κC : ℝ := (R + 1) ^ 2 * (3 * ((σ * C ^ 2).trace.re) ^ 2 +
      |(σ * C ^ 4).trace.re - 3 * ((σ * C ^ 2).trace.re) ^ 2|)
    (∀ n : ℕ, 0 < n → ∀ x : ℝ, 0 < x →
      (ShadowTomography.UpperBound.tensorPow σ n * (hermFun (tauCut η n x) (siteSum C n) - siteSum C n) ^ 2).trace.re ≤
        κC / x ^ 2 * n) ∧
    κC ≤ 5 * (R + 1) ^ 2 * opNorm C ^ 4 := by
  intro κC
  let U : Matrix d d ℂ := hC.eigenvectorUnitary
  let v := hC.eigenvalues
  let p := fun i => (Uᴴ * σ * U) i i |>.re
  have hpos : (Uᴴ * σ * U).PosSemidef := hσ.1.conjTranspose_mul_mul_same U
  have hp (i : d) : 0 ≤ p i := (Complex.nonneg_iff.mp (hpos.diag_nonneg (i := i))).1
  have he (i : d) : (Uᴴ * σ * U) i i = (p i : ℂ) := by
    exact Complex.ext rfl (Complex.nonneg_iff.mp (hpos.diag_nonneg (i := i))).2.symm
  have hu : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  have h : C * U = U * diagR v := spectral hC
  have h1 := (traceDiag hu h p he 0).symm
  have h0 := (traceDiag hu h p he 1).symm
  simp only [pow_zero, mul_one, hσ.2, Complex.one_re] at h1
  simp only [pow_one, hσC, Complex.zero_re] at h0
  have ha := (traceDiag hu h p he 2).symm
  have hb := (traceDiag hu h p he 4).symm
  refine ⟨?_, scalarConstant hp h1 ha hb ?_⟩
  · intro n hn x hx
    rw [reduceToAvg hu h p he]
    exact scalarTail hp h1 h0 ha hb hη hn hx
  · intro i
    let : Nonempty d := ⟨i⟩
    exact spectrum.norm_le_norm_of_mem (hC.eigenvalues_mem_spectrum_real i)
