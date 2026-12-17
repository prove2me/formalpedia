-- Prove2me | solution 1 for GaussMixGated.ExactReal.eq_49_50
-- status  : ACCEPTED   (prove)
-- author  : @mathandai2026
-- created : 2026-12-17T15:36:25.119804+00:00
-- url     : https://prove2.me/submissions/187255b8-fad8-4147-bd1b-dee523365f47

import Mathlib
import Definitions.hex_70.hex_61.Def_GaussMixGated_ExactReal_Filter

/-!
# §8.2, displays (49)–(50): the regular subset (Zheng–Xie–He, STOC 2027 #36)

Self-contained solution. The parts, in order:

* `E49_Spec`: spectral calculus for real symmetric matrices (functions of a Hermitian matrix
  through its eigenvector unitary).
* `E49_Ren`: rank-one trace inequalities: `tr((A + yyᵀ)^p) ≤ tr(A^p) + Σ_k (e_k·y)² ((λ_k+L)^p − λ_k^p)/L`
  for `‖y‖² ≤ L` (renewal identity plus a weighted Chebyshev sum inequality), monotonicity of
  `tr((Σ_{i∈G} y_i y_iᵀ + aI)^p)` in `G`, and `Σ_{i∈G} (y_i·v)² ≤ ‖v‖² tr(·)^{1/p}`.
* `E49_Chern`: for i.i.d. bounded `y_i` with `E (u·y)² ≤ μ`,
  `E tr((Σ_{i<n} y_i y_iᵀ + aI)^p) ≤ ρ^n d a^p`, `ρ = 1 + (μ/L)((1+L/a)^p − 1)` (induction on `n`).
* `E49_McD`: McDiarmid's bounded-differences inequality (induction on `n`, Hoeffding's lemma).
* `E49_Surr`: the surrogate `F(z) = min_G [tr((Y_G + aI)^p)^{1/p} + T(n − #(G ∩ kept))]/n`:
  measurability, bounded differences `T/n`, the expectation bound, and the extraction of a
  large good subset from `F(z) < K B²`.
* `E49_Main`: truncation at `‖x − m‖² ≤ L = 8dB²/α`, the choice `p = ⌈log(2d) + 2nB²/L⌉`,
  `a = pL`, `T = 200B²/α`, the constants `C = 200/α²`, `K = 100`, and the case `B = 0`.
-/

/-! ## Part `E49_Spec` -/

section
open Matrix Finset

noncomputable section

namespace GaussMixGated.ExactReal
namespace E49

/-! # Spectral calculus for real symmetric matrices

For a symmetric `A`, `fc hA f = U diag(f) Uᵀ` with `U` the orthogonal matrix of eigenvectors.
Products, sums, powers, traces and quadratic forms of such matrices reduce to sums over the
eigenvalues. -/

variable {d : ℕ}

theorem star_eq_T (M : Matrix (Fin d) (Fin d) ℝ) : star M = Mᵀ := by
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

section Spec

variable {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)

/-- The orthogonal matrix whose columns are the eigenvectors. -/
def eU : Matrix (Fin d) (Fin d) ℝ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)

theorem eU_mul_T : eU hA * (eU hA)ᵀ = 1 := by
  rw [← star_eq_T]; exact Unitary.coe_mul_star_self hA.eigenvectorUnitary

theorem eU_T_mul : (eU hA)ᵀ * eU hA = 1 := by
  rw [← star_eq_T]; exact Unitary.coe_star_mul_self hA.eigenvectorUnitary

theorem spec : A = eU hA * diagonal hA.eigenvalues * (eU hA)ᵀ := by
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, star_eq_T] at h
  rw [RCLike.ofReal_real_eq_id, Function.id_comp] at h
  exact h

/-- `U diag(f) Uᵀ`. -/
def fc (f : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ := eU hA * diagonal f * (eU hA)ᵀ

theorem fc_mul (f g : Fin d → ℝ) : fc hA f * fc hA g = fc hA (f * g) := by
  unfold fc
  have : eU hA * diagonal f * (eU hA)ᵀ * (eU hA * diagonal g * (eU hA)ᵀ)
      = eU hA * diagonal f * ((eU hA)ᵀ * eU hA) * diagonal g * (eU hA)ᵀ := by
    simp only [Matrix.mul_assoc]
  rw [this, eU_T_mul, Matrix.mul_one, Matrix.mul_assoc (eU hA) (diagonal f),
    diagonal_mul_diagonal]
  rfl

theorem fc_add (f g : Fin d → ℝ) : fc hA f + fc hA g = fc hA (f + g) := by
  unfold fc
  rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
  rfl

theorem fc_smul (c : ℝ) (f : Fin d → ℝ) : c • fc hA f = fc hA (c • f) := by
  unfold fc
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, diagonal_smul]

theorem fc_one : fc hA 1 = 1 := by
  unfold fc
  rw [show (1 : Fin d → ℝ) = fun _ => 1 from rfl, diagonal_one, Matrix.mul_one, eU_mul_T]

theorem fc_eig : fc hA hA.eigenvalues = A := (spec hA).symm

theorem fc_pow (f : Fin d → ℝ) (k : ℕ) : fc hA f ^ k = fc hA (f ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, fc_one]
  | succ k ih => rw [pow_succ, ih, fc_mul, pow_succ]

theorem trace_fc (f : Fin d → ℝ) : trace (fc hA f) = ∑ l, f l := by
  unfold fc
  rw [trace_mul_comm, ← Matrix.mul_assoc, eU_T_mul, Matrix.one_mul, trace_diagonal]

/-- Coordinates in the eigenbasis: `(Uᵀ x)_l`. -/
def ec (x : Fin d → ℝ) (l : Fin d) : ℝ := ((eU hA)ᵀ *ᵥ x) l

theorem dot_fc (f : Fin d → ℝ) (x y : Fin d → ℝ) :
    x ⬝ᵥ (fc hA f *ᵥ y) = ∑ l, f l * (ec hA x l * ec hA y l) := by
  unfold fc ec
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem sum_ec_sq (x : Fin d → ℝ) : ∑ l, ec hA x l ^ 2 = x ⬝ᵥ x := by
  have h := dot_fc hA 1 x x
  rw [fc_one, one_mulVec] at h
  rw [h]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [sq]

/-- The `l`-th eigenvector, as a plain vector. -/
def ev (l : Fin d) : Fin d → ℝ := fun j => eU hA j l

theorem ec_eq (x : Fin d → ℝ) (l : Fin d) : ec hA x l = ev hA l ⬝ᵥ x := by
  simp only [ec, ev, mulVec, dotProduct, transpose_apply]

theorem ev_dot_self (l : Fin d) : ev hA l ⬝ᵥ ev hA l = 1 := by
  have h := congrFun (congrFun (eU_T_mul hA) l) l
  simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply_eq] at h
  simpa [ev, dotProduct] using h

theorem fc_eig_add (t : ℝ) : A + t • (1 : Matrix (Fin d) (Fin d) ℝ)
    = fc hA (hA.eigenvalues + t • 1) := by
  rw [← fc_add, ← fc_smul, fc_one, fc_eig]

/-- If `a ‖v‖² ≤ vᵀ A v` for all `v`, every eigenvalue is at least `a`. -/
theorem eig_ge (a : ℝ) (h : ∀ v : Fin d → ℝ, a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)) (l : Fin d) :
    a ≤ hA.eigenvalues l := by
  set v : Fin d → ℝ := eU hA *ᵥ Pi.single l 1 with hv
  have h1 : ∀ k, ec hA v k = (Pi.single l (1 : ℝ) : Fin d → ℝ) k := by
    intro k
    simp only [ec, hv, mulVec_mulVec, eU_T_mul, one_mulVec]
  have h2 := h v
  rw [← sum_ec_sq hA v] at h2
  conv_rhs at h2 => rw [← fc_eig hA, dot_fc]
  simp only [h1] at h2
  have e1 : ∑ k : Fin d, ((Pi.single l (1 : ℝ) : Fin d → ℝ) k) ^ 2 = 1 := by
    rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  have e2 : ∑ k : Fin d, hA.eigenvalues k * (((Pi.single l (1 : ℝ) : Fin d → ℝ) k) *
      ((Pi.single l (1 : ℝ) : Fin d → ℝ) k))
      = hA.eigenvalues l := by
    rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  rw [e1, e2, mul_one] at h2
  exact h2

end Spec

end E49
end GaussMixGated.ExactReal

end
end

/-! ## Part `E49_Ren` -/

section
open Matrix Finset

noncomputable section

namespace GaussMixGated.ExactReal
namespace E49

variable {d : ℕ}

/-! # Rank-one updates of trace powers

For a symmetric `A` with nonnegative eigenvalues and `P = x xᵀ`, the renewal identity
`(A+P)^j = A^j + ∑_{l<j} (A+P)^l P A^{j-1-l}` and Chebyshev's sum inequality give
`tr(A^p) ≤ tr((A+P)^p) ≤ tr(A^p) + ∑_k (u_k·x)² ((λ_k+L)^p - λ_k^p)/L` when `‖x‖² ≤ L`. -/

/-- Rank-one matrix `x xᵀ`. -/
def r1 (x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ := vecMulVec x x

/-- Renewal identity in any ring. -/
theorem renewal {R : Type*} [Ring R] (A P : R) (j : ℕ) :
    (A + P) ^ j = A ^ j + ∑ l ∈ range j, (A + P) ^ l * P * A ^ (j - 1 - l) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have key : (A + P) ^ j * A = A ^ (j + 1) + ∑ l ∈ range j, (A + P) ^ l * P * A ^ (j - l) := by
      rw [ih, add_mul, Finset.sum_mul, pow_succ]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl' : l < j := Finset.mem_range.mp hl
      rw [mul_assoc, ← pow_succ]
      congr 2
      omega
    rw [pow_succ, mul_add, key, Finset.sum_range_succ, add_assoc]
    congr 1
    have e1 : ∀ l ∈ range j, (A + P) ^ l * P * A ^ (j - l)
        = (A + P) ^ l * P * A ^ (j + 1 - 1 - l) := by
      intro l _; congr 2
    rw [Finset.sum_congr rfl e1, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]

theorem r1_mulVec (x v : Fin d → ℝ) : r1 x *ᵥ v = (x ⬝ᵥ v) • x := by
  ext i
  simp only [r1, mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem r1_quad (y v : Fin d → ℝ) : v ⬝ᵥ (r1 y *ᵥ v) = (y ⬝ᵥ v) ^ 2 := by
  rw [r1_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm v y]; ring

theorem dot_sandwich (N N' : Matrix (Fin d) (Fin d) ℝ) (x y v : Fin d → ℝ) :
    y ⬝ᵥ ((N * r1 x * N') *ᵥ v) = (x ⬝ᵥ (N' *ᵥ v)) * (y ⬝ᵥ (N *ᵥ x)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, r1_mulVec, mulVec_smul, dotProduct_smul, smul_eq_mul]

theorem trace_mul_r1 (Q : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    trace (Q * r1 x) = x ⬝ᵥ (Q *ᵥ x) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, r1, vecMulVec_apply, dotProduct, mulVec,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem trace_sandwich (N N' : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    trace (N * r1 x * N') = x ⬝ᵥ ((N' * N) *ᵥ x) := by
  rw [trace_mul_cycle, trace_mul_r1]

/-- Weighted Chebyshev sum inequality. -/
theorem cheb (w f g : Fin d → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hfg : ∀ k k', 0 ≤ (f k - f k') * (g k - g k')) :
    (∑ k, w k * f k) * (∑ k, w k * g k) ≤ (∑ k, w k) * (∑ k, w k * (f k * g k)) := by
  have key : 0 ≤ ∑ k, ∑ k', w k * w k' * ((f k - f k') * (g k - g k')) :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun k' _ =>
      mul_nonneg (mul_nonneg (hw k) (hw k')) (hfg k k')
  have h1 : ∑ k, ∑ k', w k * w k' * ((f k - f k') * (g k - g k'))
      = ∑ k, ∑ k', ((w k * (f k * g k)) * w k' + w k * (w k' * (f k' * g k'))
          - (w k * f k) * (w k' * g k') - (w k * g k) * (w k' * f k')) := by
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    ring
  rw [h1] at key
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at key
  rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum, ← Finset.sum_mul_sum,
    ← Finset.sum_mul_sum] at key
  nlinarith [key]

theorem pair_nonneg (c l q : ℕ) (s : ℝ) (hs : 0 ≤ s) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ (u ^ c * (u + s) ^ l - v ^ c * (v + s) ^ l) * (u ^ q - v ^ q) := by
  rcases le_total u v with h | h
  · have h1 : u ^ c * (u + s) ^ l ≤ v ^ c * (v + s) ^ l :=
      mul_le_mul (pow_le_pow_left₀ hu h c) (pow_le_pow_left₀ (by linarith) (by linarith) l)
        (by positivity) (by positivity)
    have h2 : u ^ q ≤ v ^ q := pow_le_pow_left₀ hu h q
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have h1 : v ^ c * (v + s) ^ l ≤ u ^ c * (u + s) ^ l :=
      mul_le_mul (pow_le_pow_left₀ hv h c) (pow_le_pow_left₀ (by linarith) (by linarith) l)
        (by positivity) (by positivity)
    have h2 : v ^ q ≤ u ^ q := pow_le_pow_left₀ hv h q
    exact mul_nonneg (by linarith) (by linarith)

section Main

variable {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (x : Fin d → ℝ)

theorem pow_eq_fc (q : ℕ) : A ^ q = fc hA (hA.eigenvalues ^ q) := by
  rw [← fc_pow, fc_eig]

theorem trace_pow_eq (p : ℕ) : trace (A ^ p) = ∑ k, hA.eigenvalues k ^ p := by
  rw [pow_eq_fc hA, trace_fc]; rfl

theorem mq_eq (q : ℕ) : x ⬝ᵥ (A ^ q *ᵥ x) = ∑ k, ec hA x k ^ 2 * hA.eigenvalues k ^ q := by
  rw [pow_eq_fc hA, dot_fc]
  refine sum_congr rfl fun k _ => ?_
  simp only [Pi.pow_apply]; ring

theorem aa_rec (c j : ℕ) : x ⬝ᵥ ((A ^ c * (A + r1 x) ^ j) *ᵥ x)
    = x ⬝ᵥ (A ^ (c + j) *ᵥ x) + ∑ l ∈ range j,
      x ⬝ᵥ ((A ^ c * (A + r1 x) ^ l) *ᵥ x) * x ⬝ᵥ (A ^ (j - 1 - l) *ᵥ x) := by
  conv_lhs => rw [renewal A (r1 x) j]
  rw [Matrix.mul_add, ← pow_add, Matrix.add_mulVec, dotProduct_add, Finset.mul_sum, sum_mulVec,
    dotProduct_sum]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  rw [show A ^ c * ((A + r1 x) ^ l * r1 x * A ^ (j - 1 - l))
      = (A ^ c * (A + r1 x) ^ l) * r1 x * A ^ (j - 1 - l) by simp only [Matrix.mul_assoc],
    dot_sandwich]
  ring

theorem aa_bound (hl : ∀ k, 0 ≤ hA.eigenvalues k) (c : ℕ) : ∀ j : ℕ,
    0 ≤ x ⬝ᵥ ((A ^ c * (A + r1 x) ^ j) *ᵥ x) ∧
    x ⬝ᵥ ((A ^ c * (A + r1 x) ^ j) *ᵥ x) ≤
      ∑ k, ec hA x k ^ 2 * (hA.eigenvalues k ^ c * (hA.eigenvalues k + x ⬝ᵥ x) ^ j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  set lam := hA.eigenvalues with hlam
  set s := x ⬝ᵥ x with hsdef
  have hw : ∀ k, 0 ≤ ec hA x k ^ 2 := fun k => sq_nonneg _
  have hm : ∀ q, 0 ≤ x ⬝ᵥ (A ^ q *ᵥ x) := fun q => by
    rw [mq_eq hA x]; exact sum_nonneg fun k _ => mul_nonneg (hw k) (pow_nonneg (hl k) q)
  have hs : 0 ≤ s := by rw [hsdef, ← sum_ec_sq hA x]; exact sum_nonneg fun k _ => hw k
  rw [aa_rec x]
  constructor
  · exact add_nonneg (hm _) (sum_nonneg fun l hl' =>
      mul_nonneg (ih l (mem_range.1 hl')).1 (hm _))
  · have step1 : ∑ l ∈ range j,
          x ⬝ᵥ ((A ^ c * (A + r1 x) ^ l) *ᵥ x) * x ⬝ᵥ (A ^ (j - 1 - l) *ᵥ x)
        ≤ ∑ l ∈ range j, s * ∑ k, ec hA x k ^ 2 *
            ((lam k ^ c * (lam k + s) ^ l) * lam k ^ (j - 1 - l)) := by
      refine sum_le_sum fun l hl' => ?_
      have h1 := (ih l (mem_range.1 hl')).2
      calc _ ≤ (∑ k, ec hA x k ^ 2 * (lam k ^ c * (lam k + s) ^ l)) *
              x ⬝ᵥ (A ^ (j - 1 - l) *ᵥ x) := mul_le_mul_of_nonneg_right h1 (hm _)
        _ = (∑ k, ec hA x k ^ 2 * (lam k ^ c * (lam k + s) ^ l)) *
              (∑ k, ec hA x k ^ 2 * lam k ^ (j - 1 - l)) := by rw [mq_eq hA x]
        _ ≤ (∑ k, ec hA x k ^ 2) * ∑ k, ec hA x k ^ 2 *
              ((lam k ^ c * (lam k + s) ^ l) * lam k ^ (j - 1 - l)) :=
            cheb _ _ _ hw (fun k k' => pair_nonneg c l (j - 1 - l) s hs (hl k) (hl k'))
        _ = s * _ := by rw [sum_ec_sq]
    have step2 : ∑ l ∈ range j, s * ∑ k, ec hA x k ^ 2 *
            ((lam k ^ c * (lam k + s) ^ l) * lam k ^ (j - 1 - l))
        = ∑ k, ec hA x k ^ 2 * (lam k ^ c * ((lam k + s) ^ j - lam k ^ j)) := by
      calc _ = ∑ l ∈ range j, ∑ k, s * (ec hA x k ^ 2 *
              ((lam k ^ c * (lam k + s) ^ l) * lam k ^ (j - 1 - l))) := by
            simp only [Finset.mul_sum]
        _ = ∑ k, ∑ l ∈ range j, s * (ec hA x k ^ 2 *
              ((lam k ^ c * (lam k + s) ^ l) * lam k ^ (j - 1 - l))) := Finset.sum_comm
        _ = _ := by
            refine sum_congr rfl fun k _ => ?_
            rw [← geom_sum₂_mul (lam k + s) (lam k) j, show lam k + s - lam k = s by ring,
              Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
            refine sum_congr rfl fun l _ => ?_
            ring
    calc x ⬝ᵥ (A ^ (c + j) *ᵥ x) + ∑ l ∈ range j,
          x ⬝ᵥ ((A ^ c * (A + r1 x) ^ l) *ᵥ x) * x ⬝ᵥ (A ^ (j - 1 - l) *ᵥ x)
        ≤ x ⬝ᵥ (A ^ (c + j) *ᵥ x) + ∑ k, ec hA x k ^ 2 *
            (lam k ^ c * ((lam k + s) ^ j - lam k ^ j)) := by
          rw [← step2]; linarith [step1]
      _ = ∑ k, ec hA x k ^ 2 * (lam k ^ c * (lam k + s) ^ j) := by
          rw [mq_eq hA x, ← Finset.sum_add_distrib]
          refine sum_congr rfl fun k _ => ?_
          rw [pow_add]; ring

theorem trace_r1_split (p : ℕ) : trace ((A + r1 x) ^ p) = trace (A ^ p) +
    ∑ j ∈ range p, x ⬝ᵥ ((A ^ (p - 1 - j) * (A + r1 x) ^ j) *ᵥ x) := by
  conv_lhs => rw [renewal A (r1 x) p]
  rw [trace_add, trace_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [trace_sandwich]

/-- Adding a rank-one term does not decrease the trace power. -/
theorem trace_r1_ge (hl : ∀ k, 0 ≤ hA.eigenvalues k) (p : ℕ) :
    trace (A ^ p) ≤ trace ((A + r1 x) ^ p) := by
  rw [trace_r1_split x p]
  have : 0 ≤ ∑ j ∈ range p, x ⬝ᵥ ((A ^ (p - 1 - j) * (A + r1 x) ^ j) *ᵥ x) :=
    sum_nonneg fun j _ => (aa_bound hA x hl (p - 1 - j) j).1
  linarith

/-- The rank-one update bound. -/
theorem trace_r1_le (hl : ∀ k, 0 ≤ hA.eigenvalues k) (p : ℕ) {L : ℝ} (hL : 0 < L)
    (hx : x ⬝ᵥ x ≤ L) :
    trace ((A + r1 x) ^ p) ≤ trace (A ^ p) +
      ∑ k, ec hA x k ^ 2 * (((hA.eigenvalues k + L) ^ p - hA.eigenvalues k ^ p) / L) := by
  rw [trace_r1_split x p]
  have hs : 0 ≤ x ⬝ᵥ x := by rw [← sum_ec_sq hA x]; exact sum_nonneg fun k _ => sq_nonneg _
  have h1 : ∑ j ∈ range p, x ⬝ᵥ ((A ^ (p - 1 - j) * (A + r1 x) ^ j) *ᵥ x)
      ≤ ∑ j ∈ range p, ∑ k, ec hA x k ^ 2 *
          (hA.eigenvalues k ^ (p - 1 - j) * (hA.eigenvalues k + L) ^ j) := by
    refine sum_le_sum fun j _ => (aa_bound hA x hl (p - 1 - j) j).2.trans ?_
    refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith [hl k]) (by linarith) j) (pow_nonneg (hl k) _)
  have h2 : ∑ j ∈ range p, ∑ k, ec hA x k ^ 2 *
          (hA.eigenvalues k ^ (p - 1 - j) * (hA.eigenvalues k + L) ^ j)
      = ∑ k, ec hA x k ^ 2 * (((hA.eigenvalues k + L) ^ p - hA.eigenvalues k ^ p) / L) := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, ← geom_sum₂_mul (hA.eigenvalues k + L) (hA.eigenvalues k) p,
      show hA.eigenvalues k + L - hA.eigenvalues k = L by ring, mul_div_assoc,
      div_self hL.ne', mul_one]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    ring
  linarith

/-- `(vᵀ A v)^p ≤ tr(A^p)` for a unit vector `v`. -/
theorem quad_pow_le_trace (hl : ∀ k, 0 ≤ hA.eigenvalues k) (v : Fin d → ℝ) (hv : v ⬝ᵥ v = 1)
    (p : ℕ) : (v ⬝ᵥ (A *ᵥ v)) ^ p ≤ trace (A ^ p) := by
  have e1 : v ⬝ᵥ (A *ᵥ v) = ∑ k, ec hA v k ^ 2 * hA.eigenvalues k := by
    have := mq_eq hA v 1; simpa using this
  have hw1 : ∑ k, ec hA v k ^ 2 = 1 := by rw [sum_ec_sq, hv]
  rw [e1, trace_pow_eq hA]
  calc (∑ k, ec hA v k ^ 2 * hA.eigenvalues k) ^ p
        ≤ ∑ k, ec hA v k ^ 2 * hA.eigenvalues k ^ p :=
        Real.pow_arith_mean_le_arith_mean_pow univ _ _ (fun k _ => sq_nonneg _) hw1
          (fun k _ => hl k) p
    _ ≤ ∑ k, hA.eigenvalues k ^ p := sum_le_sum fun k _ => by
        have hwk : ec hA v k ^ 2 ≤ 1 :=
          hw1 ▸ single_le_sum (fun k _ => sq_nonneg (ec hA v k)) (mem_univ k)
        exact mul_le_of_le_one_left (pow_nonneg (hl k) p) hwk

end Main

/-! ## Gram matrices `∑_{i∈G} y_i y_iᵀ + a I` -/

section Gram

variable {ι : Type*}

/-- `∑_{i∈G} y_i y_iᵀ + a I`. -/
def gram (G : Finset ι) (y : ι → Fin d → ℝ) (a : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ i ∈ G, r1 (y i) + a • (1 : Matrix (Fin d) (Fin d) ℝ)

theorem gram_apply (G : Finset ι) (y : ι → Fin d → ℝ) (a : ℝ) (j k : Fin d) :
    gram G y a j k = ∑ i ∈ G, y i j * y i k + a * (1 : Matrix (Fin d) (Fin d) ℝ) j k := by
  simp only [gram, Matrix.add_apply, Matrix.sum_apply, r1, vecMulVec_apply, Matrix.smul_apply,
    smul_eq_mul]

theorem gram_herm (G : Finset ι) (y : ι → Fin d → ℝ) (a : ℝ) : (gram G y a).IsHermitian := by
  refine Matrix.IsHermitian.ext fun j k => ?_
  rw [star_trivial, gram_apply, gram_apply]
  congr 1
  · exact sum_congr rfl fun i _ => mul_comm _ _
  · by_cases h : j = k
    · rw [h]
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]

theorem gram_quad (G : Finset ι) (y : ι → Fin d → ℝ) (a : ℝ) (v : Fin d → ℝ) :
    v ⬝ᵥ (gram G y a *ᵥ v) = ∑ i ∈ G, (y i ⬝ᵥ v) ^ 2 + a * (v ⬝ᵥ v) := by
  rw [gram, Matrix.add_mulVec, dotProduct_add, sum_mulVec, dotProduct_sum, smul_mulVec,
    one_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  exact sum_congr rfl fun i _ => r1_quad (y i) v

theorem gram_eig (G : Finset ι) (y : ι → Fin d → ℝ) {a : ℝ} (l : Fin d) :
    a ≤ (gram_herm G y a).eigenvalues l := by
  refine eig_ge (gram_herm G y a) a (fun v => ?_) l
  rw [gram_quad]
  have : 0 ≤ ∑ i ∈ G, (y i ⬝ᵥ v) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  linarith

theorem gram_insert [DecidableEq ι] (G : Finset ι) (y : ι → Fin d → ℝ) (a : ℝ) {j : ι}
    (hj : j ∉ G) : gram (insert j G) y a = gram G y a + r1 (y j) := by
  rw [gram, gram, Finset.sum_insert hj]; abel

/-- Removing an index does not increase the trace power. -/
theorem trace_gram_erase_le [DecidableEq ι] (G : Finset ι) (y : ι → Fin d → ℝ) {a : ℝ}
    (ha : 0 ≤ a) (j : ι) (p : ℕ) :
    trace (gram (G.erase j) y a ^ p) ≤ trace (gram G y a ^ p) := by
  by_cases hj : j ∈ G
  · have h1 : G = insert j (G.erase j) := (Finset.insert_erase hj).symm
    conv_rhs => rw [h1, gram_insert _ _ _ (Finset.notMem_erase j G)]
    exact trace_r1_ge (gram_herm _ y a) (y j)
      (fun k => ha.trans (gram_eig (G.erase j) y k)) p
  · rw [Finset.erase_eq_of_notMem hj]

theorem trace_gram_nonneg (G : Finset ι) (y : ι → Fin d → ℝ) {a : ℝ} (ha : 0 ≤ a) (p : ℕ) :
    0 ≤ trace (gram G y a ^ p) := by
  rw [trace_pow_eq (gram_herm G y a)]
  exact sum_nonneg fun k _ => pow_nonneg (ha.trans (gram_eig G y k)) p

/-- `∑_{i∈G} (y_i·v)² ≤ ‖v‖² tr((Y + aI)^p)^{1/p}`. -/
theorem sum_sq_le_trace_rpow (G : Finset ι) (y : ι → Fin d → ℝ) {a : ℝ} (ha : 0 ≤ a) {p : ℕ}
    (hp : 1 ≤ p) (v : Fin d → ℝ) :
    ∑ i ∈ G, (y i ⬝ᵥ v) ^ 2 ≤ (v ⬝ᵥ v) * trace (gram G y a ^ p) ^ ((1 : ℝ) / p) := by
  have hvv : 0 ≤ v ⬝ᵥ v := by
    simp only [dotProduct]; exact sum_nonneg fun i _ => mul_self_nonneg _
  rcases hvv.eq_or_lt with h0 | hpos
  · -- `v = 0`
    have hv0 : v = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (v i))).1
        (by simpa [dotProduct] using h0.symm)
      funext i; exact mul_self_eq_zero.1 (h i (mem_univ i))
    subst hv0
    simp
  · set r := Real.sqrt (v ⬝ᵥ v) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 hpos
    have hr2 : r ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hvv
    set u : Fin d → ℝ := r⁻¹ • v with hu
    have huu : u ⬝ᵥ u = 1 := by
      rw [hu, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← hr2]
      field_simp
    have hl : ∀ k, 0 ≤ (gram_herm G y a).eigenvalues k := fun k => ha.trans (gram_eig G y k)
    have hq := quad_pow_le_trace (gram_herm G y a) hl u huu p
    have hq0 : 0 ≤ u ⬝ᵥ (gram G y a *ᵥ u) := by
      rw [gram_quad]; positivity
    have hq1 : u ⬝ᵥ (gram G y a *ᵥ u) ≤ trace (gram G y a ^ p) ^ ((1 : ℝ) / p) := by
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
      calc u ⬝ᵥ (gram G y a *ᵥ u) = ((u ⬝ᵥ (gram G y a *ᵥ u)) ^ p) ^ ((1 : ℝ) / p) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hq0, mul_one_div_cancel hp0.ne',
              Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hq0 p) hq (by positivity)
    have hsum : ∑ i ∈ G, (y i ⬝ᵥ v) ^ 2 = r ^ 2 * ∑ i ∈ G, (y i ⬝ᵥ u) ^ 2 := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [hu, dotProduct_smul, smul_eq_mul]
      field_simp
    have hgu : ∑ i ∈ G, (y i ⬝ᵥ u) ^ 2 ≤ u ⬝ᵥ (gram G y a *ᵥ u) := by
      rw [gram_quad, huu]; nlinarith
    rw [hsum, hr2]
    exact mul_le_mul_of_nonneg_left (hgu.trans hq1) hvv

end Gram

end E49
end GaussMixGated.ExactReal

end
end

/-! ## Part `E49_Chern` -/

section
open Matrix Finset MeasureTheory

noncomputable section

namespace GaussMixGated.ExactReal
namespace E49

variable {d : ℕ}

/-! # Expected trace power of a sum of i.i.d. bounded rank-one matrices

For i.i.d. `y_i` with `‖y_i‖² ≤ L` and `E (u·y)² ≤ μ` for unit `u`, and `a > 0`,
`E tr((∑_{i<n} y_i y_iᵀ + a I)^p) ≤ ρ^n · d a^p` with `ρ = 1 + (μ/L)((1 + L/a)^p - 1)`. -/

/-- Growth factor of one sample. -/
def rho (μ L a : ℝ) (p : ℕ) : ℝ := 1 + μ / L * ((1 + L / a) ^ p - 1)

theorem rho_nonneg {μ L a : ℝ} (hμ : 0 ≤ μ) (hL : 0 < L) (ha : 0 < a) (p : ℕ) :
    0 ≤ rho μ L a p := by
  have h1 : 1 ≤ (1 + L / a) ^ p := one_le_pow₀ (by have := div_pos hL ha; linarith)
  unfold rho
  have : 0 ≤ μ / L * ((1 + L / a) ^ p - 1) := mul_nonneg (div_nonneg hμ hL.le) (by linarith)
  linarith

theorem measurable_matpow {Ω : Type*} [MeasurableSpace Ω] (M : Ω → Matrix (Fin d) (Fin d) ℝ)
    (hM : ∀ j k, Measurable fun ω => M ω j k) (p : ℕ) :
    ∀ j k, Measurable fun ω => (M ω ^ p) j k := by
  induction p with
  | zero => intro j k; simp only [pow_zero]; exact measurable_const
  | succ p ih =>
    intro j k
    simp only [pow_succ, Matrix.mul_apply]
    exact Finset.measurable_sum _ fun l _ => (ih j l).mul (hM l k)

theorem measurable_trace_pow {Ω : Type*} [MeasurableSpace Ω] (M : Ω → Matrix (Fin d) (Fin d) ℝ)
    (hM : ∀ j k, Measurable fun ω => M ω j k) (p : ℕ) :
    Measurable fun ω => trace (M ω ^ p) := by
  simp only [Matrix.trace, Matrix.diag]
  exact Finset.measurable_sum _ fun j _ => measurable_matpow M hM p j j

theorem measurable_gram_apply {Ω ι : Type*} [MeasurableSpace Ω] (G : Finset ι)
    (y : Ω → ι → Fin d → ℝ) (hy : ∀ i j, Measurable fun ω => y ω i j) (a : ℝ) (j k : Fin d) :
    Measurable fun ω => gram G (y ω) a j k := by
  simp only [gram_apply]
  exact (Finset.measurable_sum _ fun i _ => (hy i j).mul (hy i k)).add measurable_const

theorem dot_sq_le (u v : Fin d → ℝ) : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ u v
  simpa [dotProduct, sq] using h

section Step

variable {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
  (y : X → Fin d → ℝ) (hy : Measurable y) {L μ : ℝ} (hL : 0 < L) (hμ : 0 ≤ μ)
  (hbd : ∀ x, y x ⬝ᵥ y x ≤ L)
  (hmom : ∀ u : Fin d → ℝ, u ⬝ᵥ u = 1 → ∫ x, (u ⬝ᵥ y x) ^ 2 ∂D ≤ μ)

include hy in
theorem measurable_dot (u : Fin d → ℝ) : Measurable fun x => u ⬝ᵥ y x := by
  simp only [dotProduct]
  exact Finset.measurable_sum _ fun j _ => measurable_const.mul ((measurable_pi_apply j).comp hy)

include hy hbd in
theorem integrable_dot_sq (u : Fin d → ℝ) (hu : u ⬝ᵥ u = 1) :
    Integrable (fun x => (u ⬝ᵥ y x) ^ 2) D := by
  refine Integrable.of_bound ((measurable_dot y hy u).pow_const 2).aestronglyMeasurable L
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have := dot_sq_le u (y x)
  rw [hu, one_mul] at this
  exact this.trans (hbd x)

include hy hL hμ hbd hmom in
/-- One sample: `E tr((A + y yᵀ)^p) ≤ ρ tr(A^p)` when all eigenvalues of `A` are `≥ a > 0`. -/
theorem step_bound {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) {a : ℝ} (ha : 0 < a)
    (hAa : ∀ k, a ≤ hA.eigenvalues k) (p : ℕ) :
    ∫⁻ x, ENNReal.ofReal (trace ((A + r1 (y x)) ^ p)) ∂D
      ≤ ENNReal.ofReal (rho μ L a p * trace (A ^ p)) := by
  set lam := hA.eigenvalues with hlam
  have hl : ∀ k, 0 ≤ lam k := fun k => ha.le.trans (hAa k)
  set coef : Fin d → ℝ := fun k => ((lam k + L) ^ p - lam k ^ p) / L with hcoef
  have hcoef0 : ∀ k, 0 ≤ coef k := fun k => by
    simp only [hcoef]
    exact div_nonneg (sub_nonneg.2 (pow_le_pow_left₀ (hl k) (by linarith) p)) hL.le
  set g : X → ℝ := fun x => trace (A ^ p) + ∑ k, coef k * (ev hA k ⬝ᵥ y x) ^ 2 with hg
  have hpt : ∀ x, trace ((A + r1 (y x)) ^ p) ≤ g x := by
    intro x
    have h := trace_r1_le hA (y x) hl p hL (hbd x)
    simp only [hg]
    refine h.trans (le_of_eq ?_)
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [ec_eq]; ring
  have hint : ∀ k, Integrable (fun x => (ev hA k ⬝ᵥ y x) ^ 2) D :=
    fun k => integrable_dot_sq D y hy hbd _ (ev_dot_self hA k)
  have hgint : Integrable g D :=
    (integrable_const _).add (integrable_finsetSum _ fun k _ => (hint k).const_mul _)
  have htr0 : 0 ≤ trace (A ^ p) := by
    rw [trace_pow_eq hA]; exact sum_nonneg fun k _ => pow_nonneg (hl k) p
  have hg0 : ∀ x, 0 ≤ g x := fun x =>
    add_nonneg htr0 (sum_nonneg fun k _ => mul_nonneg (hcoef0 k) (sq_nonneg _))
  calc ∫⁻ x, ENNReal.ofReal (trace ((A + r1 (y x)) ^ p)) ∂D
      ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂D := lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt x)
    _ = ENNReal.ofReal (∫ x, g x ∂D) :=
        (ofReal_integral_eq_lintegral_ofReal hgint (Filter.Eventually.of_forall hg0)).symm
    _ ≤ ENNReal.ofReal (rho μ L a p * trace (A ^ p)) := by
        apply ENNReal.ofReal_le_ofReal
        have e1 : ∫ x, g x ∂D = trace (A ^ p) + ∑ k, coef k * ∫ x, (ev hA k ⬝ᵥ y x) ^ 2 ∂D := by
          simp only [hg]
          rw [integral_add (integrable_const _)
            (integrable_finsetSum _ fun k _ => (hint k).const_mul _), integral_const,
            integral_finsetSum _ fun k _ => (hint k).const_mul _]
          simp only [probReal_univ, one_smul, integral_const_mul]
        rw [e1]
        have e2 : ∑ k, coef k * ∫ x, (ev hA k ⬝ᵥ y x) ^ 2 ∂D ≤ ∑ k, coef k * μ :=
          sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hmom _ (ev_dot_self hA k)) (hcoef0 k)
        have e3 : ∑ k, coef k * μ ≤ μ / L * ((1 + L / a) ^ p - 1) * trace (A ^ p) := by
          rw [trace_pow_eq hA, Finset.mul_sum]
          refine sum_le_sum fun k _ => ?_
          have hk : (lam k + L) ^ p ≤ (1 + L / a) ^ p * lam k ^ p := by
            rw [← mul_pow]
            refine pow_le_pow_left₀ (by linarith [hl k]) ?_ p
            have : L ≤ L / a * lam k := by
              rw [div_mul_eq_mul_div, le_div_iff₀ ha]
              exact mul_le_mul_of_nonneg_left (hAa k) hL.le
            nlinarith
          simp only [hcoef, ← hlam]
          have hLinv : 0 ≤ μ / L := div_nonneg hμ hL.le
          calc ((lam k + L) ^ p - lam k ^ p) / L * μ = μ / L * ((lam k + L) ^ p - lam k ^ p) := by
                ring
            _ ≤ μ / L * (((1 + L / a) ^ p - 1) * lam k ^ p) :=
                mul_le_mul_of_nonneg_left (by linarith) hLinv
            _ = μ / L * ((1 + L / a) ^ p - 1) * lam k ^ p := by ring
        unfold rho
        nlinarith

end Step

section Iter

variable {X : Type*} (y : X → Fin d → ℝ)

/-- `tr((∑_{i<n} y(z_i) y(z_i)ᵀ + a I)^p)`. -/
def Zp (n : ℕ) (a : ℝ) (p : ℕ) (z : Fin n → X) : ℝ := trace (gram univ (fun i => y (z i)) a ^ p)

variable {y}

theorem measurable_Zp [MeasurableSpace X] (hy : Measurable y) (n : ℕ) (a : ℝ) (p : ℕ) : Measurable (Zp y n a p) := by
  unfold Zp
  refine measurable_trace_pow _ (fun j k => ?_) p
  exact measurable_gram_apply univ (fun (z : Fin n → X) (i : Fin n) => y (z i))
    (fun i j => (measurable_pi_apply j).comp (hy.comp (measurable_pi_apply i))) a j k

theorem Zp_nonneg (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (p : ℕ) (z : Fin n → X) : 0 ≤ Zp y n a p z :=
  trace_gram_nonneg _ _ ha p

theorem Zp_zero (a : ℝ) (p : ℕ) (z : Fin 0 → X) : Zp y 0 a p z = d * a ^ p := by
  unfold Zp gram
  rw [Finset.univ_eq_empty, Finset.sum_empty, zero_add, smul_pow, one_pow, trace_smul, trace_one,
    Fintype.card_fin, smul_eq_mul, mul_comm]

theorem Zp_snoc (n : ℕ) (a : ℝ) (p : ℕ) (z : Fin n → X) (x : X) :
    Zp y (n + 1) a p (Fin.snoc (α := fun _ => X) z x)
      = trace ((gram univ (fun i => y (z i)) a + r1 (y x)) ^ p) := by
  unfold Zp gram
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  congr 2
  abel

variable [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
  (hy : Measurable y) {L μ : ℝ} (hL : 0 < L) (hμ : 0 ≤ μ)
  (hbd : ∀ x, y x ⬝ᵥ y x ≤ L)
  (hmom : ∀ u : Fin d → ℝ, u ⬝ᵥ u = 1 → ∫ x, (u ⬝ᵥ y x) ^ 2 ∂D ≤ μ)

include hy hL hμ hbd hmom in
theorem lintegral_Zp {a : ℝ} (ha : 0 < a) (p : ℕ) : ∀ n : ℕ,
    ∫⁻ z, ENNReal.ofReal (Zp y n a p z) ∂(Measure.pi fun _ : Fin n => D)
      ≤ ENNReal.ofReal (rho μ L a p ^ n * (d * a ^ p)) := by
  intro n
  induction n with
  | zero =>
    simp only [Zp_zero, pow_zero, one_mul, lintegral_const, measure_univ, mul_one]
    exact le_rfl
  | succ n ih =>
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) (Fin.last n) with he
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => D) (Fin.last n)
    have hmZ := measurable_Zp hy (n + 1) a p
    have hf : Measurable fun z => ENNReal.ofReal (Zp y (n + 1) a p z) :=
      ENNReal.measurable_ofReal.comp hmZ
    rw [← (hmp.symm e).lintegral_comp hf]
    rw [lintegral_prod_symm (fun q => ENNReal.ofReal (Zp y (n + 1) a p (e.symm q)))
      (hf.comp e.symm.measurable).aemeasurable]
    have hsymm : ∀ (x : X) (z : Fin n → X), e.symm (x, z) = Fin.snoc (α := fun _ => X) z x := by
      intro x z
      simp only [he, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk, Fin.insertNth_last']
    have hinner : ∀ z : Fin n → X, ∫⁻ x, ENNReal.ofReal (Zp y (n + 1) a p (e.symm (x, z))) ∂D
        ≤ ENNReal.ofReal (rho μ L a p * Zp y n a p z) := by
      intro z
      simp only [hsymm, Zp_snoc]
      exact step_bound D y hy hL hμ hbd hmom (gram_herm univ (fun i => y (z i)) a) ha
        (fun k => gram_eig univ (fun i => y (z i)) k) p
    have hrho := rho_nonneg hμ hL ha p
    calc ∫⁻ z, ∫⁻ x, ENNReal.ofReal (Zp y (n + 1) a p (e.symm (x, z))) ∂D
          ∂(Measure.pi fun j : Fin n => (fun _ : Fin (n + 1) => D) ((Fin.last n).succAbove j))
        ≤ ∫⁻ z, ENNReal.ofReal (rho μ L a p * Zp y n a p z) ∂(Measure.pi fun _ : Fin n => D) :=
          lintegral_mono hinner
      _ = ENNReal.ofReal (rho μ L a p) *
            ∫⁻ z, ENNReal.ofReal (Zp y n a p z) ∂(Measure.pi fun _ : Fin n => D) := by
          simp only [ENNReal.ofReal_mul hrho]
          exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (measurable_Zp hy n a p))
      _ ≤ ENNReal.ofReal (rho μ L a p) * ENNReal.ofReal (rho μ L a p ^ n * (d * a ^ p)) :=
          mul_le_mul_right ih _
      _ = ENNReal.ofReal (rho μ L a p ^ (n + 1) * (d * a ^ p)) := by
          rw [← ENNReal.ofReal_mul hrho, pow_succ]; ring_nf

include hy hL hμ hbd hmom in
theorem integral_Zp {a : ℝ} (ha : 0 < a) (p n : ℕ) :
    Integrable (Zp y n a p) (Measure.pi fun _ : Fin n => D) ∧
      ∫ z, Zp y n a p z ∂(Measure.pi fun _ : Fin n => D) ≤ rho μ L a p ^ n * (d * a ^ p) := by
  have hl := lintegral_Zp D hy hL hμ hbd hmom ha p n
  have h0 : 0 ≤ᵐ[Measure.pi fun _ : Fin n => D] Zp y n a p :=
    Filter.Eventually.of_forall fun z => Zp_nonneg n ha.le p z
  have hm := measurable_Zp hy n a p
  have hR : 0 ≤ rho μ L a p ^ n * (d * a ^ p) :=
    mul_nonneg (pow_nonneg (rho_nonneg hμ hL ha p) n) (by positivity)
  have hint : Integrable (Zp y n a p) (Measure.pi fun _ : Fin n => D) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal h0]
    exact lt_of_le_of_lt hl ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h0 hm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hR hl

end Iter

end E49
end GaussMixGated.ExactReal

end
end

/-! ## Part `E49_McD` -/

section
open MeasureTheory ProbabilityTheory Real

noncomputable section

namespace GaussMixGated.ExactReal
namespace E49

/-! # McDiarmid's bounded-differences inequality for i.i.d. coordinates -/

section McD

variable {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]

/-- Changing one coordinate changes `F` by at most `c`. -/
def BD {n : ℕ} (F : (Fin n → X) → ℝ) (c : ℝ) : Prop :=
  ∀ (z : Fin n → X) (i : Fin n) (w : X), |F (Function.update z i w) - F z| ≤ c

theorem nonempty_of_prob {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ] :
    Nonempty Y := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 := measure_univ (μ := μ)
  rw [Set.univ_eq_empty_iff.2 h, measure_empty] at h1
  exact zero_ne_one h1

theorem integrable_of_bdd {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω)

theorem exp_bdd {Ω : Type*} {f : Ω → ℝ} {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) (t m : ℝ) (ω : Ω) :
    |exp (t * (f ω - m))| ≤ exp (|t| * (C + |m|)) := by
  rw [abs_of_pos (exp_pos _), exp_le_exp]
  calc t * (f ω - m) ≤ |t * (f ω - m)| := le_abs_self _
    _ = |t| * |f ω - m| := abs_mul _ _
    _ ≤ |t| * (C + |m|) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
        calc |f ω - m| ≤ |f ω| + |m| := abs_sub _ _
          _ ≤ C + |m| := by linarith [hC ω]

theorem mcd_mgf (c : ℝ) (hc : 0 ≤ c) : ∀ (n : ℕ) (F : (Fin n → X) → ℝ), Measurable F →
    (∃ C, ∀ z, |F z| ≤ C) → BD F c → ∀ t : ℝ,
    ∫ z, exp (t * (F z - ∫ z', F z' ∂(Measure.pi fun _ : Fin n => D)))
        ∂(Measure.pi fun _ : Fin n => D) ≤ exp (n * c ^ 2 * t ^ 2 / 2) := by
  intro n
  induction n with
  | zero =>
    intro F _ _ _ t
    have hconst : ∀ z : Fin 0 → X, F z = F Fin.elim0 := fun z => by
      congr 1; exact Subsingleton.elim _ _
    have hI : ∫ z', F z' ∂(Measure.pi fun _ : Fin 0 => D) = F Fin.elim0 := by
      simp_rw [hconst]; simp
    simp_rw [hI, hconst, sub_self, mul_zero, exp_zero]
    simp
  | succ n ih =>
    intro F hF ⟨C, hC⟩ hbd t
    set P' := Measure.pi fun _ : Fin n => D with hP'
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0 with he
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => D) 0
    have hsymm : ∀ (x : X) (z : Fin n → X), e.symm (x, z) = Fin.cons x z := by
      intro x z
      simp only [he, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk, Fin.insertNth_zero']
    set H : X × (Fin n → X) → ℝ := fun q => F (e.symm q) with hH
    have hHm : Measurable H := hF.comp e.symm.measurable
    have hHb : ∀ q, |H q| ≤ C := fun q => hC _
    have hHint : Integrable H (D.prod P') := integrable_of_bdd _ hHm hHb
    set G : X → ℝ := fun x => ∫ z, H (x, z) ∂P' with hG
    have hGm : Measurable G := (hHm.stronglyMeasurable.integral_prod_right' (ν := P')).measurable
    have hslice : ∀ x, Measurable fun z => H (x, z) := fun x => hHm.comp measurable_prodMk_left
    have hsliceint : ∀ x, Integrable (fun z => H (x, z)) P' :=
      fun x => integrable_of_bdd _ (hslice x) (fun z => hHb _)
    have hGb : ∀ x, |G x| ≤ C := by
      intro x
      have h := norm_integral_le_of_norm_le_const (μ := P') (f := fun z => H (x, z)) (C := C)
        (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hHb _)
      rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
      exact h
    -- the bounded difference of `G`
    have hGd : ∀ x x', |G x - G x'| ≤ c := by
      intro x x'
      have hsub : G x - G x' = ∫ z, (H (x, z) - H (x', z)) ∂P' := by
        rw [integral_sub (hsliceint x) (hsliceint x')]
      rw [hsub]
      have h := norm_integral_le_of_norm_le_const (μ := P') (f := fun z => H (x, z) - H (x', z))
        (C := c) (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs]
          simp only [hH, hsymm]
          have h1 := hbd (Fin.cons x' z) 0 x
          rwa [Fin.update_cons_zero] at h1)
      rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
      exact h
    -- integral of `F` and of `G`
    have hFG : ∫ z, F z ∂(Measure.pi fun _ : Fin (n + 1) => D) = ∫ x, G x ∂D := by
      rw [← (hmp.symm e).integral_comp' F]
      exact integral_prod H hHint
    set m := ∫ z, F z ∂(Measure.pi fun _ : Fin (n + 1) => D) with hm
    -- rewrite the moment generating function as an iterated integral
    have hexpint : Integrable (fun q => exp (t * (H q - m))) (D.prod P') :=
      integrable_of_bdd _ (by fun_prop) (exp_bdd hHb t m)
    have hstep1 : ∫ z, exp (t * (F z - m)) ∂(Measure.pi fun _ : Fin (n + 1) => D)
        = ∫ x, ∫ z, exp (t * (H (x, z) - m)) ∂P' ∂D := by
      rw [← (hmp.symm e).integral_comp' (fun z => exp (t * (F z - m)))]
      exact integral_prod (fun q => exp (t * (H q - m))) hexpint
    -- each slice
    have hIH : ∀ x, ∫ z, exp (t * (H (x, z) - G x)) ∂P' ≤ exp (n * c ^ 2 * t ^ 2 / 2) := by
      intro x
      have hbdx : BD (fun z : Fin n → X => H (x, z)) c := by
        intro z i w
        simp only [hH, hsymm]
        rw [Fin.cons_update]
        exact hbd _ _ _
      exact ih (fun z => H (x, z)) (hslice x) ⟨C, fun z => hHb _⟩ hbdx t
    have hslice2 : ∀ x, ∫ z, exp (t * (H (x, z) - m)) ∂P'
        = (∫ z, exp (t * (H (x, z) - G x)) ∂P') * exp (t * (G x - ∫ x', G x' ∂D)) := by
      intro x
      rw [← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only
      rw [← exp_add, hFG]
      congr 1; ring
    rw [hstep1]
    simp_rw [hslice2]
    -- Hoeffding's lemma for `G`
    obtain ⟨x₀⟩ := nonempty_of_prob D
    have hGI : ∀ᵐ x ∂D, G x ∈ Set.Icc (G x₀ - c) (G x₀ + c) :=
      Filter.Eventually.of_forall fun x => by
        have := hGd x x₀
        rw [abs_le] at this
        exact ⟨by linarith, by linarith⟩
    have hsg := (hasSubgaussianMGF_of_mem_Icc hGm.aemeasurable hGI).mgf_le t
    have hpar : (((‖G x₀ + c - (G x₀ - c)‖₊ / 2) ^ 2 : NNReal) : ℝ) = c ^ 2 := by
      push_cast
      rw [show G x₀ + c - (G x₀ - c) = 2 * c by ring, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      ring
    rw [hpar] at hsg
    have hGexp : Integrable (fun x => exp (t * (G x - ∫ x', G x' ∂D))) D :=
      integrable_of_bdd _ (by fun_prop) (exp_bdd hGb t _)
    calc ∫ x, (∫ z, exp (t * (H (x, z) - G x)) ∂P') * exp (t * (G x - ∫ x', G x' ∂D)) ∂D
        ≤ ∫ x, exp (n * c ^ 2 * t ^ 2 / 2) * exp (t * (G x - ∫ x', G x' ∂D)) ∂D := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => ?_)
            (hGexp.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
          · exact mul_nonneg (integral_nonneg fun z => (exp_pos _).le) (exp_pos _).le
          · exact mul_le_mul_of_nonneg_right (hIH x) (exp_pos _).le
      _ = exp (n * c ^ 2 * t ^ 2 / 2) * mgf (fun x => G x - ∫ x', G x' ∂D) D t := by
          rw [integral_const_mul]; rfl
      _ ≤ exp (n * c ^ 2 * t ^ 2 / 2) * exp (c ^ 2 * t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hsg (exp_pos _).le
      _ = exp (((n + 1 : ℕ) : ℝ) * c ^ 2 * t ^ 2 / 2) := by
          rw [← exp_add]; push_cast; ring_nf

/-- **McDiarmid's inequality.** -/
theorem mcdiarmid (n : ℕ) (F : (Fin n → X) → ℝ) (hF : Measurable F) (hb : ∃ C, ∀ z, |F z| ≤ C)
    (c : ℝ) (hc : 0 ≤ c) (hbd : BD F c) (t : ℝ) (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => D).real
        {z | (∫ z', F z' ∂(Measure.pi fun _ : Fin n => D)) + t ≤ F z}
      ≤ exp (-t ^ 2 / (2 * (n * c ^ 2))) := by
  set P := Measure.pi fun _ : Fin n => D
  set m := ∫ z', F z' ∂P
  obtain ⟨C, hC⟩ := hb
  have hsg : HasSubgaussianMGF (fun z => F z - m) ⟨n * c ^ 2, by positivity⟩ P :=
    { integrable_exp_mul := fun s => integrable_of_bdd _ (by fun_prop) (exp_bdd hC s m)
      mgf_le := fun s => by
        have h := mcd_mgf D c hc n F hF ⟨C, hC⟩ hbd s
        simp only [mgf]
        exact h }
  have h := hsg.measure_ge_le ht
  have hset : {z | m + t ≤ F z} = {z | t ≤ F z - m} := by
    ext z; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hset]
  exact h

end McD

end E49
end GaussMixGated.ExactReal

end
end

/-! ## Part `E49_Surr` -/

section
open Matrix Finset MeasureTheory

noncomputable section

namespace GaussMixGated.ExactReal
namespace E49

/-! # The subset surrogate `F(z) = min_G [tr((Y_G + aI)^p)^{1/p} + T (n - #kept(G))] / n` -/

section Surr

variable {d : ℕ} {X : Type*}

/-- Penalized potential of a subset `G` of the sample. -/
def Phi (y : X → Fin d → ℝ) (S : Set X) (a T : ℝ) (p : ℕ) {n : ℕ} (G : Finset (Fin n))
    (z : Fin n → X) : ℝ :=
  trace (gram G (fun i => y (z i)) a ^ p) ^ ((1 : ℝ) / p)
    + T * ((n : ℝ) - ∑ i ∈ G, S.indicator (fun _ => (1 : ℝ)) (z i))

/-- The surrogate: minimum of `Phi` over all subsets, divided by `n`. -/
def Fs (y : X → Fin d → ℝ) (S : Set X) (a T : ℝ) (p : ℕ) {n : ℕ} (z : Fin n → X) : ℝ :=
  (univ.inf' univ_nonempty fun G : Finset (Fin n) => Phi y S a T p G z) / n

theorem ind_le_one (S : Set X) (x : X) : S.indicator (fun _ => (1 : ℝ)) x ≤ 1 := by
  by_cases h : x ∈ S
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]; norm_num

theorem ind_nonneg (S : Set X) (x : X) : 0 ≤ S.indicator (fun _ => (1 : ℝ)) x := by
  by_cases h : x ∈ S
  · rw [Set.indicator_of_mem h]; norm_num
  · rw [Set.indicator_of_notMem h]

theorem sum_ind_le (S : Set X) {n : ℕ} (G : Finset (Fin n)) (z : Fin n → X) :
    ∑ i ∈ G, S.indicator (fun _ => (1 : ℝ)) (z i) ≤ n := by
  have hc : G.card ≤ n := by
    have := Finset.card_le_univ G
    rwa [Fintype.card_fin] at this
  calc ∑ i ∈ G, S.indicator (fun _ => (1 : ℝ)) (z i) ≤ ∑ i ∈ G, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => ind_le_one S _
    _ = G.card := by simp
    _ ≤ n := by exact_mod_cast hc

theorem Phi_nonneg (y : X → Fin d → ℝ) (S : Set X) {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) (p : ℕ)
    {n : ℕ} (G : Finset (Fin n)) (z : Fin n → X) : 0 ≤ Phi y S a T p G z :=
  add_nonneg (Real.rpow_nonneg (trace_gram_nonneg _ _ ha p) _)
    (mul_nonneg hT (sub_nonneg.2 (sum_ind_le S G z)))

theorem trace_gram_empty {ι : Type*} (y : ι → Fin d → ℝ) (a : ℝ) (p : ℕ) :
    trace (gram (∅ : Finset ι) y a ^ p) = d * a ^ p := by
  rw [gram, Finset.sum_empty, zero_add, smul_pow, one_pow, trace_smul, trace_one,
    Fintype.card_fin, smul_eq_mul, mul_comm]

theorem Fs_le_Phi (y : X → Fin d → ℝ) (S : Set X) (a T : ℝ) (p : ℕ) {n : ℕ}
    (G : Finset (Fin n)) (z : Fin n → X) : Fs y S a T p z ≤ Phi y S a T p G z / n :=
  div_le_div_of_nonneg_right (Finset.inf'_le _ (mem_univ G)) (Nat.cast_nonneg n)

theorem Fs_nonneg (y : X → Fin d → ℝ) (S : Set X) {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) (p : ℕ)
    {n : ℕ} (z : Fin n → X) : 0 ≤ Fs y S a T p z := by
  unfold Fs
  obtain ⟨G, -, hG⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := Finset (Fin n)))
    (fun G => Phi y S a T p G z)
  rw [hG]
  exact div_nonneg (Phi_nonneg y S ha hT p G z) (Nat.cast_nonneg n)

theorem Fs_abs_le (y : X → Fin d → ℝ) (S : Set X) {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) (p : ℕ)
    {n : ℕ} (z : Fin n → X) :
    |Fs y S a T p z| ≤ ((d * a ^ p) ^ ((1 : ℝ) / p) + T * n) / n := by
  rw [abs_of_nonneg (Fs_nonneg y S ha hT p z)]
  have h := Fs_le_Phi y S a T p ∅ z
  unfold Phi at h
  rw [trace_gram_empty, Finset.sum_empty, sub_zero] at h
  exact h

theorem measurable_Phi [MeasurableSpace X] {y : X → Fin d → ℝ} (hy : Measurable y) {S : Set X}
    (hS : MeasurableSet S) (a T : ℝ) (p : ℕ) {n : ℕ} (G : Finset (Fin n)) :
    Measurable fun z : Fin n → X => Phi y S a T p G z := by
  unfold Phi
  have h1 : Measurable fun z : Fin n → X => trace (gram G (fun i => y (z i)) a ^ p) :=
    measurable_trace_pow _ (fun j k => measurable_gram_apply G
      (fun (z : Fin n → X) (i : Fin n) => y (z i))
      (fun i j => (measurable_pi_apply j).comp (hy.comp (measurable_pi_apply i))) a j k) p
  have h2 : Measurable fun z : Fin n → X => ∑ i ∈ G, S.indicator (fun _ => (1 : ℝ)) (z i) :=
    Finset.measurable_sum _ fun i _ => (measurable_const.indicator hS).comp (measurable_pi_apply i)
  exact (h1.pow_const _).add (measurable_const.mul (measurable_const.sub h2))

theorem measurable_Fs [MeasurableSpace X] {y : X → Fin d → ℝ} (hy : Measurable y) {S : Set X}
    (hS : MeasurableSet S) (a T : ℝ) (p : ℕ) {n : ℕ} :
    Measurable fun z : Fin n → X => Fs y S a T p z := by
  unfold Fs
  refine Measurable.div_const ?_ _
  have h := Finset.inf'_induction (univ_nonempty (α := Finset (Fin n)))
    (fun G => fun z : Fin n → X => Phi y S a T p G z) (p := Measurable)
    (fun f₁ h₁ f₂ h₂ => h₁.inf h₂) (fun G _ => measurable_Phi hy hS a T p G)
  have e : (fun z : Fin n → X => univ.inf' univ_nonempty fun G : Finset (Fin n) => Phi y S a T p G z)
      = univ.inf' univ_nonempty (fun G => fun z : Fin n → X => Phi y S a T p G z) := by
    funext z; rw [Finset.inf'_apply]
  rw [e]; exact h

/-- Removing the changed index from `G` costs at most `T`. -/
theorem Phi_erase (y : X → Fin d → ℝ) (S : Set X) {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) (p : ℕ)
    {n : ℕ} (G : Finset (Fin n)) (z : Fin n → X) (j : Fin n) (w : X) :
    Phi y S a T p (G.erase j) (Function.update z j w) ≤ Phi y S a T p G z + T := by
  unfold Phi
  have hg : gram (G.erase j) (fun i => y (Function.update z j w i)) a
      = gram (G.erase j) (fun i => y (z i)) a := by
    unfold gram
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hs : ∑ i ∈ G.erase j, S.indicator (fun _ => (1 : ℝ)) (Function.update z j w i)
      = ∑ i ∈ G.erase j, S.indicator (fun _ => (1 : ℝ)) (z i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hg, hs]
  have h1 : trace (gram (G.erase j) (fun i => y (z i)) a ^ p) ^ ((1 : ℝ) / p)
      ≤ trace (gram G (fun i => y (z i)) a ^ p) ^ ((1 : ℝ) / p) :=
    Real.rpow_le_rpow (trace_gram_nonneg _ _ ha p) (trace_gram_erase_le G _ ha j p)
      (by positivity)
  have h2 : ∑ i ∈ G, S.indicator (fun _ => (1 : ℝ)) (z i)
      ≤ ∑ i ∈ G.erase j, S.indicator (fun _ => (1 : ℝ)) (z i) + 1 := by
    by_cases hj : j ∈ G
    · rw [← Finset.sum_erase_add G _ hj]
      have := ind_le_one S (z j)
      linarith
    · rw [Finset.erase_eq_of_notMem hj]; linarith
  have h3 : T * ((n : ℝ) - ∑ i ∈ G.erase j, S.indicator (fun _ => (1 : ℝ)) (z i))
      ≤ T * ((n : ℝ) - ∑ i ∈ G, S.indicator (fun _ => (1 : ℝ)) (z i) + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hT
  linarith

theorem Fs_update_le (y : X → Fin d → ℝ) (S : Set X) {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) (p : ℕ)
    {n : ℕ} (hn : 0 < n) (z : Fin n → X) (j : Fin n) (w : X) :
    Fs y S a T p (Function.update z j w) ≤ Fs y S a T p z + T / n := by
  obtain ⟨G, -, hG⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := Finset (Fin n)))
    (fun G => Phi y S a T p G z)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 : Fs y S a T p (Function.update z j w)
      ≤ Phi y S a T p (G.erase j) (Function.update z j w) / n :=
    Fs_le_Phi y S a T p (G.erase j) _
  have h2 := Phi_erase y S ha hT p G z j w
  have h3 : Fs y S a T p z = Phi y S a T p G z / n := by unfold Fs; rw [hG]
  rw [h3, ← add_div]
  exact h1.trans (div_le_div_of_nonneg_right h2 hn'.le)

theorem Fs_BD [MeasurableSpace X] (y : X → Fin d → ℝ) (S : Set X) {a T : ℝ} (ha : 0 ≤ a)
    (hT : 0 ≤ T) (p : ℕ) {n : ℕ} (hn : 0 < n) :
    BD (fun z : Fin n → X => Fs y S a T p z) (T / n) := by
  intro z i w
  rw [abs_le]
  constructor
  · have h := Fs_update_le y S ha hT p hn (Function.update z i w) i (z i)
    rw [Function.update_idem, Function.update_eq_self] at h
    linarith
  · have h := Fs_update_le y S ha hT p hn z i w
    linarith

/-- The deterministic step: a small surrogate value yields a large good subset. -/
theorem Fs_good (y : X → Fin d → ℝ) (S : Set X) {a T : ℝ} (ha : 0 ≤ a) (hT : 0 < T) {p : ℕ}
    (hp : 1 ≤ p) {n : ℕ} (hn : 0 < n) (z : Fin n → X) {R : ℝ} (hz : Fs y S a T p z < R) :
    ∃ G : Finset (Fin n), (n : ℝ) - n * R / T < G.card ∧ (∀ i ∈ G, z i ∈ S) ∧
      ∀ v : Fin d → ℝ, ∑ i ∈ G, (y (z i) ⬝ᵥ v) ^ 2 ≤ (v ⬝ᵥ v) * (n * R) := by
  classical
  obtain ⟨G, -, hG⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := Finset (Fin n)))
    (fun G => Phi y S a T p G z)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hPhi : Phi y S a T p G z < n * R := by
    unfold Fs at hz
    rw [hG, div_lt_iff₀ hn'] at hz
    linarith
  set Zr := trace (gram G (fun i => y (z i)) a ^ p) ^ ((1 : ℝ) / p) with hZr
  have hZr0 : 0 ≤ Zr := Real.rpow_nonneg (trace_gram_nonneg _ _ ha p) _
  have hcount : ∑ i ∈ G, S.indicator (fun _ => (1 : ℝ)) (z i)
      = ((G.filter fun i => z i ∈ S).card : ℝ) := by
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Set.indicator_apply]
  have hPhi_eq : Phi y S a T p G z
      = Zr + T * ((n : ℝ) - ((G.filter fun i => z i ∈ S).card : ℝ)) := by
    unfold Phi; rw [hcount]
  have hpen : 0 ≤ T * ((n : ℝ) - ((G.filter fun i => z i ∈ S).card : ℝ)) := by
    rw [← hcount]; exact mul_nonneg hT.le (sub_nonneg.2 (sum_ind_le S G z))
  refine ⟨G.filter fun i => z i ∈ S, ?_, ?_, ?_⟩
  · have h1 : T * ((n : ℝ) - ((G.filter fun i => z i ∈ S).card : ℝ)) < n * R := by
      rw [hPhi_eq] at hPhi; linarith
    have h2 : (n : ℝ) - ((G.filter fun i => z i ∈ S).card : ℝ) < n * R / T := by
      rw [lt_div_iff₀ hT, mul_comm]; exact h1
    linarith
  · intro i hi; exact (Finset.mem_filter.1 hi).2
  · intro v
    have hvv : 0 ≤ v ⬝ᵥ v := by
      simp only [dotProduct]; exact sum_nonneg fun i _ => mul_self_nonneg _
    calc ∑ i ∈ G.filter (fun i => z i ∈ S), (y (z i) ⬝ᵥ v) ^ 2
        ≤ ∑ i ∈ G, (y (z i) ⬝ᵥ v) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun i _ _ => sq_nonneg _)
      _ ≤ (v ⬝ᵥ v) * Zr := sum_sq_le_trace_rpow G (fun i => y (z i)) ha hp v
      _ ≤ (v ⬝ᵥ v) * (n * R) := by
          refine mul_le_mul_of_nonneg_left ?_ hvv
          rw [hPhi_eq] at hPhi; linarith

end Surr

/-! # Expectation of the surrogate -/

theorem rpow_le_lin {t M : ℝ} (ht : 0 ≤ t) (hM : 0 < M) {p : ℕ} (hp : 1 ≤ p) :
    t ^ ((1 : ℝ) / p) ≤ M + M / M ^ p * t := by
  have hMp : 0 < M ^ p := pow_pos hM p
  set s := t / M ^ p with hs
  have hs0 : 0 ≤ s := div_nonneg ht hMp.le
  have hq0 : (0 : ℝ) ≤ 1 / p := by positivity
  have hq1 : (1 : ℝ) / p ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hp
  have hsq : s ^ ((1 : ℝ) / p) ≤ 1 + s := by
    rcases le_total s 1 with h | h
    · have := Real.rpow_le_one hs0 h hq0; linarith
    · have := Real.rpow_le_rpow_of_exponent_le h hq1
      rw [Real.rpow_one] at this; linarith
  have ht' : t = s * M ^ p := by rw [hs, div_mul_cancel₀ _ hMp.ne']
  have hMq : (M ^ p) ^ ((1 : ℝ) / p) = M := by
    rw [one_div]; exact Real.pow_rpow_inv_natCast hM.le (by omega)
  calc t ^ ((1 : ℝ) / p) = s ^ ((1 : ℝ) / p) * M := by
        rw [ht', Real.mul_rpow hs0 hMp.le, hMq]
    _ ≤ (1 + s) * M := mul_le_mul_of_nonneg_right hsq hM.le
    _ = M + M / M ^ p * t := by rw [hs]; ring

theorem integral_rpow_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (hfi : Integrable f P) {M : ℝ}
    (hM : 0 < M) {p : ℕ} (hp : 1 ≤ p) (hI : ∫ ω, f ω ∂P ≤ M ^ p) :
    Integrable (fun ω => f ω ^ ((1 : ℝ) / p)) P ∧ ∫ ω, f ω ^ ((1 : ℝ) / p) ∂P ≤ 2 * M := by
  have hg : Integrable (fun ω => M + M / M ^ p * f ω) P :=
    (integrable_const M).add (hfi.const_mul _)
  have hb : ∀ ω, f ω ^ ((1 : ℝ) / p) ≤ M + M / M ^ p * f ω := fun ω => rpow_le_lin (hf0 ω) hM hp
  have hi : Integrable (fun ω => f ω ^ ((1 : ℝ) / p)) P := by
    refine hg.mono' (hf.pow_const _).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hf0 ω) _)]
    exact hb ω
  refine ⟨hi, ?_⟩
  have hMp : 0 < M ^ p := pow_pos hM p
  calc ∫ ω, f ω ^ ((1 : ℝ) / p) ∂P ≤ ∫ ω, (M + M / M ^ p * f ω) ∂P := integral_mono hi hg hb
    _ = M + M / M ^ p * ∫ ω, f ω ∂P := by
        rw [integral_add (integrable_const M) (hfi.const_mul _), integral_const, integral_const_mul]
        simp
    _ ≤ M + M / M ^ p * M ^ p := by
        have : 0 ≤ M / M ^ p := div_nonneg hM.le hMp.le
        nlinarith
    _ = 2 * M := by rw [div_mul_cancel₀ _ hMp.ne']; ring

theorem integral_coord {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    {n : ℕ} (i : Fin n) {g : X → ℝ} (hg : Measurable g) (hgi : Integrable g D) :
    Integrable (fun z : Fin n → X => g (z i)) (Measure.pi fun _ => D) ∧
      ∫ z, g (z i) ∂(Measure.pi fun _ : Fin n => D) = ∫ x, g x ∂D := by
  have hmp := measurePreserving_eval (fun _ : Fin n => D) i
  have hmap : Measure.map (fun z : Fin n → X => z i) (Measure.pi fun _ : Fin n => D) = D :=
    hmp.map_eq
  refine ⟨?_, ?_⟩
  · have : Integrable g (Measure.map (fun z : Fin n → X => z i) (Measure.pi fun _ : Fin n => D)) := by
      rw [hmap]; exact hgi
    exact this.comp_aemeasurable (measurable_pi_apply i).aemeasurable
  · have h := integral_map (μ := Measure.pi fun _ : Fin n => D)
      (φ := fun z : Fin n → X => z i) (measurable_pi_apply i).aemeasurable (f := g)
      (by rw [hmap]; exact hg.aestronglyMeasurable)
    rw [hmap] at h
    exact h.symm

theorem integral_Fs_le {d : ℕ} {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] {y : X → Fin d → ℝ} (hy : Measurable y) {S : Set X}
    (hS : MeasurableSet S) {q : X → ℝ} (hq : Measurable q) (hqi : Integrable q D)
    (hq0 : ∀ x, 0 ≤ q x) {L : ℝ} (hL : 0 < L) (hqS : ∀ x, x ∉ S → L ≤ q x)
    {a T : ℝ} (ha : 0 < a) (hT : 0 ≤ T) {p : ℕ} (hp : 1 ≤ p) {n : ℕ} (hn : 0 < n)
    {M : ℝ} (hM : 0 < M)
    (hZi : Integrable (Zp y n a p) (Measure.pi fun _ : Fin n => D))
    (hZ : ∫ z, Zp y n a p z ∂(Measure.pi fun _ : Fin n => D) ≤ M ^ p) :
    ∫ z, Fs y S a T p z ∂(Measure.pi fun _ : Fin n => D) ≤ 2 * M / n + T / L * ∫ x, q x ∂D := by
  set P := Measure.pi fun _ : Fin n => D with hP
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set Ψ : (Fin n → X) → ℝ :=
    fun z => (Zp y n a p z ^ ((1 : ℝ) / p) + T / L * ∑ i, q (z i)) / n with hΨ
  have hpt : ∀ z, Fs y S a T p z ≤ Ψ z := by
    intro z
    refine (Fs_le_Phi y S a T p univ z).trans ?_
    apply div_le_div_of_nonneg_right _ hn'.le
    have hpen : (n : ℝ) - ∑ i, S.indicator (fun _ => (1 : ℝ)) (z i) ≤ ∑ i, q (z i) / L := by
      have : (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
      rw [this, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h : z i ∈ S
      · rw [Set.indicator_of_mem h, sub_self]; exact div_nonneg (hq0 _) hL.le
      · rw [Set.indicator_of_notMem h, sub_zero, le_div_iff₀ hL, one_mul]; exact hqS _ h
    have h2 : T * ((n : ℝ) - ∑ i, S.indicator (fun _ => (1 : ℝ)) (z i))
        ≤ T / L * ∑ i, q (z i) := by
      calc T * ((n : ℝ) - ∑ i, S.indicator (fun _ => (1 : ℝ)) (z i))
          ≤ T * ∑ i, q (z i) / L := mul_le_mul_of_nonneg_left hpen hT
        _ = T / L * ∑ i, q (z i) := by rw [← Finset.sum_div]; ring
    show trace (gram univ (fun i => y (z i)) a ^ p) ^ ((1 : ℝ) / p)
        + T * ((n : ℝ) - ∑ i ∈ univ, S.indicator (fun _ => (1 : ℝ)) (z i))
      ≤ Zp y n a p z ^ ((1 : ℝ) / p) + T / L * ∑ i, q (z i)
    unfold Zp
    linarith
  have hA := integral_rpow_le P (measurable_Zp hy n a p) (fun z => Zp_nonneg n ha.le p z) hZi
    hM hp hZ
  have hcoord := fun i : Fin n => integral_coord D i hq hqi
  have hsumi : Integrable (fun z : Fin n → X => ∑ i, q (z i)) P :=
    integrable_finsetSum _ fun i _ => (hcoord i).1
  have hΨi : Integrable Ψ P := (hA.1.add (hsumi.const_mul _)).div_const _
  have hFi : Integrable (fun z => Fs y S a T p z) P :=
    integrable_of_bdd P (measurable_Fs hy hS a T p) (Fs_abs_le y S ha.le hT p)
  have hsumI : ∫ z, ∑ i, q (z i) ∂P = n * ∫ x, q x ∂D := by
    rw [integral_finsetSum _ fun i _ => (hcoord i).1]
    rw [Finset.sum_congr rfl fun i _ => (hcoord i).2]
    simp
  calc ∫ z, Fs y S a T p z ∂P ≤ ∫ z, Ψ z ∂P := integral_mono hFi hΨi hpt
    _ = (∫ z, Zp y n a p z ^ ((1 : ℝ) / p) ∂P + T / L * ∫ z, ∑ i, q (z i) ∂P) / n := by
        rw [hΨ, integral_div, integral_add hA.1 (hsumi.const_mul _), integral_const_mul]
    _ ≤ (2 * M + T / L * (n * ∫ x, q x ∂D)) / n := by
        rw [hsumI]
        exact div_le_div_of_nonneg_right (by linarith [hA.2]) hn'.le
    _ = 2 * M / n + T / L * ∫ x, q x ∂D := by
        field_simp

end E49
end GaussMixGated.ExactReal

end
end

/-! ## Part `E49_Main` -/

section
open Matrix Finset MeasureTheory Real

noncomputable section

namespace GaussMixGated.ExactReal
namespace E49

/-! # Numerics -/

theorem one_add_inv_pow_le (p : ℕ) (hp : 1 ≤ p) : (1 + 1 / (p : ℝ)) ^ p ≤ exp 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  calc (1 + 1 / (p : ℝ)) ^ p ≤ (exp (1 / p)) ^ p := by
        apply pow_le_pow_left₀ (by positivity)
        have := Real.add_one_le_exp (1 / (p : ℝ)); linarith
    _ = exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp

theorem exp_one_le_three : exp 1 ≤ 3 := by
  have := Real.exp_one_lt_d9; norm_num at this; linarith

theorem exp_two_lt : exp 2 < 7.5 := by
  have h := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith

theorem rho_le_exp {μ L : ℝ} (hμ : 0 ≤ μ) (hL : 0 < L) {p : ℕ} (hp : 1 ≤ p) :
    rho μ L (p * L) p ≤ exp (2 * μ / L) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : 1 + L / (p * L) = 1 + 1 / (p : ℝ) := by field_simp
  have he := one_add_inv_pow_le p hp
  have he3 := exp_one_le_three
  unfold rho
  rw [h1]
  have hμL : 0 ≤ μ / L := div_nonneg hμ hL.le
  have h2 : μ / L * ((1 + 1 / (p : ℝ)) ^ p - 1) ≤ μ / L * 2 :=
    mul_le_mul_of_nonneg_left (by linarith) hμL
  have h3 := Real.add_one_le_exp (2 * μ / L)
  have e : 2 * μ / L = μ / L * 2 := by ring
  linarith

theorem rho_pow_le {B L : ℝ} (hL : 0 < L) {d n p : ℕ} (hd : 1 ≤ d) (hp1 : 1 ≤ p)
    (hp : Real.log (2 * d) + 2 * n * B ^ 2 / L ≤ p) :
    rho (B ^ 2) L (p * L) p ^ n * (d * (p * L) ^ p) ≤ (exp 2 * (p * L)) ^ p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1
  have hpL : (0 : ℝ) < p * L := mul_pos hp0 hL
  have hρ0 := rho_nonneg (sq_nonneg B) hL hpL p
  have hρ := rho_le_exp (sq_nonneg B) hL hp1
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog0 : 0 ≤ Real.log (2 * d) := Real.log_nonneg (by linarith)
  have hnB : 0 ≤ 2 * (n : ℝ) * B ^ 2 / L := div_nonneg (by positivity) hL.le
  have h1 : rho (B ^ 2) L (p * L) p ^ n ≤ exp p := by
    calc rho (B ^ 2) L (p * L) p ^ n ≤ exp (2 * B ^ 2 / L) ^ n := pow_le_pow_left₀ hρ0 hρ n
      _ = exp (n * (2 * B ^ 2 / L)) := (Real.exp_nat_mul _ n).symm
      _ ≤ exp p := by
          apply Real.exp_le_exp.2
          have : (n : ℝ) * (2 * B ^ 2 / L) = 2 * n * B ^ 2 / L := by ring
          linarith
  have h2 : (d : ℝ) ≤ exp p := by
    calc (d : ℝ) ≤ 2 * d := by linarith
      _ = exp (Real.log (2 * d)) := (Real.exp_log (by linarith)).symm
      _ ≤ exp p := Real.exp_le_exp.2 (by linarith)
  have hpow0 : 0 ≤ ((p : ℝ) * L) ^ p := pow_nonneg hpL.le p
  calc rho (B ^ 2) L (p * L) p ^ n * (d * (p * L) ^ p) ≤ exp p * (exp p * (p * L) ^ p) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 hpow0)
          (mul_nonneg (by positivity) hpow0) (Real.exp_pos _).le
    _ = (exp 2 * (p * L)) ^ p := by
        have e : exp 2 ^ p = exp p * exp p := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
        rw [mul_pow (exp 2), e]; ring

/-! # Euclidean helpers -/

section Eucl

variable {d : ℕ}

/-- Centered coordinates `x - m` as a plain vector. -/
def cen (m x : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ := WithLp.ofLp (x - m)

theorem measurable_cen (m : EuclideanSpace ℝ (Fin d)) : Measurable (cen m) := by
  unfold cen; fun_prop

theorem measurable_dot_cen (m : EuclideanSpace ℝ (Fin d)) :
    Measurable fun x => cen m x ⬝ᵥ cen m x := by
  simp only [dotProduct]
  exact Finset.measurable_sum _ fun j _ =>
    ((measurable_pi_apply j).comp (measurable_cen m)).mul
      ((measurable_pi_apply j).comp (measurable_cen m))

theorem dot_cen_eq_inner (m x : EuclideanSpace ℝ (Fin d)) (u : Fin d → ℝ) :
    u ⬝ᵥ cen m x = inner ℝ (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)) (x - m) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [cen, dotProduct, Pi.star_apply, star_trivial]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem norm_sq_eq_dot (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 = WithLp.ofLp v ⬝ᵥ WithLp.ofLp v := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp only [Real.norm_eq_abs, sq_abs]
  simp only [dotProduct, sq]

theorem dot_self_eq_sum_single (v : Fin d → ℝ) :
    v ⬝ᵥ v = ∑ j, (Pi.single j (1 : ℝ) ⬝ᵥ v) ^ 2 := by
  simp only [single_dotProduct, one_mul]
  simp only [dotProduct, sq]

theorem single_dot_single (j : Fin d) : Pi.single j (1 : ℝ) ⬝ᵥ Pi.single j (1 : ℝ) = 1 := by
  rw [single_dotProduct, Pi.single_eq_same, one_mul]

theorem dot_self_nonneg' (v : Fin d → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simp only [dotProduct]; exact Finset.sum_nonneg fun j _ => mul_self_nonneg _

end Eucl

/-! # The main theorem -/

theorem main (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ (d : ℕ), 1 ≤ d → ∀ (B τ : ℝ), 0 ≤ B → 0 < τ → τ < 1 →
    ∀ (D : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure D → MemLp id 2 D →
      (∀ v : EuclideanSpace ℝ (Fin d),
        ∫ x, dotE v (x - ∫ y, y ∂D) ^ 2 ∂D ≤ B ^ 2 * ‖v‖ ^ 2) →
    ∀ n : ℕ, C * (d * Real.log (2 * d) + Real.log (1 / τ)) ≤ n →
      ∃ E : Set (Fin n → EuclideanSpace ℝ (Fin d)), MeasurableSet E ∧
        (∀ x ∈ E, ∃ G : Finset (Fin n), (1 - α / 2) * n ≤ G.card ∧
          ∀ v : EuclideanSpace ℝ (Fin d),
            (1 / (n : ℝ)) * ∑ i ∈ G, dotE v (x i - ∫ y, y ∂D) ^ 2 ≤ K * B ^ 2 * ‖v‖ ^ 2) ∧
        ENNReal.ofReal (1 - τ / 2) ≤ (Measure.pi (fun _ : Fin n => D)) E := by
  refine ⟨200 / α ^ 2, 100, by positivity, by norm_num, ?_⟩
  intro d hd B τ hB hτ hτ1 D hD hL2 hvar n hn
  have := hD
  set m : EuclideanSpace ℝ (Fin d) := ∫ y, y ∂D with hm
  -- numerics
  have hα0 : α ≠ 0 := hα.ne'
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdne : (d : ℝ) ≠ 0 := by positivity
  have hlog2 := Real.log_two_gt_d9
  have hℓ2 : Real.log 2 ≤ Real.log (2 * d) := Real.log_le_log (by norm_num) (by linarith)
  have hτlog : 0 < Real.log (1 / τ) := Real.log_pos (one_lt_one_div hτ hτ1)
  have hdℓ : Real.log (2 * d) ≤ d * Real.log (2 * d) := by
    have h0 : 0 ≤ Real.log (2 * d) := by linarith
    nlinarith
  have hX : 0 < (d : ℝ) * Real.log (2 * d) + Real.log (1 / τ) := by linarith
  have hnpos' : (0 : ℝ) < n := lt_of_lt_of_le (mul_pos (by positivity) hX) hn
  have hnpos : 0 < n := by exact_mod_cast hnpos'
  have hn0 : (n : ℝ) ≠ 0 := hnpos'.ne'
  have e2 : 200 * ((d : ℝ) * Real.log (2 * d) + Real.log (1 / τ)) ≤ n * α ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hn (sq_nonneg α)
    have h' : 200 / α ^ 2 * ((d : ℝ) * Real.log (2 * d) + Real.log (1 / τ)) * α ^ 2
        = 200 * ((d : ℝ) * Real.log (2 * d) + Real.log (1 / τ)) := by
      field_simp
    linarith
  -- second moments of the centered coordinates
  have hsqint : ∀ u : Fin d → ℝ, Integrable (fun x => (u ⬝ᵥ cen m x) ^ 2) D := by
    intro u
    have h1 : MemLp (fun x : EuclideanSpace ℝ (Fin d) => x - m) 2 D := hL2.sub (memLp_const m)
    have h2 := (h1.const_inner (𝕜 := ℝ)
      (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))).integrable_sq
    refine h2.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [dot_cen_eq_inner]
  have hmom0 : ∀ u : Fin d → ℝ, ∫ x, (u ⬝ᵥ cen m x) ^ 2 ∂D ≤ B ^ 2 * (u ⬝ᵥ u) := by
    intro u
    have h := hvar (WithLp.toLp 2 u)
    rw [norm_sq_eq_dot] at h
    exact h
  rcases hB.eq_or_lt with hB0 | hBpos
  · ----------------------------------------------------------------
    -- `B = 0`: the sample is almost surely constant
    subst hB0
    have hae : ∀ᵐ x ∂D, x = m := by
      have hj : ∀ j : Fin d, ∀ᵐ x ∂D, cen m x j = 0 := by
        intro j
        have hint := hsqint (Pi.single j 1)
        have hle : ∫ x, (Pi.single j (1 : ℝ) ⬝ᵥ cen m x) ^ 2 ∂D ≤ 0 := by
          have := hmom0 (Pi.single j 1)
          rw [single_dot_single] at this
          simpa using this
        have h0 : ∫ x, (Pi.single j (1 : ℝ) ⬝ᵥ cen m x) ^ 2 ∂D = 0 :=
          le_antisymm hle (integral_nonneg fun x => sq_nonneg _)
        rw [integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hint] at h0
        filter_upwards [h0] with x hx
        simp only [Pi.zero_apply, single_dotProduct, one_mul] at hx
        exact (pow_eq_zero_iff two_ne_zero).1 hx
      filter_upwards [ae_all_iff.2 hj] with x hx
      have : x - m = 0 := PiLp.ext fun j => by simpa [cen] using hx j
      exact sub_eq_zero.1 this
    have hm1 : D {m} = 1 := by
      have hc : D {m}ᶜ = 0 := by
        rw [ae_iff] at hae
        have e : {a | ¬a = m} = ({m} : Set (EuclideanSpace ℝ (Fin d)))ᶜ := by ext x; simp
        rwa [e] at hae
      exact (prob_compl_eq_zero_iff (measurableSet_singleton m)).1 hc
    refine ⟨Set.univ.pi fun _ => {m}, MeasurableSet.univ_pi fun _ => measurableSet_singleton m,
      ?_, ?_⟩
    · intro z hz
      have hzm : ∀ i, z i = m := fun i => hz i (Set.mem_univ i)
      refine ⟨univ, ?_, fun v => ?_⟩
      · rw [card_univ, Fintype.card_fin]
        have : 0 ≤ α / 2 * n := by positivity
        linarith
      · simp [hzm, dotE]
    · rw [Measure.pi_pi]
      simp only [hm1, Finset.prod_const_one]
      exact ENNReal.ofReal_le_one.2 (by linarith)
  · ----------------------------------------------------------------
    -- `B > 0`
    have hB2 : 0 < B ^ 2 := by positivity
    have hBne : B ≠ 0 := hBpos.ne'
    obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = 8 * d * B ^ 2 / α := ⟨_, rfl⟩
    have hL : 0 < L := by rw [hLdef]; exact div_pos (mul_pos (by linarith) hB2) hα
    obtain ⟨S, hSdef⟩ : ∃ S : Set (EuclideanSpace ℝ (Fin d)),
        S = {x | cen m x ⬝ᵥ cen m x ≤ L} := ⟨_, rfl⟩
    have hS : MeasurableSet S := by
      rw [hSdef]; exact measurableSet_le (measurable_dot_cen m) measurable_const
    obtain ⟨ytr, hytr⟩ : ∃ f : EuclideanSpace ℝ (Fin d) → Fin d → ℝ,
        f = S.indicator (cen m) := ⟨_, rfl⟩
    have hy : Measurable ytr := by rw [hytr]; exact (measurable_cen m).indicator hS
    have hbd : ∀ x, ytr x ⬝ᵥ ytr x ≤ L := by
      intro x
      by_cases h : x ∈ S
      · rw [hytr, Set.indicator_of_mem h]
        rw [hSdef] at h; exact h
      · rw [hytr, Set.indicator_of_notMem h, dotProduct_zero]; exact hL.le
    have hmom : ∀ u : Fin d → ℝ, u ⬝ᵥ u = 1 → ∫ x, (u ⬝ᵥ ytr x) ^ 2 ∂D ≤ B ^ 2 := by
      intro u hu
      calc ∫ x, (u ⬝ᵥ ytr x) ^ 2 ∂D ≤ ∫ x, (u ⬝ᵥ cen m x) ^ 2 ∂D := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
              (hsqint u) (Filter.Eventually.of_forall fun x => ?_)
            show (u ⬝ᵥ ytr x) ^ 2 ≤ (u ⬝ᵥ cen m x) ^ 2
            by_cases h : x ∈ S
            · exact le_of_eq (by rw [hytr, Set.indicator_of_mem h])
            · rw [hytr, Set.indicator_of_notMem h, dotProduct_zero, zero_pow two_ne_zero]
              exact sq_nonneg _
        _ ≤ B ^ 2 * (u ⬝ᵥ u) := hmom0 u
        _ = B ^ 2 := by rw [hu, mul_one]
    -- the degree `p` and the shift `a`
    have hℓ0 : 0 < Real.log (2 * d) := by linarith
    have hparg : 0 < Real.log (2 * d) + 2 * n * B ^ 2 / L := by
      have : 0 ≤ 2 * (n : ℝ) * B ^ 2 / L := div_nonneg (by positivity) hL.le
      linarith
    obtain ⟨p, hpdef⟩ : ∃ p : ℕ, p = ⌈Real.log (2 * d) + 2 * n * B ^ 2 / L⌉₊ := ⟨_, rfl⟩
    have hp1 : 1 ≤ p := by rw [hpdef]; exact Nat.one_le_ceil_iff.2 hparg
    have hp_ge : Real.log (2 * d) + 2 * n * B ^ 2 / L ≤ p := by rw [hpdef]; exact Nat.le_ceil _
    have hp_lt : (p : ℝ) < Real.log (2 * d) + 2 * n * B ^ 2 / L + 1 := by
      rw [hpdef]; exact Nat.ceil_lt_add_one hparg.le
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1
    obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = p * L := ⟨_, rfl⟩
    have ha : 0 < a := by rw [hadef]; exact mul_pos hp0 hL
    -- expected trace power
    obtain ⟨hZi, hZ⟩ := integral_Zp D hy hL (sq_nonneg B) hbd hmom ha p n
    obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = exp 2 * a := ⟨_, rfl⟩
    have hM : 0 < M := by rw [hMdef]; exact mul_pos (exp_pos 2) ha
    have hZM : ∫ z, Zp ytr n a p z ∂(Measure.pi fun _ : Fin n => D) ≤ M ^ p := by
      refine hZ.trans ?_
      rw [hMdef, hadef]
      exact rho_pow_le hL hd hp1 hp_ge
    -- truncation count via Markov
    have hq_eq : ∀ x, cen m x ⬝ᵥ cen m x = ∑ j : Fin d, (Pi.single j (1 : ℝ) ⬝ᵥ cen m x) ^ 2 :=
      fun x => dot_self_eq_sum_single _
    have hqint : Integrable (fun x => cen m x ⬝ᵥ cen m x) D := by
      have := integrable_finsetSum (μ := D) (univ : Finset (Fin d))
        (f := fun j x => (Pi.single j (1 : ℝ) ⬝ᵥ cen m x) ^ 2)
        (fun j _ => hsqint (Pi.single j 1))
      exact this.congr (Filter.Eventually.of_forall fun x => (hq_eq x).symm)
    have hqI : ∫ x, cen m x ⬝ᵥ cen m x ∂D ≤ d * B ^ 2 := by
      simp_rw [hq_eq]
      rw [integral_finsetSum _ fun j _ => hsqint (Pi.single j 1)]
      calc ∑ j : Fin d, ∫ x, (Pi.single j (1 : ℝ) ⬝ᵥ cen m x) ^ 2 ∂D ≤ ∑ _j : Fin d, B ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            have := hmom0 (Pi.single j 1)
            rwa [single_dot_single, mul_one] at this
        _ = d * B ^ 2 := by simp
    have hqS : ∀ x, x ∉ S → L ≤ cen m x ⬝ᵥ cen m x := by
      intro x hx
      rw [hSdef] at hx
      simp only [Set.mem_ofPred_eq, not_le] at hx
      exact hx.le
    -- the penalty weight
    obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = 2 * 100 * B ^ 2 / α := ⟨_, rfl⟩
    have hT : 0 < T := by rw [hTdef]; exact div_pos (mul_pos (by norm_num) hB2) hα
    have hIF := integral_Fs_le D hy hS (measurable_dot_cen m) hqint (fun x => dot_self_nonneg' _)
      hL hqS ha hT.le hp1 hnpos hM hZi hZM
    -- numerical bounds on the expectation
    have hTL : T / L * ∫ x, cen m x ⬝ᵥ cen m x ∂D ≤ 25 * B ^ 2 := by
      calc T / L * ∫ x, cen m x ⬝ᵥ cen m x ∂D ≤ T / L * (d * B ^ 2) :=
            mul_le_mul_of_nonneg_left hqI (div_nonneg hT.le hL.le)
        _ = 25 * B ^ 2 := by
            rw [hTdef, hLdef]; field_simp; ring
    have hLn : L * (Real.log (2 * d) + 1) ≤ n * B ^ 2 := by
      set ℓ := Real.log (2 * d) with hℓ
      have e0 : 8 * (ℓ + 1) ≤ 200 * ℓ := by linarith
      have e1 : 8 * (d : ℝ) * (ℓ + 1) * α ≤ 200 * d * ℓ := by
        have h1 : 8 * (d : ℝ) * (ℓ + 1) * α ≤ 8 * d * (ℓ + 1) :=
          mul_le_of_le_one_right (by positivity) hα1.le
        have h2 := mul_le_mul_of_nonneg_left e0 (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
        linarith
      have e3 : 8 * (d : ℝ) * (ℓ + 1) ≤ n * α := by
        have : 8 * (d : ℝ) * (ℓ + 1) * α ≤ n * α * α := by nlinarith
        exact le_of_mul_le_mul_right this hα
      rw [hLdef, div_mul_eq_mul_div, div_le_iff₀ hα]
      have := mul_le_mul_of_nonneg_left e3 (sq_nonneg B)
      linarith
    have hpL : (p : ℝ) * L ≤ 3 * n * B ^ 2 := by
      have h1 : (p : ℝ) * L < (Real.log (2 * d) + 2 * n * B ^ 2 / L + 1) * L :=
        mul_lt_mul_of_pos_right hp_lt hL
      have h2 : (Real.log (2 * d) + 2 * n * B ^ 2 / L + 1) * L
          = L * (Real.log (2 * d) + 1) + 2 * n * B ^ 2 := by
        field_simp; ring
      linarith
    have h2M : 2 * M / n ≤ 45 * B ^ 2 := by
      rw [div_le_iff₀ hnpos', hMdef, hadef]
      have he2 := exp_two_lt
      have : exp 2 * (p * L) ≤ 7.5 * (3 * n * B ^ 2) :=
        mul_le_mul he2.le hpL (mul_pos hp0 hL).le (by norm_num)
      linarith
    have hEF : ∫ z, Fs ytr S a T p z ∂(Measure.pi fun _ : Fin n => D) ≤ 70 * B ^ 2 := by
      linarith
    -- McDiarmid
    have hFm := measurable_Fs hy hS a T p (n := n)
    have hFb := Fs_abs_le ytr S ha.le hT.le p (n := n)
    have hBD := Fs_BD ytr S ha.le hT.le p hnpos
    have hMcD := mcdiarmid D n (fun z => Fs ytr S a T p z) hFm ⟨_, hFb⟩ (T / n)
      (div_nonneg hT.le hnpos'.le) hBD (25 * B ^ 2) (by positivity)
    have hexp : -(25 * B ^ 2) ^ 2 / (2 * (n * (T / n) ^ 2)) = -(n * α ^ 2 / 128) := by
      rw [hTdef]; field_simp; ring
    have htail : exp (-(n * α ^ 2 / 128)) ≤ τ / 2 := by
      have hlogτ2 : Real.log (τ / 2) = -Real.log (1 / τ) - Real.log 2 := by
        rw [Real.log_div hτ.ne' two_ne_zero, one_div, Real.log_inv]; ring
      have : -(n * α ^ 2 / 128) ≤ Real.log (τ / 2) := by
        rw [hlogτ2]; linarith
      calc exp (-(n * α ^ 2 / 128)) ≤ exp (Real.log (τ / 2)) := Real.exp_le_exp.2 this
        _ = τ / 2 := Real.exp_log (by positivity)
    -- the event
    obtain ⟨E, hEdef⟩ : ∃ E : Set (Fin n → EuclideanSpace ℝ (Fin d)),
        E = {z | Fs ytr S a T p z < 100 * B ^ 2} := ⟨_, rfl⟩
    have hEm : MeasurableSet E := by rw [hEdef]; exact measurableSet_lt hFm measurable_const
    refine ⟨E, hEm, ?_, ?_⟩
    · intro z hz
      rw [hEdef] at hz
      have hz' : Fs ytr S a T p z < 100 * B ^ 2 := hz
      obtain ⟨G, hGcard, hGS, hGsum⟩ := Fs_good ytr S ha.le hT hp1 hnpos z hz'
      refine ⟨G, ?_, fun v => ?_⟩
      · have e : (n : ℝ) * (100 * B ^ 2) / T = α / 2 * n := by
          rw [hTdef]; field_simp
        rw [e] at hGcard
        linarith
      · have h1 := hGsum (WithLp.ofLp v)
        have h2 : ∑ i ∈ G, dotE v (z i - m) ^ 2
            = ∑ i ∈ G, (ytr (z i) ⬝ᵥ WithLp.ofLp v) ^ 2 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hytr, Set.indicator_of_mem (hGS i hi), dotProduct_comm]
          rfl
        rw [h2, norm_sq_eq_dot]
        calc 1 / (n : ℝ) * ∑ i ∈ G, (ytr (z i) ⬝ᵥ WithLp.ofLp v) ^ 2
            ≤ 1 / (n : ℝ) * ((WithLp.ofLp v ⬝ᵥ WithLp.ofLp v) * (n * (100 * B ^ 2))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 100 * B ^ 2 * (WithLp.ofLp v ⬝ᵥ WithLp.ofLp v) := by
              field_simp
    · have hsub : Eᶜ ⊆ {z | (∫ z', Fs ytr S a T p z' ∂(Measure.pi fun _ : Fin n => D))
          + 25 * B ^ 2 ≤ Fs ytr S a T p z} := by
        intro z hz
        rw [hEdef] at hz
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hz ⊢
        linarith
      have hPc : (Measure.pi fun _ : Fin n => D).real Eᶜ ≤ τ / 2 := by
        refine (measureReal_mono hsub).trans (hMcD.trans ?_)
        rw [hexp]; exact htail
      have hPE : 1 - τ / 2 ≤ (Measure.pi fun _ : Fin n => D).real E := by
        rw [probReal_compl_eq_one_sub hEm] at hPc; linarith
      calc ENNReal.ofReal (1 - τ / 2)
          ≤ ENNReal.ofReal ((Measure.pi fun _ : Fin n => D).real E) :=
            ENNReal.ofReal_le_ofReal hPE
        _ = (Measure.pi fun _ : Fin n => D) E := ENNReal.ofReal_toReal (measure_ne_top _ _)

end E49
end GaussMixGated.ExactReal

end
end

open MeasureTheory GaussMixGated.ExactReal

theorem solution (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ (d : ℕ), 1 ≤ d → ∀ (B τ : ℝ), 0 ≤ B → 0 < τ → τ < 1 →
    ∀ (D : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure D → MemLp id 2 D →
      (∀ v : EuclideanSpace ℝ (Fin d),
        ∫ x, dotE v (x - ∫ y, y ∂D) ^ 2 ∂D ≤ B ^ 2 * ‖v‖ ^ 2) →
    ∀ n : ℕ, C * (d * Real.log (2 * d) + Real.log (1 / τ)) ≤ n →
      ∃ E : Set (Fin n → EuclideanSpace ℝ (Fin d)), MeasurableSet E ∧
        (∀ x ∈ E, ∃ G : Finset (Fin n), (1 - α / 2) * n ≤ G.card ∧
          ∀ v : EuclideanSpace ℝ (Fin d),
            (1 / (n : ℝ)) * ∑ i ∈ G, dotE v (x i - ∫ y, y ∂D) ^ 2 ≤ K * B ^ 2 * ‖v‖ ^ 2) ∧
        ENNReal.ofReal (1 - τ / 2) ≤ (Measure.pi (fun _ : Fin n => D)) E :=
  GaussMixGated.ExactReal.E49.main α hα hα1
