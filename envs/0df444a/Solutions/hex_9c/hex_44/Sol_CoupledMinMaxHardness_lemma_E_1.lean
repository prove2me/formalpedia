-- Prove2me | solution 1 for CoupledMinMaxHardness.lemma_E_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:45:46.563687+00:00
-- url     : https://prove2.me/submissions/8392d58c-9807-472b-8613-19e1f8d8e38e

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
import Definitions.hex_b5.hex_b1.Def_CoupledMinMaxHardness_MatrixNorm
import Definitions.hex_11.hex_06.Def_CoupledMinMaxHardness_MinMax

set_option autoImplicit false

open scoped Matrix

namespace CoupledMinMaxHardness.EX

theorem norm1_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ norm1 M :=
  Real.iSup_nonneg fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem normInf_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ normInf M :=
  Real.iSup_nonneg fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem col_le_norm1 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    ∑ i, |M i j| ≤ norm1 M :=
  le_ciSup (f := fun j => ∑ i, |M i j|) (Set.finite_range _).bddAbove j

theorem row_le_normInf {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    ∑ j, |M i j| ≤ normInf M :=
  le_ciSup (f := fun i => ∑ j, |M i j|) (Set.finite_range _).bddAbove i

theorem norm1_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : norm1 Mᵀ = normInf M := by
  unfold norm1 normInf; simp [Matrix.transpose_apply]

theorem normInf_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : normInf Mᵀ = norm1 M := by
  unfold norm1 normInf; simp [Matrix.transpose_apply]

/-- Schur test, squared form: `∥Mx∥² ≤ ∥M∥₁ ∥M∥∞ ∥x∥²`. -/
theorem mulVec_sq_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    ∑ i, (M *ᵥ x) i ^ 2 ≤ norm1 M * normInf M * ∑ j, x j ^ 2 := by
  have hrow : ∀ i, (M *ᵥ x) i ^ 2 ≤ normInf M * ∑ j, |M i j| * x j ^ 2 := by
    intro i
    have h1 : |(M *ᵥ x) i| ≤ ∑ j, |M i j| * |x j| := by
      simp only [Matrix.mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      simp [abs_mul]
    have h2 : (∑ j, |M i j| * |x j|) ^ 2 ≤ (∑ j, |M i j|) * ∑ j, |M i j| * x j ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Real.sqrt |M i j|)
        (fun j => Real.sqrt |M i j| * |x j|)
      have e1 : ∀ j, Real.sqrt |M i j| * (Real.sqrt |M i j| * |x j|) = |M i j| * |x j| := by
        intro j; rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
      have e2 : ∀ j, Real.sqrt |M i j| ^ 2 = |M i j| := fun j => Real.sq_sqrt (abs_nonneg _)
      have e3 : ∀ j, (Real.sqrt |M i j| * |x j|) ^ 2 = |M i j| * x j ^ 2 := by
        intro j; rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
      simp only [e1, e2, e3] at this
      exact this
    have h3 : 0 ≤ ∑ j, |M i j| * x j ^ 2 := Finset.sum_nonneg fun j _ => by positivity
    calc (M *ᵥ x) i ^ 2 = |(M *ᵥ x) i| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ j, |M i j| * |x j|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ (∑ j, |M i j|) * ∑ j, |M i j| * x j ^ 2 := h2
      _ ≤ normInf M * ∑ j, |M i j| * x j ^ 2 := mul_le_mul_of_nonneg_right (row_le_normInf M i) h3
  calc ∑ i, (M *ᵥ x) i ^ 2 ≤ ∑ i, normInf M * ∑ j, |M i j| * x j ^ 2 := Finset.sum_le_sum fun i _ => hrow i
    _ = normInf M * ∑ j, (∑ i, |M i j|) * x j ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
        refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.sum_mul]
    _ ≤ normInf M * ∑ j, norm1 M * x j ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (normInf_nonneg M)
        exact mul_le_mul_of_nonneg_right (col_le_norm1 M j) (sq_nonneg _)
    _ = norm1 M * normInf M * ∑ j, x j ^ 2 := by rw [← Finset.mul_sum]; ring

/-- Schur test: `∥Mx∥ ≤ √(∥M∥₁ ∥M∥∞) ∥x∥` (Euclidean norms). -/
theorem nrm_mulVec_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    nrm (M *ᵥ x) ≤ Real.sqrt (norm1 M * normInf M) * nrm x := by
  unfold nrm
  rw [← Real.sqrt_mul (mul_nonneg (norm1_nonneg M) (normInf_nonneg M))]
  exact Real.sqrt_le_sqrt (mulVec_sq_le M x)

/-- Contraction form: `∥M∥₁ ≤ 1`, `∥M∥∞ ≤ 1` give `∥Mx∥ ≤ ∥x∥`. -/
theorem nrm_mulVec_le_of {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (h1 : norm1 M ≤ 1)
    (hinf : normInf M ≤ 1) (x : Fin n → ℝ) : nrm (M *ᵥ x) ≤ nrm x := by
  refine (nrm_mulVec_le M x).trans ?_
  have hs : Real.sqrt (norm1 M * normInf M) ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact mul_le_one₀ h1 (normInf_nonneg M) hinf
  have : 0 ≤ nrm x := Real.sqrt_nonneg _
  nlinarith

/-- Squared contraction form. -/
theorem sum_sq_mulVec_le_of {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (h1 : norm1 M ≤ 1)
    (hinf : normInf M ≤ 1) (x : Fin n → ℝ) : ∑ i, (M *ᵥ x) i ^ 2 ≤ ∑ j, x j ^ 2 := by
  refine (mulVec_sq_le M x).trans ?_
  have : norm1 M * normInf M ≤ 1 := mul_le_one₀ h1 (normInf_nonneg M) hinf
  have h0 : 0 ≤ ∑ j, x j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

end CoupledMinMaxHardness.EX


set_option autoImplicit false

open scoped Matrix

namespace CoupledMinMaxHardness.JC

open CoupledMinMaxHardness.EX

theorem dot_transpose {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) (w u : Fin d → ℝ) :
    dot (Dᵀ *ᵥ w) u = dot w (D *ᵥ u) := by
  simp only [dot, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem dot_add_left {d : ℕ} (a b u : Fin d → ℝ) : dot (a + b) u = dot a u + dot b u := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dot_add_right {d : ℕ} (a b u : Fin d → ℝ) : dot u (a + b) = dot u a + dot u b := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dot_sub_left {d : ℕ} (a b u : Fin d → ℝ) : dot (a - b) u = dot a u - dot b u := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem dot_sub_right {d : ℕ} (a b u : Fin d → ℝ) : dot u (a - b) = dot u a - dot u b := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem dot_neg_left {d : ℕ} (a u : Fin d → ℝ) : dot (-a) u = -dot a u := by
  simp only [dot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem dot_smul_left {d : ℕ} (r : ℝ) (a u : Fin d → ℝ) : dot (r • a) u = r * dot a u := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; ring_nf

theorem dot_smul_right {d : ℕ} (r : ℝ) (a u : Fin d → ℝ) : dot u (r • a) = r * dot u a := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem dot_comm' {d : ℕ} (a u : Fin d → ℝ) : dot a u = dot u a := by
  simp only [dot, mul_comm]

/-- Cauchy–Schwarz for the concatenation `(a, b)·(u, v)`. -/
theorem cs2 {d : ℕ} (a b u v : Fin d → ℝ) :
    (dot a u + dot b v) ^ 2 ≤
      (∑ i, a i ^ 2 + ∑ i, b i ^ 2) * (∑ i, u i ^ 2 + ∑ i, v i ^ 2) := by
  have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d ⊕ Fin d))
    (Sum.elim a b) (Sum.elim u v)
  simpa [Fintype.sum_sum_type, dot] using this

theorem abs_cs2 {d : ℕ} (a b u v : Fin d → ℝ) :
    |dot a u + dot b v| ≤ nrm2 a b * nrm2 u v := by
  unfold nrm2
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.abs_le_sqrt (cs2 a b u v)

theorem sumsq_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ ∑ i, u i ^ 2 :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem nrm_sq {d : ℕ} (u : Fin d → ℝ) : nrm u ^ 2 = ∑ i, u i ^ 2 :=
  Real.sq_sqrt (sumsq_nonneg u)

theorem nrm2_sq {d : ℕ} (u v : Fin d → ℝ) : nrm2 u v ^ 2 = ∑ i, u i ^ 2 + ∑ i, v i ^ 2 :=
  Real.sq_sqrt (add_nonneg (sumsq_nonneg u) (sumsq_nonneg v))

theorem nrm2_nonneg {d : ℕ} (u v : Fin d → ℝ) : 0 ≤ nrm2 u v := Real.sqrt_nonneg _

theorem nrm_nonneg' {d : ℕ} (u : Fin d → ℝ) : 0 ≤ nrm u := Real.sqrt_nonneg _

theorem nrm2_zero_right {d : ℕ} (u : Fin d → ℝ) : nrm2 u 0 = nrm u := by
  simp [nrm2, nrm]

/-- Coordinates of a cube point: `|(Mx)ᵢ| ≤ ∥M∥∞` for `x ∈ [-1,1]^n`. -/
theorem abs_mulVec_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ)
    (hx : ∀ j, |x j| ≤ 1) (i : Fin m) : |(M *ᵥ x) i| ≤ normInf M := by
  refine le_trans ?_ (row_le_normInf M i)
  simp only [Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hx j)

theorem abs_le_one_of_cube {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ cube d) (j : Fin d) : |x j| ≤ 1 := by
  have h0 := hx.1 j; have h1 := hx.2 j
  simp only [Pi.zero_apply, Pi.one_apply] at h0 h1
  rw [abs_le]; constructor <;> linarith

theorem abs_sub_le_one_of_cube {d : ℕ} {x y : Fin d → ℝ} (hx : x ∈ cube d) (hy : y ∈ cube d)
    (j : Fin d) : |(x - y) j| ≤ 1 := by
  have h0 := hx.1 j; have h1 := hx.2 j; have h2 := hy.1 j; have h3 := hy.2 j
  simp only [Pi.zero_apply, Pi.one_apply] at h0 h1 h2 h3
  simp only [Pi.sub_apply]; rw [abs_le]; constructor <;> linarith

theorem cube_mem_iff {d : ℕ} (x : Fin d → ℝ) : x ∈ cube d ↔ ∀ j, 0 ≤ x j ∧ x j ≤ 1 := by
  simp only [cube, Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply]
  exact ⟨fun h j => ⟨h.1 j, h.2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩

theorem cube_convex {d : ℕ} : Convex ℝ (cube d) := convex_Icc _ _

end CoupledMinMaxHardness.JC


set_option autoImplicit false

open scoped Matrix

namespace CoupledMinMaxHardness.JC

open CoupledMinMaxHardness.EX

theorem gradCLM_apply {d : ℕ} (u0 v0 : Fin d → ℝ) (w : (Fin d → ℝ) × (Fin d → ℝ)) :
    gradCLM u0 v0 w = dot u0 w.1 + dot v0 w.2 := by
  simp [gradCLM, dot]

/-- The payoff of Section E.1. -/
def fE {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ) (x y : Fin d → ℝ) : ℝ :=
  dot (x - y) (D *ᵥ x + c)

def gxE {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ) (x y : Fin d → ℝ) : Fin d → ℝ :=
  D *ᵥ x + c + Dᵀ *ᵥ (x - y)

def gyE {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  -(D *ᵥ x + c)

/-- Exact midpoint identity for the quadratic `fE`. -/
theorem fE_sub {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ) (x y x' y' : Fin d → ℝ) :
    fE D c x y - fE D c x' y' =
      dot (gxE D c ((1/2 : ℝ) • (x + x')) ((1/2 : ℝ) • (y + y'))) (x - x') +
      dot (gyE D c ((1/2 : ℝ) • (x + x'))) (y - y') := by
  unfold fE gxE gyE
  rw [dot_add_left _ (Dᵀ *ᵥ _), dot_transpose]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub]
  simp only [dot, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem gxE_abs_le {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ)
    (hc : ∀ i, c i ∈ Set.Icc (-1 : ℝ) 1) (h1 : norm1 D ≤ 1) (hinf : normInf D ≤ 1)
    {x y : Fin d → ℝ} (hx : x ∈ cube d) (hy : y ∈ cube d) (i : Fin d) :
    |gxE D c x y i| ≤ 3 := by
  unfold gxE
  simp only [Pi.add_apply]
  have a1 := abs_mulVec_le D x (abs_le_one_of_cube hx) i
  have a2 : |c i| ≤ 1 := abs_le.2 ⟨(hc i).1, (hc i).2⟩
  have a3 := abs_mulVec_le Dᵀ (x - y) (abs_sub_le_one_of_cube hx hy) i
  rw [normInf_transpose] at a3
  calc |(D *ᵥ x) i + c i + (Dᵀ *ᵥ (x - y)) i|
      ≤ |(D *ᵥ x) i| + |c i| + |(Dᵀ *ᵥ (x - y)) i| := abs_add_three _ _ _
    _ ≤ 3 := by linarith

theorem gyE_abs_le {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ)
    (hc : ∀ i, c i ∈ Set.Icc (-1 : ℝ) 1) (hinf : normInf D ≤ 1)
    {x : Fin d → ℝ} (hx : x ∈ cube d) (i : Fin d) :
    |gyE D c x i| ≤ 2 := by
  unfold gyE
  simp only [Pi.neg_apply, Pi.add_apply, abs_neg]
  have a1 := abs_mulVec_le D x (abs_le_one_of_cube hx) i
  have a2 : |c i| ≤ 1 := abs_le.2 ⟨(hc i).1, (hc i).2⟩
  calc |(D *ᵥ x) i + c i| ≤ |(D *ᵥ x) i| + |c i| := abs_add_le _ _
    _ ≤ 2 := by linarith

theorem infNorm_le_of {d : ℕ} (v : Fin d → ℝ) (r : ℝ) (hr : 0 ≤ r) (h : ∀ i, |v i| ≤ r) :
    infNorm v ≤ r := by
  unfold infNorm
  exact (pi_norm_le_iff_of_nonneg hr).2 fun i => by rw [Real.norm_eq_abs]; exact h i

theorem grad_nrm2_le {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ)
    (hc : ∀ i, c i ∈ Set.Icc (-1 : ℝ) 1) (h1 : norm1 D ≤ 1) (hinf : normInf D ≤ 1)
    {x y : Fin d → ℝ} (hx : x ∈ cube d) (hy : y ∈ cube d) :
    nrm2 (gxE D c x y) (gyE D c x) ≤ 5 * Real.sqrt d := by
  have hs : ∑ i, gxE D c x y i ^ 2 + ∑ i, gyE D c x i ^ 2 ≤ 25 * d := by
    have e1 : ∑ i, gxE D c x y i ^ 2 ≤ ∑ _i : Fin d, (9 : ℝ) := Finset.sum_le_sum fun i _ => by
      have := gxE_abs_le D c hc h1 hinf hx hy i
      have h0 := abs_nonneg (gxE D c x y i)
      rw [← sq_abs]; nlinarith
    have e2 : ∑ i, gyE D c x i ^ 2 ≤ ∑ _i : Fin d, (4 : ℝ) := Finset.sum_le_sum fun i _ => by
      have := gyE_abs_le D c hc hinf hx i
      have h0 := abs_nonneg (gyE D c x i)
      rw [← sq_abs]; nlinarith
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e1 e2
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  unfold nrm2
  calc Real.sqrt (∑ i, gxE D c x y i ^ 2 + ∑ i, gyE D c x i ^ 2) ≤ Real.sqrt (25 * d) :=
        Real.sqrt_le_sqrt hs
    _ = 5 * Real.sqrt d := by
        rw [Real.sqrt_mul (by norm_num), show (25 : ℝ) = 5 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]

theorem mid_mem_cube {d : ℕ} {x x' : Fin d → ℝ} (hx : x ∈ cube d) (hx' : x' ∈ cube d) :
    (1/2 : ℝ) • (x + x') ∈ cube d := by
  have := cube_convex hx hx' (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num)
  convert this using 1
  rw [smul_add]

theorem fE_lipschitz {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ)
    (hc : ∀ i, c i ∈ Set.Icc (-1 : ℝ) 1) (h1 : norm1 D ≤ 1) (hinf : normInf D ≤ 1)
    {x y x' y' : Fin d → ℝ} (hx : x ∈ cube d) (hy : y ∈ cube d) (hx' : x' ∈ cube d)
    (hy' : y' ∈ cube d) :
    |fE D c x y - fE D c x' y'| ≤ 5 * Real.sqrt d * nrm2 (x - x') (y - y') := by
  rw [fE_sub]
  refine (abs_cs2 _ _ _ _).trans ?_
  exact mul_le_mul_of_nonneg_right
    (grad_nrm2_le D c hc h1 hinf (mid_mem_cube hx hx') (mid_mem_cube hy hy')) (nrm2_nonneg _ _)

theorem fE_smooth {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ)
    (h1 : norm1 D ≤ 1) (hinf : normInf D ≤ 1) (x y x' y' : Fin d → ℝ) :
    nrm2 (gxE D c x y - gxE D c x' y') (gyE D c x - gyE D c x') ≤
      7 * nrm2 (x - x') (y - y') := by
  set u := x - x'
  set v := y - y'
  have hgx : gxE D c x y - gxE D c x' y' = D *ᵥ u + Dᵀ *ᵥ (u - v) := by
    simp only [gxE, u, v, Matrix.mulVec_sub]; abel
  have hgy : gyE D c x - gyE D c x' = -(D *ᵥ u) := by
    simp only [gyE, u, Matrix.mulVec_sub]; abel
  rw [hgx, hgy]
  have hDu := sum_sq_mulVec_le_of D h1 hinf u
  have hDt := sum_sq_mulVec_le_of Dᵀ (by rw [norm1_transpose]; exact hinf)
    (by rw [normInf_transpose]; exact h1) (u - v)
  have k1 : ∑ i, (D *ᵥ u + Dᵀ *ᵥ (u - v)) i ^ 2 ≤
      ∑ i, (2 * (D *ᵥ u) i ^ 2 + 2 * (Dᵀ *ᵥ (u - v)) i ^ 2) :=
    Finset.sum_le_sum fun i _ => by
      simp only [Pi.add_apply]; nlinarith [sq_nonneg ((D *ᵥ u) i - (Dᵀ *ᵥ (u - v)) i)]
  have k2 : ∑ i, (u - v) i ^ 2 ≤ ∑ i, (2 * u i ^ 2 + 2 * v i ^ 2) :=
    Finset.sum_le_sum fun i _ => by
      simp only [Pi.sub_apply]; nlinarith [sq_nonneg (u i + v i)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at k1 k2
  have k3 : ∑ i, (-(D *ᵥ u)) i ^ 2 = ∑ i, (D *ᵥ u) i ^ 2 := by simp
  have hS : ∑ i, (D *ᵥ u + Dᵀ *ᵥ (u - v)) i ^ 2 + ∑ i, (-(D *ᵥ u)) i ^ 2 ≤
      7 ^ 2 * (∑ i, u i ^ 2 + ∑ i, v i ^ 2) := by
    have := sumsq_nonneg u; have := sumsq_nonneg v
    rw [k3]; nlinarith
  unfold nrm2
  calc Real.sqrt (∑ i, (D *ᵥ u + Dᵀ *ᵥ (u - v)) i ^ 2 + ∑ i, (-(D *ᵥ u)) i ^ 2)
      ≤ Real.sqrt (7 ^ 2 * (∑ i, u i ^ 2 + ∑ i, v i ^ 2)) := Real.sqrt_le_sqrt hS
    _ = 7 * Real.sqrt (∑ i, u i ^ 2 + ∑ i, v i ^ 2) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

theorem fE_hasFDerivAt {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ)
    (p : (Fin d → ℝ) × (Fin d → ℝ)) :
    HasFDerivAt (fun q : (Fin d → ℝ) × (Fin d → ℝ) => fE D c q.1 q.2)
      (gradCLM (gxE D c p.1 p.2) (gyE D c p.1)) p := by
  have hc1 : ∀ j : Fin d, HasFDerivAt (fun q : (Fin d → ℝ) × (Fin d → ℝ) => q.1 j)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).comp
        (ContinuousLinearMap.fst ℝ _ _)) p := fun j =>
    by
      have h := (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin d => ℝ) j p.1).comp p
        (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
      exact h
  have hc2 : ∀ j : Fin d, HasFDerivAt (fun q : (Fin d → ℝ) × (Fin d → ℝ) => q.2 j)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).comp
        (ContinuousLinearMap.snd ℝ _ _)) p := fun j =>
    by
      have h := (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin d => ℝ) j p.2).comp p
        (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
      exact h
  have hA : ∀ i : Fin d, HasFDerivAt
      (fun q : (Fin d → ℝ) × (Fin d → ℝ) => (∑ j, D i j * q.1 j) + c i)
      (∑ j, D i j • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).comp
        (ContinuousLinearMap.fst ℝ _ _)) p := fun i =>
    (HasFDerivAt.fun_sum fun j _ => (hc1 j).const_mul (D i j)).add_const (c i)
  have hB : ∀ i : Fin d, HasFDerivAt
      (fun q : (Fin d → ℝ) × (Fin d → ℝ) => q.1 i - q.2 i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp
        (ContinuousLinearMap.fst ℝ _ _) -
       (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp
        (ContinuousLinearMap.snd ℝ _ _)) p := fun i => (hc1 i).sub (hc2 i)
  have hF := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (hB i).fun_mul (hA i)
  have hfun : (fun q : (Fin d → ℝ) × (Fin d → ℝ) => fE D c q.1 q.2) =
      (fun q => ∑ i ∈ Finset.univ, (q.1 i - q.2 i) * ((∑ j, D i j * q.1 j) + c i)) := by
    funext q; simp [fE, dot, Matrix.mulVec, dotProduct]
  rw [hfun]
  refine hF.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun w => ?_
  rw [gradCLM_apply]
  unfold gxE gyE
  rw [dot_add_left _ (Dᵀ *ᵥ _), dot_transpose]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  simp only [dot, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem fE_promise {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ)
    (hc : ∀ i, c i ∈ Set.Icc (-1 : ℝ) 1) (h1 : norm1 D ≤ 1) (hinf : normInf D ≤ 1) :
    ({ f := fun x y => fE D c x y
       gx := fun x y => gxE D c x y
       gy := fun x _ => gyE D c x } : MMFun d).Promise (5 * Real.sqrt d) 7 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy x' hx' y' hy'
    exact fE_lipschitz D c hc h1 hinf hx hy hx' hy'
  · intro x _ y _ x' _ y' _
    exact fE_smooth D c h1 hinf x y x' y'
  · intro p _
    exact (fE_hasFDerivAt D c p).hasFDerivWithinAt

end CoupledMinMaxHardness.JC


open scoped Matrix
open CoupledMinMaxHardness

theorem solution {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ)
    (hD : ∀ i j, D i j ∈ Set.Icc (-1 : ℝ) 1) (hc : ∀ i, c i ∈ Set.Icc (-1 : ℝ) 1)
    (h1 : norm1 D ≤ 1) (hinf : normInf D ≤ 1) :
    ({ f := fun x y => dot (x - y) (D *ᵥ x + c)
       gx := fun x y => D *ᵥ x + c + Dᵀ *ᵥ (x - y)
       gy := fun x _ => -(D *ᵥ x + c) } : MMFun d).Promise (5 * Real.sqrt d) 7 :=
  JC.fE_promise D c hc h1 hinf
