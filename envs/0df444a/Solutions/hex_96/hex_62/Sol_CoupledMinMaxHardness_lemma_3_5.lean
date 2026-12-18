-- Prove2me | solution 1 for CoupledMinMaxHardness.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:56:06.33296+00:00
-- url     : https://prove2.me/submissions/d6f0e83a-af60-4dd0-a355-6398520785b2

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
import Definitions.hex_b5.hex_b1.Def_CoupledMinMaxHardness_MatrixNorm
import Definitions.hex_11.hex_06.Def_CoupledMinMaxHardness_MinMax
import Definitions.hex_17.hex_34.Def_CoupledMinMaxHardness_GDA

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

theorem gradCLM_apply' {d : ℕ} (u0 v0 : Fin d → ℝ) (w : (Fin d → ℝ) × (Fin d → ℝ)) :
    gradCLM u0 v0 w = dot u0 w.1 + dot v0 w.2 := by
  simp [gradCLM, dot]

theorem nrm2_smul {d : ℕ} (t : ℝ) (a b : Fin d → ℝ) : nrm2 (t • a) (t • b) = |t| * nrm2 a b := by
  unfold nrm2
  have : ∑ i, (t • a) i ^ 2 + ∑ i, (t • b) i ^ 2 = t ^ 2 * (∑ i, a i ^ 2 + ∑ i, b i ^ 2) := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]; ring
  rw [this, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]

theorem cube_prod_convex {d : ℕ} : Convex ℝ (cube d ×ˢ cube d) := cube_convex.prod cube_convex

/-- Descent lemma on `[0,1]^{2d}`: an `L`-smooth `f` whose gradient field is `(gx, gy)` is
within `L/2 ∥q - p∥²` of its first-order Taylor expansion. -/
theorem descent {d : ℕ} (M : MMFun d) (L : ℝ) (hS : M.SmoothOn L) (hG : M.GradientOn)
    (p q : (Fin d → ℝ) × (Fin d → ℝ)) (hp : p ∈ cube d ×ˢ cube d) (hq : q ∈ cube d ×ˢ cube d) :
    |M.f q.1 q.2 - M.f p.1 p.2 -
        (dot (M.gx p.1 p.2) (q.1 - p.1) + dot (M.gy p.1 p.2) (q.2 - p.2))| ≤
      L / 2 * nrm2 (q.1 - p.1) (q.2 - p.2) ^ 2 := by
  set γ : ℝ → (Fin d → ℝ) × (Fin d → ℝ) := fun t => p + t • (q - p) with hγ
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ cube d ×ˢ cube d := fun t ht =>
    cube_prod_convex.add_smul_sub_mem hp hq ht
  set φ : ℝ → ℝ := fun t => M.f (γ t).1 (γ t).2 with hφdef
  set g : ℝ → ℝ := fun t => dot (M.gx (γ t).1 (γ t).2) (q.1 - p.1) +
    dot (M.gy (γ t).1 (γ t).2) (q.2 - p.2) with hgdef
  have hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt φ (g t) (Set.Icc 0 1) t := by
    intro t ht
    have hγ' : HasDerivWithinAt γ (q - p) (Set.Icc 0 1) t := by
      have := ((hasDerivAt_id t).smul_const (q - p)).const_add p
      simp only [id, one_smul] at this
      exact this.hasDerivWithinAt
    have h := (hG (γ t) (hmem t ht)).comp_hasDerivWithinAt t hγ' (fun s hs => hmem s hs)
    have e : g t = gradCLM (M.gx (γ t).1 (γ t).2) (M.gy (γ t).1 (γ t).2) (q - p) := by
      rw [gradCLM_apply']; rfl
    rw [e]; exact h
  set N := nrm2 (q.1 - p.1) (q.2 - p.2) ^ 2 with hN
  have hgt : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t - g 0| ≤ L * t * N := by
    intro t ht
    have h0 : γ 0 = p := by simp [γ]
    have hγt1 : (γ t).1 - p.1 = t • (q.1 - p.1) := by simp [γ]
    have hγt2 : (γ t).2 - p.2 = t • (q.2 - p.2) := by simp [γ]
    have hm := hmem t ht
    have hsm := hS (γ t).1 hm.1 (γ t).2 hm.2 p.1 hp.1 p.2 hp.2
    rw [hγt1, hγt2, nrm2_smul, abs_of_nonneg ht.1] at hsm
    have : g t - g 0 = dot (M.gx (γ t).1 (γ t).2 - M.gx p.1 p.2) (q.1 - p.1) +
        dot (M.gy (γ t).1 (γ t).2 - M.gy p.1 p.2) (q.2 - p.2) := by
      simp only [hgdef, h0, dot_sub_left]; ring
    rw [this]
    refine (abs_cs2 _ _ _ _).trans ?_
    have hn := nrm2_nonneg (q.1 - p.1) (q.2 - p.2)
    calc _ ≤ L * (t * nrm2 (q.1 - p.1) (q.2 - p.2)) * nrm2 (q.1 - p.1) (q.2 - p.2) :=
          mul_le_mul_of_nonneg_right hsm hn
      _ = L * t * N := by rw [hN]; ring
  have hint : interior (Set.Icc (0 : ℝ) 1) = Set.Ioo 0 1 := interior_Icc
  have hcont : ContinuousOn φ (Set.Icc 0 1) := fun t ht => (hφ t ht).continuousWithinAt
  -- upper and lower monotone comparisons
  have m1 : MonotoneOn (fun t => φ t - t * g 0 + L / 2 * t ^ 2 * N) (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (f' := fun t => g t - g 0 + L * t * N) ?_ ?_ ?_
    · exact (hcont.sub (by fun_prop)).add (by fun_prop)
    · intro t ht
      rw [hint] at ht ⊢
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
      have h1 := ((hφ t ht').mono Set.Ioo_subset_Icc_self)
      have h2 : HasDerivWithinAt (fun s : ℝ => s * g 0) (g 0) (Set.Ioo 0 1) t := by
        simpa using (hasDerivWithinAt_id t (Set.Ioo 0 1)).mul_const (g 0)
      have h3 : HasDerivWithinAt (fun s : ℝ => L / 2 * s ^ 2 * N) (L * t * N) (Set.Ioo 0 1) t := by
        have := ((hasDerivWithinAt_pow 2 t (s := Set.Ioo 0 1)).const_mul (L / 2)).mul_const N
        exact this.congr_deriv (by norm_num; left; ring)
      exact (h1.sub h2).add h3
    · intro t ht
      rw [hint] at ht
      have := hgt t (Set.Ioo_subset_Icc_self ht)
      have := neg_abs_le (g t - g 0)
      linarith
  have m2 : MonotoneOn (fun t => -φ t + t * g 0 + L / 2 * t ^ 2 * N) (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (f' := fun t => -g t + g 0 + L * t * N) ?_ ?_ ?_
    · exact (hcont.neg.add (by fun_prop)).add (by fun_prop)
    · intro t ht
      rw [hint] at ht ⊢
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
      have h1 := ((hφ t ht').mono Set.Ioo_subset_Icc_self)
      have h2 : HasDerivWithinAt (fun s : ℝ => s * g 0) (g 0) (Set.Ioo 0 1) t := by
        simpa using (hasDerivWithinAt_id t (Set.Ioo 0 1)).mul_const (g 0)
      have h3 : HasDerivWithinAt (fun s : ℝ => L / 2 * s ^ 2 * N) (L * t * N) (Set.Ioo 0 1) t := by
        have := ((hasDerivWithinAt_pow 2 t (s := Set.Ioo 0 1)).const_mul (L / 2)).mul_const N
        exact this.congr_deriv (by norm_num; left; ring)
      exact (h1.neg.add h2).add h3
    · intro t ht
      rw [hint] at ht
      have := hgt t (Set.Ioo_subset_Icc_self ht)
      have := le_abs_self (g t - g 0)
      linarith
  have i0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  have a1 := m1 i0 i1 zero_le_one
  have a2 := m2 i0 i1 zero_le_one
  have hφ0 : φ 0 = M.f p.1 p.2 := by simp [φ, γ]
  have hφ1 : φ 1 = M.f q.1 q.2 := by simp [φ, γ]
  have hg0 : g 0 = dot (M.gx p.1 p.2) (q.1 - p.1) + dot (M.gy p.1 p.2) (q.2 - p.2) := by
    simp [g, γ]
  simp only at a1 a2
  rw [hφ0, hφ1, hg0] at a1 a2
  rw [abs_le]; constructor <;> nlinarith

/-- `x`-only form: `f(x', y) ≥ f(x, y) + ∇ₓf(x,y)ᵀ(x' − x) − L/2 ∥x' − x∥²`. -/
theorem descent_x {d : ℕ} (M : MMFun d) (L : ℝ) (hS : M.SmoothOn L) (hG : M.GradientOn)
    {x x' y : Fin d → ℝ} (hx : x ∈ cube d) (hx' : x' ∈ cube d) (hy : y ∈ cube d) :
    M.f x y ≤ M.f x' y - dot (M.gx x y) (x' - x) + L / 2 * nrm (x' - x) ^ 2 := by
  have h := descent M L hS hG (x, y) (x', y) ⟨hx, hy⟩ ⟨hx', hy⟩
  simp only [sub_self] at h
  have e1 : dot (M.gy x y) 0 = 0 := by simp [dot]
  have e2 : nrm2 (x' - x) 0 = nrm (x' - x) := nrm2_zero_right _
  rw [e1, e2, add_zero] at h
  have := neg_abs_le (M.f x' y - M.f x y - dot (M.gx x y) (x' - x))
  linarith

/-- `y`-only form: `f(x, y') ≤ f(x, y) + ∇_y f(x,y)ᵀ(y' − y) + L/2 ∥y' − y∥²`. -/
theorem descent_y {d : ℕ} (M : MMFun d) (L : ℝ) (hS : M.SmoothOn L) (hG : M.GradientOn)
    {x y y' : Fin d → ℝ} (hx : x ∈ cube d) (hy : y ∈ cube d) (hy' : y' ∈ cube d) :
    M.f x y' ≤ M.f x y + dot (M.gy x y) (y' - y) + L / 2 * nrm (y' - y) ^ 2 := by
  have h := descent M L hS hG (x, y) (x, y') ⟨hx, hy⟩ ⟨hx, hy'⟩
  simp only [sub_self] at h
  have e1 : dot (M.gx x y) 0 = 0 := by simp [dot]
  have e2 : nrm2 0 (y' - y) = nrm (y' - y) := by simp [nrm2, nrm]
  rw [e1, e2, zero_add] at h
  have := le_abs_self (M.f x y' - M.f x y - dot (M.gy x y) (y' - y))
  linarith

end CoupledMinMaxHardness.JC


set_option autoImplicit false

open scoped Matrix

namespace CoupledMinMaxHardness.JC

theorem proj_cases {d : ℕ} (S : Set (Fin d → ℝ)) (v : Fin d → ℝ) :
    IsProj S v (proj S v) ∨ proj S v = v := by
  unfold proj
  split_ifs with h
  · exact Or.inl h.choose_spec
  · exact Or.inr rfl

theorem sum_sq_update {d : ℕ} (v p : Fin d → ℝ) (i : Fin d) (r : ℝ) :
    ∑ j, (v - Function.update p i r) j ^ 2 = ∑ j, (v - p) j ^ 2 + ((v i - r) ^ 2 - (v i - p i) ^ 2) := by
  have : ∀ j, (v - Function.update p i r) j ^ 2 =
      (v - p) j ^ 2 + if j = i then ((v i - r) ^ 2 - (v i - p i) ^ 2) else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem nrm_le_iff {d : ℕ} (a b : Fin d → ℝ) : nrm a ≤ nrm b ↔ ∑ j, a j ^ 2 ≤ ∑ j, b j ^ 2 :=
  Real.sqrt_le_sqrt_iff (sumsq_nonneg b)

/-- The variational inequality of a Euclidean projection onto a product of intervals, in one
coordinate: `(vᵢ − pᵢ)(s − pᵢ) ≤ 0` for every `s` in the `i`-th interval. -/
theorem isProj_coord {d : ℕ} {I : Fin d → Set ℝ} (hI : ∀ j, (I j).OrdConnected)
    {S : Set (Fin d → ℝ)} (hS : S = Set.pi Set.univ I) {v p : Fin d → ℝ} (hp : IsProj S v p)
    (i : Fin d) {s : ℝ} (hs : s ∈ I i) : (v i - p i) * (s - p i) ≤ 0 := by
  have hpS : p ∈ Set.pi Set.univ I := hS ▸ hp.1
  have hpi : p i ∈ I i := hpS i (Set.mem_univ _)
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 → 2 * t * ((v i - p i) * (s - p i)) ≤ t ^ 2 * (s - p i) ^ 2 := by
    intro t ht0 ht1
    have hr : p i + t * (s - p i) ∈ I i := by
      apply (hI i).uIcc_subset hpi hs
      rw [Set.mem_uIcc]
      rcases le_total (p i) s with h | h
      · left; constructor <;> nlinarith
      · right; constructor <;> nlinarith
    have hmem : Function.update p i (p i + t * (s - p i)) ∈ S := by
      rw [hS]; intro j _
      by_cases hj : j = i
      · subst hj; simpa using hr
      · rw [Function.update_of_ne hj]; exact hpS j (Set.mem_univ _)
    have h := hp.2 _ hmem
    rw [nrm_le_iff, sum_sq_update] at h
    have : (v i - p i) ^ 2 ≤ (v i - (p i + t * (s - p i))) ^ 2 := by linarith
    nlinarith
  by_contra hcon
  push_neg at hcon
  set w := (v i - p i) * (s - p i) with hw
  set e2 := (s - p i) ^ 2 with he2
  have he2n : 0 ≤ e2 := sq_nonneg _
  set t := w / (w + e2) with ht
  have hden : 0 < w + e2 := by linarith
  have ht0 : 0 < t := div_pos hcon hden
  have ht1 : t ≤ 1 := (div_le_one hden).2 (by linarith)
  have htw : t * (w + e2) = w := by rw [ht]; field_simp
  have := key t ht0 ht1
  -- 2 t w ≤ t² e2 ⇒ 2 w ≤ t e2, and t e2 = w − t w < w
  have h2 : 2 * w ≤ t * e2 := by nlinarith
  nlinarith

theorem abs_coord_le_nrm2 {d : ℕ} (u v : Fin d → ℝ) (i : Fin d) : |u i| ≤ nrm2 u v := by
  unfold nrm2
  apply Real.abs_le_sqrt
  have h1 : u i ^ 2 ≤ ∑ j, u j ^ 2 :=
    Finset.single_le_sum (f := fun j => u j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have := sumsq_nonneg v
  linarith

theorem abs_coord_le_nrm2' {d : ℕ} (u v : Fin d → ℝ) (i : Fin d) : |v i| ≤ nrm2 u v := by
  unfold nrm2
  apply Real.abs_le_sqrt
  have h1 : v i ^ 2 ≤ ∑ j, v j ^ 2 :=
    Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have := sumsq_nonneg u
  linarith

theorem abs_coord_le_infNorm {d : ℕ} (u : Fin d → ℝ) (i : Fin d) : |u i| ≤ infNorm u := by
  unfold infNorm; rw [← Real.norm_eq_abs]; exact norm_le_pi_norm u i

theorem dot_single {d : ℕ} (g w : Fin d → ℝ) (i : Fin d) (hw : ∀ j, j ≠ i → w j = 0) :
    dot g w = g i * w i := by
  unfold dot
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [hw j hj, mul_zero]) (by simp)]

theorem nrm_sq_le {d : ℕ} (u : Fin d → ℝ) (δ : ℝ) (h : nrm u ≤ δ) : nrm u ^ 2 ≤ δ ^ 2 :=
  pow_le_pow_left₀ (nrm_nonneg' u) h 2

/-- An `L`-smooth function on a nonempty cube of positive dimension has `L ≥ 0`. -/
theorem smooth_nonneg {d : ℕ} (M : MMFun d) (L : ℝ) (hS : M.SmoothOn L) (i : Fin d) : 0 ≤ L := by
  have h0 : (0 : Fin d → ℝ) ∈ cube d := by rw [cube_mem_iff]; intro j; simp
  have h1 : (Pi.single i 1 : Fin d → ℝ) ∈ cube d := by
    rw [cube_mem_iff]; intro j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have h := hS (Pi.single i 1) h1 0 h0 0 h0 0 h0
  have hpos : 0 < nrm2 (Pi.single i 1 - 0 : Fin d → ℝ) (0 - 0) := by
    unfold nrm2
    apply Real.sqrt_pos.2
    have : (1 : ℝ) ≤ ∑ j, (Pi.single i 1 - 0 : Fin d → ℝ) j ^ 2 := by
      have := Finset.single_le_sum (f := fun j => (Pi.single i 1 - 0 : Fin d → ℝ) j ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      simpa using this
    have := sumsq_nonneg (0 - 0 : Fin d → ℝ)
    linarith
  have := nrm2_nonneg (M.gx (Pi.single i 1) 0 - M.gx 0 0) (M.gy (Pi.single i 1) 0 - M.gy 0 0)
  by_contra hL; push_neg at hL
  nlinarith

/-- One-coordinate core of Lemma 3.5 for the minimizing player. -/
theorem l35_x {d : ℕ} (M : MMFun d) (L : ℝ) (hS : M.SmoothOn L) (hG : M.GradientOn)
    (g1 : List (BPiece d)) (ν α δ Ginf : ℝ) (hGinf : M.GradInfBound Ginf)
    (I1 : Fin d → ℝ → Set ℝ) (hI1 : ∀ j t, (I1 j t).OrdConnected)
    (hK1 : ∀ y ∈ cube d, K1 g1 ν y = Set.pi Set.univ (fun j => I1 j (y j)))
    (x y : Fin d → ℝ) (hx : x ∈ K1 g1 ν y) (hy : y ∈ cube d)
    (hres : ∀ i, |x i - proj (K1 g1 ν y) (x - M.gx x y) i| ≤ α)
    (i : Fin d) (x' : Fin d → ℝ) (hx' : x' ∈ K1 g1 ν y) (hxi : ∀ j, j ≠ i → x' j = x j)
    (hδ : nrm (x' - x) ≤ δ) :
    M.f x y ≤ M.f x' y + α * (1 + Ginf) + L / 2 * δ ^ 2 := by
  have hxc : x ∈ cube d := hx.1
  have hx'c : x' ∈ cube d := hx'.1
  have hL := smooth_nonneg M L hS i
  have hdesc := descent_x M L hS hG hxc hx'c hy
  have hdot : dot (M.gx x y) (x' - x) = M.gx x y i * (x' i - x i) :=
    dot_single _ _ i (fun j hj => by simp [hxi j hj])
  set a := M.gx x y i
  have ha : |a| ≤ Ginf := by
    have := abs_coord_le_infNorm (M.gx x y) i
    exact this.trans (hGinf x hxc y hy).1
  have hxi01 := (cube_mem_iff x).1 hxc i
  have hx'i01 := (cube_mem_iff x').1 hx'c i
  have hcoord : a * (x i - x' i) ≤ α * (1 + Ginf) := by
    set P := proj (K1 g1 ν y) (x - M.gx x y)
    have hr := hres i
    have hG0 : 0 ≤ Ginf := (abs_nonneg a).trans ha
    rcases proj_cases (K1 g1 ν y) (x - M.gx x y) with hP | hP
    · have hPc : P ∈ cube d := hP.1.1
      have hPi := (cube_mem_iff P).1 hPc i
      have hs : x' i ∈ I1 i (y i) := by
        have := hK1 y hy ▸ hx'; exact this i (Set.mem_univ _)
      have hvi := isProj_coord (I := fun j => I1 j (y j)) (fun j => hI1 j (y j)) (hK1 y hy) hP i hs
      simp only [Pi.sub_apply] at hvi
      -- (x_i − a − P_i)(s − P_i) ≤ 0
      set r := x i - P i
      have e1 : a * r ≤ Ginf * α := by
        have := le_abs_self (a * r); rw [abs_mul] at this
        have := mul_le_mul ha hr (abs_nonneg _) hG0; linarith
      have e2 : -(r * (x' i - P i)) ≤ α := by
        have := neg_abs_le (r * (x' i - P i)); rw [abs_mul] at this
        have hb : |x' i - P i| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
        have := mul_le_mul hr hb (abs_nonneg _) ((abs_nonneg _).trans hr); linarith
      have e3 : r * (x' i - P i) ≤ a * (x' i - P i) := by
        have : (r - a) * (x' i - P i) ≤ 0 := by
          have : x i - a - P i = r - a := by simp only [r]; ring
          rw [← this]; exact hvi
        nlinarith
      have : a * (x i - x' i) = a * r - a * (x' i - P i) := by simp only [r]; ring
      nlinarith
    · have hai : |a| ≤ α := by
        have hPe : P = x - M.gx x y := hP
        have := hr; rw [hPe] at this; simpa [a] using this
      have hb : |x i - x' i| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have := le_abs_self (a * (x i - x' i)); rw [abs_mul] at this
      have := mul_le_mul hai hb (abs_nonneg _) ((abs_nonneg _).trans hai)
      have := mul_nonneg ((abs_nonneg a).trans hai) hG0
      nlinarith
  have hn := nrm_sq_le _ δ hδ
  nlinarith

/-- One-coordinate core of Lemma 3.5 for the maximizing player. -/
theorem l35_y {d : ℕ} (M : MMFun d) (L : ℝ) (hS : M.SmoothOn L) (hG : M.GradientOn)
    (g2 : List (BPiece d)) (ν α δ Ginf : ℝ) (hGinf : M.GradInfBound Ginf)
    (I2 : Fin d → ℝ → Set ℝ) (hI2 : ∀ j t, (I2 j t).OrdConnected)
    (hK2 : ∀ x ∈ cube d, K2 g2 ν x = Set.pi Set.univ (fun j => I2 j (x j)))
    (x y : Fin d → ℝ) (hx : x ∈ cube d) (hy : y ∈ K2 g2 ν x)
    (hres : ∀ i, |y i - proj (K2 g2 ν x) (y + M.gy x y) i| ≤ α)
    (i : Fin d) (y' : Fin d → ℝ) (hy' : y' ∈ K2 g2 ν x) (hyi : ∀ j, j ≠ i → y' j = y j)
    (hδ : nrm (y' - y) ≤ δ) :
    M.f x y ≥ M.f x y' - α * (1 + Ginf) - L / 2 * δ ^ 2 := by
  have hyc : y ∈ cube d := hy.1
  have hy'c : y' ∈ cube d := hy'.1
  have hL := smooth_nonneg M L hS i
  have hdesc := descent_y M L hS hG hx hyc hy'c
  have hdot : dot (M.gy x y) (y' - y) = M.gy x y i * (y' i - y i) :=
    dot_single _ _ i (fun j hj => by simp [hyi j hj])
  set b := M.gy x y i
  have hb : |b| ≤ Ginf := by
    have := abs_coord_le_infNorm (M.gy x y) i
    exact this.trans (hGinf x hx y hyc).2
  have hyi01 := (cube_mem_iff y).1 hyc i
  have hy'i01 := (cube_mem_iff y').1 hy'c i
  have hcoord : b * (y' i - y i) ≤ α * (1 + Ginf) := by
    set Q := proj (K2 g2 ν x) (y + M.gy x y)
    have hr := hres i
    have hG0 : 0 ≤ Ginf := (abs_nonneg b).trans hb
    rcases proj_cases (K2 g2 ν x) (y + M.gy x y) with hQ | hQ
    · have hQc : Q ∈ cube d := hQ.1.1
      have hQi := (cube_mem_iff Q).1 hQc i
      have hs : y' i ∈ I2 i (x i) := by
        have := hK2 x hx ▸ hy'; exact this i (Set.mem_univ _)
      have hvi := isProj_coord (I := fun j => I2 j (x j)) (fun j => hI2 j (x j)) (hK2 x hx) hQ i hs
      simp only [Pi.add_apply] at hvi
      set r := y i - Q i
      have e1 : -(b * r) ≤ Ginf * α := by
        have := neg_abs_le (b * r); rw [abs_mul] at this
        have := mul_le_mul hb hr (abs_nonneg _) hG0; linarith
      have e2 : -(r * (y' i - Q i)) ≤ α := by
        have := neg_abs_le (r * (y' i - Q i)); rw [abs_mul] at this
        have hb' : |y' i - Q i| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
        have := mul_le_mul hr hb' (abs_nonneg _) ((abs_nonneg _).trans hr); linarith
      have e3 : b * (y' i - Q i) ≤ -(r * (y' i - Q i)) := by
        have : (r + b) * (y' i - Q i) ≤ 0 := by
          have : y i + b - Q i = r + b := by simp only [r]; ring
          rw [← this]; exact hvi
        nlinarith
      have : b * (y' i - y i) = b * (y' i - Q i) - b * r := by simp only [r]; ring
      nlinarith
    · have hbi : |b| ≤ α := by
        have hQe : Q = y + M.gy x y := hQ
        have := hr; rw [hQe] at this; simpa [b] using this
      have hb' : |y' i - y i| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have := le_abs_self (b * (y' i - y i)); rw [abs_mul] at this
      have := mul_le_mul hbi hb' (abs_nonneg _) ((abs_nonneg _).trans hbi)
      have := mul_nonneg ((abs_nonneg b).trans hbi) hG0
      nlinarith
  have hn := nrm_sq_le _ δ hδ
  nlinarith

theorem lemma_3_5' {d : ℕ} (M : MMFun d) (G L : ℝ) (hM : M.Promise G L)
    (g1 g2 : List (BPiece d)) (_hg1 : ConstraintOK g1) (_hg2 : ConstraintOK g2)
    (ν α δ Ginf : ℝ) (hGinf : M.GradInfBound Ginf)
    (hprod1 : ∃ I1 : Fin d → ℝ → Set ℝ, (∀ j t, (I1 j t).OrdConnected) ∧
      ∀ y ∈ cube d, K1 g1 ν y = Set.pi Set.univ (fun j => I1 j (y j)))
    (hprod2 : ∃ I2 : Fin d → ℝ → Set ℝ, (∀ j t, (I2 j t).OrdConnected) ∧
      ∀ x ∈ cube d, K2 g2 ν x = Set.pi Set.univ (fun j => I2 j (x j)))
    (x y : Fin d → ℝ) (hx : x ∈ K1 g1 ν y) (hy : y ∈ K2 g2 ν x) :
    (gdaResidual M g1 g2 ν x y ≤ α →
      (∀ i : Fin d, ∀ x' ∈ K1 g1 ν y, (∀ j, j ≠ i → x' j = x j) → nrm (x' - x) ≤ δ →
        M.f x y ≤ M.f x' y + α * (1 + Ginf) + L / 2 * δ ^ 2) ∧
      (∀ i : Fin d, ∀ y' ∈ K2 g2 ν x, (∀ j, j ≠ i → y' j = y j) → nrm (y' - y) ≤ δ →
        M.f x y ≥ M.f x y' - α * (1 + Ginf) - L / 2 * δ ^ 2)) ∧
    (gdaResidualInf M g1 g2 ν x y ≤ α →
      (∀ i : Fin d, ∀ x' ∈ K1 g1 ν y, (∀ j, j ≠ i → x' j = x j) → nrm (x' - x) ≤ δ →
        M.f x y ≤ M.f x' y + α * (1 + Ginf) + L / 2 * δ ^ 2) ∧
      (∀ i : Fin d, ∀ y' ∈ K2 g2 ν x, (∀ j, j ≠ i → y' j = y j) → nrm (y' - y) ≤ δ →
        M.f x y ≥ M.f x y' - α * (1 + Ginf) - L / 2 * δ ^ 2)) := by
  obtain ⟨I1, hI1, hK1⟩ := hprod1
  obtain ⟨I2, hI2, hK2⟩ := hprod2
  have hS := hM.2.1
  have hG := hM.2.2
  have both : (∀ i, |x i - proj (K1 g1 ν y) (x - M.gx x y) i| ≤ α) →
      (∀ i, |y i - proj (K2 g2 ν x) (y + M.gy x y) i| ≤ α) →
      (∀ i : Fin d, ∀ x' ∈ K1 g1 ν y, (∀ j, j ≠ i → x' j = x j) → nrm (x' - x) ≤ δ →
        M.f x y ≤ M.f x' y + α * (1 + Ginf) + L / 2 * δ ^ 2) ∧
      (∀ i : Fin d, ∀ y' ∈ K2 g2 ν x, (∀ j, j ≠ i → y' j = y j) → nrm (y' - y) ≤ δ →
        M.f x y ≥ M.f x y' - α * (1 + Ginf) - L / 2 * δ ^ 2) := fun h1 h2 =>
    ⟨fun i x' hx' hxi hδ =>
      l35_x M L hS hG g1 ν α δ Ginf hGinf I1 hI1 hK1 x y hx hy.1 h1 i x' hx' hxi hδ,
     fun i y' hy' hyi hδ =>
      l35_y M L hS hG g2 ν α δ Ginf hGinf I2 hI2 hK2 x y hx.1 hy h2 i y' hy' hyi hδ⟩
  refine ⟨fun h => both ?_ ?_, fun h => both ?_ ?_⟩
  · intro i
    have := abs_coord_le_nrm2 (x - (gdaMap M g1 g2 ν x y).1) (y - (gdaMap M g1 g2 ν x y).2) i
    exact this.trans h
  · intro i
    have := abs_coord_le_nrm2' (x - (gdaMap M g1 g2 ν x y).1) (y - (gdaMap M g1 g2 ν x y).2) i
    exact this.trans h
  · intro i
    have := abs_coord_le_infNorm (x - (gdaMap M g1 g2 ν x y).1) i
    exact this.trans ((le_max_left _ _).trans h)
  · intro i
    have := abs_coord_le_infNorm (y - (gdaMap M g1 g2 ν x y).2) i
    exact this.trans ((le_max_right _ _).trans h)

end CoupledMinMaxHardness.JC

open CoupledMinMaxHardness

theorem solution {d : ℕ} (M : MMFun d) (G L : ℝ) (hM : M.Promise G L)
    (g1 g2 : List (BPiece d)) (hg1 : ConstraintOK g1) (hg2 : ConstraintOK g2)
    (ν α δ Ginf : ℝ) (hGinf : M.GradInfBound Ginf)
    (hprod1 : ∃ I1 : Fin d → ℝ → Set ℝ, (∀ j t, (I1 j t).OrdConnected) ∧
      ∀ y ∈ cube d, K1 g1 ν y = Set.pi Set.univ (fun j => I1 j (y j)))
    (hprod2 : ∃ I2 : Fin d → ℝ → Set ℝ, (∀ j t, (I2 j t).OrdConnected) ∧
      ∀ x ∈ cube d, K2 g2 ν x = Set.pi Set.univ (fun j => I2 j (x j)))
    (x y : Fin d → ℝ) (hx : x ∈ K1 g1 ν y) (hy : y ∈ K2 g2 ν x) :
    (gdaResidual M g1 g2 ν x y ≤ α →
      (∀ i : Fin d, ∀ x' ∈ K1 g1 ν y, (∀ j, j ≠ i → x' j = x j) → nrm (x' - x) ≤ δ →
        M.f x y ≤ M.f x' y + α * (1 + Ginf) + L / 2 * δ ^ 2) ∧
      (∀ i : Fin d, ∀ y' ∈ K2 g2 ν x, (∀ j, j ≠ i → y' j = y j) → nrm (y' - y) ≤ δ →
        M.f x y ≥ M.f x y' - α * (1 + Ginf) - L / 2 * δ ^ 2)) ∧
    (gdaResidualInf M g1 g2 ν x y ≤ α →
      (∀ i : Fin d, ∀ x' ∈ K1 g1 ν y, (∀ j, j ≠ i → x' j = x j) → nrm (x' - x) ≤ δ →
        M.f x y ≤ M.f x' y + α * (1 + Ginf) + L / 2 * δ ^ 2) ∧
      (∀ i : Fin d, ∀ y' ∈ K2 g2 ν x, (∀ j, j ≠ i → y' j = y j) → nrm (y' - y) ≤ δ →
        M.f x y ≥ M.f x y' - α * (1 + Ginf) - L / 2 * δ ^ 2)) :=
  JC.lemma_3_5' M G L hM g1 g2 hg1 hg2 ν α δ Ginf hGinf hprod1 hprod2 x y hx hy
