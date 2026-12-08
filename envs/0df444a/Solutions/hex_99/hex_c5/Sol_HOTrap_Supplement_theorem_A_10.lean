-- Prove2me | solution 1 for HOTrap.Supplement.theorem_A_10
-- status  : ACCEPTED   (prove)
-- author  : @Huanjian Zhou
-- created : 2026-12-08T13:41:01.066216+00:00
-- url     : https://prove2.me/submissions/a4bd456f-42e4-48f6-9350-a5f436b2cdcf

import Mathlib
import Definitions.hex_a0.hex_23.Def_HOTrap_HolderNear
import Definitions.hex_88.hex_9a.Def_HOTrap_taylorPoly
import Definitions.hex_6c.hex_3f.Def_HOTrap_taylorConst
import Definitions.hex_40.hex_db.Def_HOTrap_PolyLE
import Definitions.hex_aa.hex_be.Def_HOTrap_IsPolyMap
import Definitions.hex_42.hex_ad.Def_HOTrap_Supplement_hyperrectangle
import Theorems.hex_61.hex_f3.Thm_HOTrap_lemma_A_3

/-!
# Theorem A.10 (global minimization with a known term)

Zhou–Sugiyama–Suzuki, *Finding Stationary Points under Higher-Order Smoothness: Trapping Algorithms
and First-Order Lower Bounds*, arXiv:2610.02791, Theorem A.10.

The statement asks for coefficient functions that are real-analytic near the rectangle
(`ContDiffOn ℝ ⊤`, and `⊤ = ω` in `WithTop ℕ∞`), so a partition of unity with compact supports
cannot be used. The construction is a tensor product of a one-dimensional operator.

* The rectangle is cut into `m` blocks per axis; in the block coordinate `u ∈ [0, m]` the block
  `j` is `[j, j + 1]` and carries the `p + 1` nodes `ξ_{j,a} = j + (a + 1/2)/(p + 1)`.
* The one-dimensional coefficient function of the node `(j, a)` is `φ_{j,a} = θ_j λ_{j,a}`, where
  `λ_{j,a}` is the Lagrange basis polynomial of the block and `θ_j` is the normalized Gaussian
  `exp(−κ (u − j − 1/2)²) / ∑_{j'} exp(−κ (u − j' − 1/2)²)`. The weights are analytic, positive
  and sum to one, so `∑ P(ξ_{j,a}) φ_{j,a} = P` for every polynomial `P` of degree at most `p`.
* For the sharpness `κ = m (p + 1) (2 + m)^{2p+1}` a block whose midpoint is farther than `3/2`
  from `u` has weight at most `e^{−2κ}`, which gives the moment bound
  `∑ (1 + |ξ_{j,a} − u|)^{p+1} |φ_{j,a}(u)| ≤ K₁(p)` on `[0, m]`, uniformly in `m`.
* In `k` variables the coefficient function of a multi-index is the product of the coordinate
  ones. The operator reproduces polynomials of total degree at most `p`, in particular the Taylor
  polynomial of `f` at the evaluation point, and Lemma A.3 with the moment bound gives the error
  `a_{p,β} L h^{p+β} K₁^k`, `h` the diagonal of a block.
* The number of blocks is chosen with error at most `δ/8`; the noise contributes at most
  `τ Λ₀ ≤ δ/8`, and the minimization statement follows from the uniform error `δ/4`.
-/

namespace HOTrap.GlobalMin

open Set Metric HOTrap HOTrap.Supplement

variable {k : ℕ}

/-! ### The rectangle -/

/-- The point of `ℝ^k` with given coordinates. -/
noncomputable def pt (v : Fin k → ℝ) : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 v

theorem rect_closed (a b : Fin k → ℝ) : IsClosed (hyperrectangle a b) := by
  have h : hyperrectangle a b = ⋂ i : Fin k,
      ({y : EuclideanSpace ℝ (Fin k) | a i ≤ y i} ∩
        {y : EuclideanSpace ℝ (Fin k) | y i ≤ b i}) := by
    ext y
    constructor
    · intro hy
      exact mem_iInter.mpr fun i => hy i
    · intro hy i
      exact mem_iInter.mp hy i
  rw [h]
  exact isClosed_iInter fun i =>
    (isClosed_le continuous_const
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).continuous).inter
    (isClosed_le (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).continuous
      continuous_const)

theorem rect_convex (a b : Fin k → ℝ) : Convex ℝ (hyperrectangle a b) := by
  intro y hy z hz s t hs ht hst i
  have e : (s • y + t • z) i = s * y i + t * z i := by simp
  rw [e]
  obtain ⟨hy0, hy1⟩ := hy i
  obtain ⟨hz0, hz1⟩ := hz i
  constructor
  · calc a i = s * a i + t * a i := by rw [← add_mul, hst, one_mul]
      _ ≤ s * y i + t * z i := by gcongr
  · calc s * y i + t * z i ≤ s * b i + t * b i := by gcongr
      _ = b i := by rw [← add_mul, hst, one_mul]

/-- Two points of the rectangle are at distance at most the length of the diagonal. -/
theorem rect_norm_le {a b : Fin k → ℝ} {y z : EuclideanSpace ℝ (Fin k)}
    (hy : y ∈ hyperrectangle a b) (hz : z ∈ hyperrectangle a b) :
    ‖y - z‖ ≤ ‖pt b - pt a‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨hy0, hy1⟩ := hy i
  obtain ⟨hz0, hz1⟩ := hz i
  have e1 : (y - z) i = y i - z i := rfl
  have e2 : (pt b - pt a) i = b i - a i := rfl
  rw [e1, e2]
  have h1 : |y i - z i| ≤ |b i - a i| := by
    rw [abs_le, abs_of_nonneg (by linarith)]
    constructor <;> linarith
  exact sq_le_sq.mpr h1

theorem rect_bounded (a b : Fin k → ℝ) : Bornology.IsBounded (hyperrectangle a b) := by
  rw [Metric.isBounded_iff]
  exact ⟨‖pt b - pt a‖, fun y hy z hz => by
    rw [dist_eq_norm]
    exact rect_norm_le hy hz⟩

theorem rect_compact (a b : Fin k → ℝ) : IsCompact (hyperrectangle a b) :=
  Metric.isCompact_of_isClosed_isBounded (rect_closed a b) (rect_bounded a b)

theorem pt_mem_rect {a b v : Fin k → ℝ} (h : ∀ i, a i ≤ v i ∧ v i ≤ b i) :
    pt v ∈ hyperrectangle a b := fun i => h i

/-- The diagonal is at most the diameter. -/
theorem diag_le_diam {a b : Fin k → ℝ} (hab : ∀ i, a i ≤ b i) :
    ‖pt b - pt a‖ ≤ Metric.diam (hyperrectangle a b) := by
  rw [← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem (rect_bounded a b)
    (pt_mem_rect fun i => ⟨hab i, le_rfl⟩) (pt_mem_rect fun i => ⟨le_rfl, hab i⟩)

theorem diag_pos {a b : Fin k → ℝ} (hk : 1 ≤ k) (hab : ∀ i, a i < b i) :
    0 < ‖pt b - pt a‖ := by
  rw [norm_pos_iff]
  intro h
  have h1 : (pt b - pt a) ⟨0, hk⟩ = 0 := by rw [h]; rfl
  have h2 : (pt b - pt a) ⟨0, hk⟩ = b ⟨0, hk⟩ - a ⟨0, hk⟩ := rfl
  have h3 := hab ⟨0, hk⟩
  linarith

/-! ### The nearest block on the line -/

/-- Every `t ∈ [0, m]` is within `1/2` of the midpoint of one of the `m` unit intervals. -/
theorem exists_cell_1d {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ m) :
    ∃ j : Fin m, |t - (((j : ℕ) : ℝ) + 1 / 2)| ≤ 1 / 2 := by
  have hfl := Nat.floor_le h0
  have hfl' := Nat.lt_floor_add_one t
  by_cases h : ⌊t⌋₊ < m
  · refine ⟨⟨⌊t⌋₊, h⟩, ?_⟩
    rw [abs_le]
    constructor <;> linarith
  · have h2 : (m : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast not_lt.mp h
    have ht : t = m := le_antisymm h1 (h2.trans hfl)
    refine ⟨⟨m - 1, by omega⟩, ?_⟩
    have hc : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm, Nat.cast_one]
    show |t - (((m - 1 : ℕ) : ℝ) + 1 / 2)| ≤ 1 / 2
    rw [hc, ht, abs_le]
    constructor <;> linarith

end HOTrap.GlobalMin

namespace HOTrap.GlobalMin

open Polynomial

/-! ### One-dimensional blocks: nodes and Lagrange functions -/

/-- The local nodes of block `j`: the midpoints of the uniform subdivision of `[j, j + 1]`
into `p + 1` pieces. -/
noncomputable def xi (p j : ℕ) (a : Fin (p + 1)) : ℝ :=
  (j : ℝ) + (((a : ℕ) : ℝ) + 1 / 2) / ((p : ℝ) + 1)

theorem xi_sub (p j : ℕ) (a a' : Fin (p + 1)) :
    xi p j a - xi p j a' = (((a : ℕ) : ℝ) - ((a' : ℕ) : ℝ)) / ((p : ℝ) + 1) := by
  unfold xi
  ring

theorem xi_injective (p j : ℕ) : Function.Injective (xi p j) := by
  intro a a' h
  have hp : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have h1 : xi p j a - xi p j a' = 0 := sub_eq_zero.mpr h
  rw [xi_sub, div_eq_zero_iff] at h1
  rcases h1 with h1 | h1
  · have h2 : ((a : ℕ) : ℝ) = ((a' : ℕ) : ℝ) := sub_eq_zero.mp h1
    exact Fin.ext (by exact_mod_cast h2)
  · exact absurd h1 hp.ne'

theorem xi_mem (p j : ℕ) (a : Fin (p + 1)) :
    (j : ℝ) < xi p j a ∧ xi p j a < (j : ℝ) + 1 := by
  have hp : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have ha : ((a : ℕ) : ℝ) + 1 ≤ (p : ℝ) + 1 := by exact_mod_cast Nat.succ_le_of_lt a.2
  have ha0 : (0 : ℝ) ≤ ((a : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold xi
  constructor
  · have : 0 < (((a : ℕ) : ℝ) + 1 / 2) / ((p : ℝ) + 1) := by positivity
    linarith
  · have : (((a : ℕ) : ℝ) + 1 / 2) / ((p : ℝ) + 1) < 1 := by
      rw [div_lt_one hp]
      linarith
    linarith

theorem abs_xi_sub_mid (p j : ℕ) (a : Fin (p + 1)) :
    |xi p j a - ((j : ℝ) + 1 / 2)| ≤ 1 / 2 := by
  obtain ⟨h1, h2⟩ := xi_mem p j a
  rw [abs_le]
  constructor <;> linarith

theorem abs_xi_sub_ge (p j : ℕ) {a a' : Fin (p + 1)} (h : a ≠ a') :
    1 / ((p : ℝ) + 1) ≤ |xi p j a - xi p j a'| := by
  have hp : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hne : (a : ℕ) ≠ (a' : ℕ) := fun h' => h (Fin.ext h')
  have hz : (1 : ℤ) ≤ |((a : ℕ) : ℤ) - ((a' : ℕ) : ℤ)| :=
    Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hne))
  have hr : (1 : ℝ) ≤ |((a : ℕ) : ℝ) - ((a' : ℕ) : ℝ)| := by exact_mod_cast hz
  rw [xi_sub, abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right hr hp.le

/-- The Lagrange basis function of block `j` attached to its local node `a`. -/
noncomputable def lam (p j : ℕ) (a : Fin (p + 1)) (u : ℝ) : ℝ :=
  (Lagrange.basis Finset.univ (xi p j) a).eval u

theorem lam_eq (p j : ℕ) (a : Fin (p + 1)) (u : ℝ) :
    lam p j a u =
      ∏ a' ∈ Finset.univ.erase a, (xi p j a - xi p j a')⁻¹ * (u - xi p j a') := by
  unfold lam Lagrange.basis
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun a' _ => ?_
  simp [Lagrange.basisDivisor]

/-- Growth of the Lagrange functions away from their block. -/
theorem abs_lam_le (p j : ℕ) (a : Fin (p + 1)) (u : ℝ) :
    |lam p j a u| ≤ (((p : ℝ) + 1) * (|u - ((j : ℝ) + 1 / 2)| + 1 / 2)) ^ p := by
  have hp : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hcard : (Finset.univ.erase a).card = p := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    simp
  rw [lam_eq, Finset.abs_prod]
  calc ∏ a' ∈ Finset.univ.erase a, |(xi p j a - xi p j a')⁻¹ * (u - xi p j a')|
      ≤ ∏ _a' ∈ Finset.univ.erase a,
          ((p : ℝ) + 1) * (|u - ((j : ℝ) + 1 / 2)| + 1 / 2) := by
        refine Finset.prod_le_prod (fun a' _ => abs_nonneg _) fun a' ha' => ?_
        have hne : a ≠ a' := (Finset.ne_of_mem_erase ha').symm
        rw [abs_mul, abs_inv]
        have h1 : |xi p j a - xi p j a'|⁻¹ ≤ (p : ℝ) + 1 := by
          have h2 := abs_xi_sub_ge p j hne
          have h3 : (0 : ℝ) < 1 / ((p : ℝ) + 1) := by positivity
          calc |xi p j a - xi p j a'|⁻¹ ≤ (1 / ((p : ℝ) + 1))⁻¹ := inv_anti₀ h3 h2
            _ = (p : ℝ) + 1 := by rw [one_div, inv_inv]
        have h4 : |u - xi p j a'| ≤ |u - ((j : ℝ) + 1 / 2)| + 1 / 2 := by
          have h5 := abs_xi_sub_mid p j a'
          have h6 : u - xi p j a' =
              (u - ((j : ℝ) + 1 / 2)) - (xi p j a' - ((j : ℝ) + 1 / 2)) := by ring
          rw [h6]
          exact (abs_sub _ _).trans (by linarith)
        exact mul_le_mul h1 h4 (abs_nonneg _) hp.le
    _ = (((p : ℝ) + 1) * (|u - ((j : ℝ) + 1 / 2)| + 1 / 2)) ^ p := by
        rw [Finset.prod_const, hcard]

/-- The block interpolation reproduces polynomials of degree at most `p`. -/
theorem sum_lam_poly (p j : ℕ) {P : ℝ[X]} (hP : P.natDegree ≤ p) (u : ℝ) :
    ∑ a, P.eval (xi p j a) * lam p j a u = P.eval u := by
  have hdeg : P.degree < ((Finset.univ : Finset (Fin (p + 1))).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Polynomial.degree_le_of_natDegree_le hP).trans_lt
      (by exact_mod_cast Nat.lt_succ_self p)
  have h := Lagrange.eq_interpolate (s := Finset.univ) (v := xi p j) (f := P)
    ((xi_injective p j).injOn) hdeg
  conv_rhs => rw [h]
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  rfl

theorem contDiff_lam (p j : ℕ) (a : Fin (p + 1)) (n : WithTop ℕ∞) :
    ContDiff ℝ n (lam p j a) := by
  have h : lam p j a = fun u : ℝ =>
      ∏ a' ∈ Finset.univ.erase a, (xi p j a - xi p j a')⁻¹ * (u - xi p j a') := by
    funext u
    exact lam_eq p j a u
  rw [h]
  exact contDiff_prod fun a' _ => contDiff_const.mul (contDiff_id.sub contDiff_const)

/-! ### Gaussian weights -/

/-- The Gaussian of sharpness `κ` centred at the midpoint of block `j`. -/
noncomputable def gw (κ : ℝ) (j : ℕ) (u : ℝ) : ℝ :=
  Real.exp (-(κ * (u - ((j : ℝ) + 1 / 2)) ^ 2))

/-- The normalized Gaussian weights: an analytic partition of unity on the line. -/
noncomputable def theta (κ : ℝ) (m : ℕ) (j : Fin m) (u : ℝ) : ℝ :=
  gw κ j u / ∑ j' : Fin m, gw κ j' u

theorem gw_pos (κ : ℝ) (j : ℕ) (u : ℝ) : 0 < gw κ j u := Real.exp_pos _

theorem gsum_pos (κ : ℝ) {m : ℕ} (hm : 1 ≤ m) (u : ℝ) : 0 < ∑ j' : Fin m, gw κ j' u := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact Finset.sum_pos (fun j _ => gw_pos κ j u) Finset.univ_nonempty

theorem theta_nonneg (κ : ℝ) {m : ℕ} (j : Fin m) (u : ℝ) : 0 ≤ theta κ m j u :=
  div_nonneg (gw_pos κ j u).le (Finset.sum_nonneg fun j' _ => (gw_pos κ j' u).le)

theorem sum_theta (κ : ℝ) {m : ℕ} (hm : 1 ≤ m) (u : ℝ) : ∑ j : Fin m, theta κ m j u = 1 := by
  unfold theta
  rw [← Finset.sum_div]
  exact div_self (gsum_pos κ hm u).ne'

theorem contDiff_gw (κ : ℝ) (j : ℕ) (n : WithTop ℕ∞) : ContDiff ℝ n (gw κ j) := by
  unfold gw
  exact Real.contDiff_exp.comp
    ((contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)).neg)

theorem contDiff_theta (κ : ℝ) {m : ℕ} (hm : 1 ≤ m) (j : Fin m) (n : WithTop ℕ∞) :
    ContDiff ℝ n (theta κ m j) := by
  unfold theta
  exact (contDiff_gw κ j n).div (ContDiff.sum fun j' _ => contDiff_gw κ j' n)
    fun u => (gsum_pos κ hm u).ne'

/-- A block whose midpoint is farther than `3/2` from `u` has an exponentially small weight. -/
theorem theta_far {m : ℕ} (hm : 1 ≤ m) {κ : ℝ} (hκ : 0 ≤ κ) {u : ℝ} (h0 : 0 ≤ u)
    (h1 : u ≤ m) (j : Fin m) (hj : 3 / 2 < |u - (((j : ℕ) : ℝ) + 1 / 2)|) :
    theta κ m j u ≤ Real.exp (-(2 * κ)) := by
  obtain ⟨js, hjs⟩ := exists_cell_1d hm h0 h1
  have hden : Real.exp (-(κ / 4)) ≤ ∑ j' : Fin m, gw κ j' u := by
    calc Real.exp (-(κ / 4)) ≤ gw κ js u := by
          unfold gw
          apply Real.exp_le_exp.mpr
          have h2 : (u - (((js : ℕ) : ℝ) + 1 / 2)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
            rw [← sq_abs (u - (((js : ℕ) : ℝ) + 1 / 2))]
            exact pow_le_pow_left₀ (abs_nonneg _) hjs 2
          nlinarith
      _ ≤ ∑ j' : Fin m, gw κ j' u :=
          Finset.single_le_sum (f := fun j' : Fin m => gw κ j' u)
            (fun j' _ => (gw_pos κ j' u).le) (Finset.mem_univ js)
  unfold theta
  rw [div_le_iff₀ (gsum_pos κ hm u)]
  calc gw κ j u ≤ Real.exp (-(2 * κ)) * Real.exp (-(κ / 4)) := by
        rw [← Real.exp_add]
        unfold gw
        apply Real.exp_le_exp.mpr
        have h2 : (3 / 2 : ℝ) ^ 2 ≤ (u - (((j : ℕ) : ℝ) + 1 / 2)) ^ 2 := by
          rw [← sq_abs (u - (((j : ℕ) : ℝ) + 1 / 2))]
          exact pow_le_pow_left₀ (by norm_num) hj.le 2
        nlinarith
    _ ≤ Real.exp (-(2 * κ)) * ∑ j' : Fin m, gw κ j' u :=
        mul_le_mul_of_nonneg_left hden (Real.exp_pos _).le

/-! ### The one-dimensional coefficient functions -/

/-- The coefficient function attached to the node `(j, a)`: block weight times block
Lagrange function. -/
noncomputable def phi (p m : ℕ) (κ : ℝ) (i : Fin m × Fin (p + 1)) (u : ℝ) : ℝ :=
  theta κ m i.1 u * lam p i.1 i.2 u

theorem contDiff_phi (p : ℕ) {m : ℕ} (hm : 1 ≤ m) (κ : ℝ) (i : Fin m × Fin (p + 1))
    (n : WithTop ℕ∞) : ContDiff ℝ n (phi p m κ i) := by
  unfold phi
  exact (contDiff_theta κ hm i.1 n).mul (contDiff_lam p i.1 i.2 n)

/-- The one-dimensional operator reproduces polynomials of degree at most `p`. -/
theorem sum_phi_poly (p : ℕ) {m : ℕ} (hm : 1 ≤ m) (κ : ℝ) {P : ℝ[X]} (hP : P.natDegree ≤ p)
    (u : ℝ) :
    ∑ i : Fin m × Fin (p + 1), P.eval (xi p i.1 i.2) * phi p m κ i u = P.eval u := by
  rw [Fintype.sum_prod_type]
  have h : ∀ j : Fin m, ∑ a : Fin (p + 1), P.eval (xi p j a) * phi p m κ (j, a) u =
      theta κ m j u * P.eval u := by
    intro j
    rw [← sum_lam_poly p j hP u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    show P.eval (xi p j a) * (theta κ m j u * lam p j a u) =
      theta κ m j u * (P.eval (xi p j a) * lam p j a u)
    ring
  rw [Finset.sum_congr rfl fun j _ => h j, ← Finset.sum_mul, sum_theta κ hm u, one_mul]

/-- The sharpness of the weights used with `m` blocks. -/
noncomputable def kap (p m : ℕ) : ℝ :=
  (m : ℝ) * ((p : ℝ) + 1) * ((2 : ℝ) + m) ^ (2 * p + 1)

/-- The one-dimensional moment constant. -/
noncomputable def K1 (p : ℕ) : ℝ :=
  ((p : ℝ) + 1) ^ p * (((p : ℝ) + 1) * 3 ^ (2 * p + 1) + 1)

theorem kap_nonneg (p m : ℕ) : 0 ≤ kap p m := by
  unfold kap
  positivity

theorem K1_nonneg (p : ℕ) : 0 ≤ K1 p := by
  unfold K1
  positivity

theorem kap_exp_le (p m : ℕ) : kap p m * Real.exp (-(2 * kap p m)) ≤ 1 := by
  have h1 : kap p m ≤ Real.exp (2 * kap p m) := by
    have h2 := Real.add_one_le_exp (2 * kap p m)
    have h3 := kap_nonneg p m
    linarith
  calc kap p m * Real.exp (-(2 * kap p m))
      ≤ Real.exp (2 * kap p m) * Real.exp (-(2 * kap p m)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 1 := by
        rw [← Real.exp_add]
        simp

theorem phi_term_le (p : ℕ) {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ m)
    (i : Fin m × Fin (p + 1)) :
    (1 + |xi p i.1 i.2 - u|) ^ (p + 1) * |phi p m (kap p m) i u| ≤
      ((p : ℝ) + 1) ^ p * (theta (kap p m) m i.1 u * 3 ^ (2 * p + 1) +
        Real.exp (-(2 * kap p m)) * ((2 : ℝ) + m) ^ (2 * p + 1)) := by
  obtain ⟨j, a⟩ := i
  show (1 + |xi p j a - u|) ^ (p + 1) * |theta (kap p m) m j u * lam p j a u| ≤
      ((p : ℝ) + 1) ^ p * (theta (kap p m) m j u * 3 ^ (2 * p + 1) +
        Real.exp (-(2 * kap p m)) * ((2 : ℝ) + m) ^ (2 * p + 1))
  have hd0 : 0 ≤ |u - (((j : ℕ) : ℝ) + 1 / 2)| := abs_nonneg _
  have hθ := theta_nonneg (kap p m) j u
  have hp : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have h2 : 1 + |xi p j a - u| ≤ 3 / 2 + |u - (((j : ℕ) : ℝ) + 1 / 2)| := by
    have h3 := abs_xi_sub_mid p j a
    have h4 : xi p j a - u =
        (xi p j a - (((j : ℕ) : ℝ) + 1 / 2)) - (u - (((j : ℕ) : ℝ) + 1 / 2)) := by ring
    have h5 := abs_sub (xi p j a - (((j : ℕ) : ℝ) + 1 / 2)) (u - (((j : ℕ) : ℝ) + 1 / 2))
    rw [← h4] at h5
    linarith
  have h5 : |theta (kap p m) m j u * lam p j a u| ≤ theta (kap p m) m j u *
      (((p : ℝ) + 1) * (|u - (((j : ℕ) : ℝ) + 1 / 2)| + 1 / 2)) ^ p := by
    rw [abs_mul, abs_of_nonneg hθ]
    exact mul_le_mul_of_nonneg_left (abs_lam_le p j a u) hθ
  have h6 : (1 + |xi p j a - u|) ^ (p + 1) * |theta (kap p m) m j u * lam p j a u| ≤
      ((p : ℝ) + 1) ^ p * (theta (kap p m) m j u *
        (3 / 2 + |u - (((j : ℕ) : ℝ) + 1 / 2)|) ^ (2 * p + 1)) := by
    calc (1 + |xi p j a - u|) ^ (p + 1) * |theta (kap p m) m j u * lam p j a u|
        ≤ (3 / 2 + |u - (((j : ℕ) : ℝ) + 1 / 2)|) ^ (p + 1) * (theta (kap p m) m j u *
            (((p : ℝ) + 1) * (|u - (((j : ℕ) : ℝ) + 1 / 2)| + 1 / 2)) ^ p) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) h2 _) h5 (abs_nonneg _) (by positivity)
      _ = ((p : ℝ) + 1) ^ p * (theta (kap p m) m j u *
            ((3 / 2 + |u - (((j : ℕ) : ℝ) + 1 / 2)|) ^ (p + 1) *
              (|u - (((j : ℕ) : ℝ) + 1 / 2)| + 1 / 2) ^ p)) := by
          rw [mul_pow]
          ring
      _ ≤ ((p : ℝ) + 1) ^ p * (theta (kap p m) m j u *
            ((3 / 2 + |u - (((j : ℕ) : ℝ) + 1 / 2)|) ^ (p + 1) *
              (3 / 2 + |u - (((j : ℕ) : ℝ) + 1 / 2)|) ^ p)) := by
          have h7 : (|u - (((j : ℕ) : ℝ) + 1 / 2)| + 1 / 2) ^ p ≤
              (3 / 2 + |u - (((j : ℕ) : ℝ) + 1 / 2)|) ^ p :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h7 (by positivity)) hθ) (by positivity)
      _ = ((p : ℝ) + 1) ^ p * (theta (kap p m) m j u *
            (3 / 2 + |u - (((j : ℕ) : ℝ) + 1 / 2)|) ^ (2 * p + 1)) := by
          rw [← pow_add]
          have e : p + 1 + p = 2 * p + 1 := by ring
          rw [e]
  refine h6.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  by_cases hfar : |u - (((j : ℕ) : ℝ) + 1 / 2)| ≤ 3 / 2
  · have h7 : (3 / 2 + |u - (((j : ℕ) : ℝ) + 1 / 2)|) ^ (2 * p + 1) ≤ (3 : ℝ) ^ (2 * p + 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have h8 : 0 ≤ Real.exp (-(2 * kap p m)) * ((2 : ℝ) + m) ^ (2 * p + 1) := by positivity
    have h9 := mul_le_mul_of_nonneg_left h7 hθ
    linarith
  · have hfar := not_le.mp hfar
    have h7 : theta (kap p m) m j u ≤ Real.exp (-(2 * kap p m)) :=
      theta_far hm (kap_nonneg p m) h0 h1 j hfar
    have hj1 : ((j : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt j.2
    have hj0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
    have h8 : 3 / 2 + |u - (((j : ℕ) : ℝ) + 1 / 2)| ≤ 2 + (m : ℝ) := by
      have h9 : |u - (((j : ℕ) : ℝ) + 1 / 2)| ≤ (m : ℝ) := by
        rw [abs_le]
        constructor <;> linarith
      linarith
    have h9 : (3 / 2 + |u - (((j : ℕ) : ℝ) + 1 / 2)|) ^ (2 * p + 1) ≤
        ((2 : ℝ) + m) ^ (2 * p + 1) := pow_le_pow_left₀ (by positivity) h8 _
    have h10 : theta (kap p m) m j u *
        (3 / 2 + |u - (((j : ℕ) : ℝ) + 1 / 2)|) ^ (2 * p + 1) ≤
        Real.exp (-(2 * kap p m)) * ((2 : ℝ) + m) ^ (2 * p + 1) :=
      mul_le_mul h7 h9 (by positivity) (Real.exp_pos _).le
    have h11 : 0 ≤ theta (kap p m) m j u * 3 ^ (2 * p + 1) := mul_nonneg hθ (by positivity)
    linarith

/-- **The moment bound.**  With the sharpness `kap p m` the weighted absolute sum of the
coefficient functions is bounded by a constant depending on `p` only. -/
theorem phi_moment_bound (p : ℕ) {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ m) :
    ∑ i : Fin m × Fin (p + 1),
      (1 + |xi p i.1 i.2 - u|) ^ (p + 1) * |phi p m (kap p m) i u| ≤ K1 p := by
  have hp : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hsum : ∑ i : Fin m × Fin (p + 1), (theta (kap p m) m i.1 u * 3 ^ (2 * p + 1) +
      Real.exp (-(2 * kap p m)) * ((2 : ℝ) + m) ^ (2 * p + 1)) =
      ((p : ℝ) + 1) * 3 ^ (2 * p + 1) + kap p m * Real.exp (-(2 * kap p m)) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, sum_theta _ hm u]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold kap
    push_cast
    ring
  calc ∑ i : Fin m × Fin (p + 1),
        (1 + |xi p i.1 i.2 - u|) ^ (p + 1) * |phi p m (kap p m) i u|
      ≤ ∑ i : Fin m × Fin (p + 1), ((p : ℝ) + 1) ^ p *
          (theta (kap p m) m i.1 u * 3 ^ (2 * p + 1) +
            Real.exp (-(2 * kap p m)) * ((2 : ℝ) + m) ^ (2 * p + 1)) :=
        Finset.sum_le_sum fun i _ => phi_term_le p hm h0 h1 i
    _ = ((p : ℝ) + 1) ^ p *
          (((p : ℝ) + 1) * 3 ^ (2 * p + 1) + kap p m * Real.exp (-(2 * kap p m))) := by
        rw [← Finset.mul_sum, hsum]
    _ ≤ K1 p := by
        unfold K1
        have h2 := kap_exp_le p m
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end HOTrap.GlobalMin

universe u

namespace HOTrap.GlobalMin

open Set Metric HOTrap HOTrap.Supplement

/-! ### Taylor polynomials are polynomial maps -/

section PolyMap

variable {d : ℕ}

lemma isPolyMap_zero {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Q : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)) :
    IsPolyMap Q (fun _ : EuclideanSpace ℝ (Fin d) => (0 : G)) :=
  ⟨0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, by
    funext y
    simp⟩

lemma isPolyMap_smul_const {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Q : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : φ ∈ Q) (g : G) : IsPolyMap Q (fun y => φ y • g) :=
  ⟨1, fun _ => φ, fun _ => g, fun _ => hφ, by
    funext y
    simp⟩

lemma isPolyMap_add {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Q : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)} {T₁ T₂ : EuclideanSpace ℝ (Fin d) → G}
    (h₁ : IsPolyMap Q T₁) (h₂ : IsPolyMap Q T₂) : IsPolyMap Q (fun y => T₁ y + T₂ y) := by
  obtain ⟨m₁, φ₁, g₁, hφ₁, rfl⟩ := h₁
  obtain ⟨m₂, φ₂, g₂, hφ₂, rfl⟩ := h₂
  refine ⟨m₁ + m₂, Fin.append φ₁ φ₂, Fin.append g₁ g₂, fun k => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · rw [Fin.append_left]
      exact hφ₁ i
    · rw [Fin.append_right]
      exact hφ₂ i
  · funext y
    simp [Fin.sum_univ_add]

lemma isPolyMap_sum {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Q : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)} {ι : Type} (s : Finset ι)
    (T : ι → EuclideanSpace ℝ (Fin d) → G) (h : ∀ i ∈ s, IsPolyMap Q (T i)) :
    IsPolyMap Q (fun y => ∑ i ∈ s, T i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPolyMap_zero (G := G) Q
  | insert a s ha ih =>
    have h1 : (fun y => ∑ i ∈ insert a s, T i y) = fun y => T a y + ∑ i ∈ s, T i y := by
      funext y
      rw [Finset.sum_insert ha]
    rw [h1]
    exact isPolyMap_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Expansion of a multilinear map on the diagonal in the standard basis of `ℝ^d`. -/
lemma multilinear_expand {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin d)) G)
    (u : EuclideanSpace ℝ (Fin d)) :
    A (fun _ => u) = ∑ α : Fin k → Fin d,
      (∏ i, u (α i)) • A (fun i => EuclideanSpace.single (α i) (1 : ℝ)) := by
  classical
  have hu : u = ∑ a : Fin d, u a • EuclideanSpace.single a (1 : ℝ) := by
    ext b
    simp [Pi.single_apply]
  have h2 : A (fun _ => u) =
      A (fun _ : Fin k => ∑ a : Fin d, u a • EuclideanSpace.single a (1 : ℝ)) := by
    congr 1
    funext _
    exact hu
  rw [h2, A.map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [A.map_smul_univ]

/-- The monomial-type functions `y ↦ ∏ᵢ (y_{αᵢ} − c_{αᵢ})` of `k ≤ p` factors lie in `Π^d_p`. -/
lemma shifted_monomial_mem (c : EuclideanSpace ℝ (Fin d)) {k p : ℕ} (hk : k ≤ p)
    (α : Fin k → Fin d) :
    (fun y : EuclideanSpace ℝ (Fin d) => ∏ i, (y (α i) - c (α i))) ∈ PolyLE d p := by
  unfold PolyLE
  refine Submodule.mem_map.mpr
    ⟨∏ i : Fin k, (MvPolynomial.X (α i) - MvPolynomial.C (c (α i))), ?_, ?_⟩
  · rw [MvPolynomial.mem_restrictTotalDegree]
    calc (∏ i : Fin k, (MvPolynomial.X (α i) - MvPolynomial.C (c (α i)) :
            MvPolynomial (Fin d) ℝ)).totalDegree
        ≤ ∑ i : Fin k, (MvPolynomial.X (α i) - MvPolynomial.C (c (α i)) :
            MvPolynomial (Fin d) ℝ).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ =>
          (MvPolynomial.totalDegree_sub_C_le _ _).trans (MvPolynomial.totalDegree_X _).le
      _ = k := by simp
      _ ≤ p := hk
  · funext y
    simp [polyEval]

/-- The Taylor polynomial of degree `p` is a polynomial map with components in `Π^d_p`. -/
lemma isPolyMap_taylorPoly {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : EuclideanSpace ℝ (Fin d) → G) (p : ℕ) (c : EuclideanSpace ℝ (Fin d)) :
    IsPolyMap (PolyLE d p) (taylorPoly F p c) := by
  unfold taylorPoly
  refine isPolyMap_sum _ _ fun k hk => ?_
  have hk' : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hexp : (fun y : EuclideanSpace ℝ (Fin d) =>
      ((k.factorial : ℝ))⁻¹ • iteratedFDeriv ℝ k F c (fun _ => y - c)) =
      fun y => ∑ α : Fin k → Fin d, (∏ i, (y (α i) - c (α i))) •
        (((k.factorial : ℝ))⁻¹ •
          iteratedFDeriv ℝ k F c (fun i => EuclideanSpace.single (α i) (1 : ℝ))) := by
    funext y
    rw [multilinear_expand, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [smul_comm]
    simp
  rw [hexp]
  exact isPolyMap_sum _ _ fun α _ => isPolyMap_smul_const (shifted_monomial_mem c hk' α) _

lemma taylorConst_nonneg (p : ℕ) {β : ℝ} (hβ0 : 0 < β) : 0 ≤ taylorConst p β := by
  unfold taylorConst
  exact Finset.prod_nonneg fun i _ => inv_nonneg.mpr (by positivity)

end PolyMap

variable {k : ℕ}

/-! ### Grid coordinates, grid nodes and the coefficient functions -/

/-- The cell-normalized coordinate: `u_i = (y_i − a_i) / w_i` with `w_i = (b_i − a_i) / m`. -/
noncomputable def ucoord (a b : Fin k → ℝ) (m : ℕ) (i : Fin k)
    (y : EuclideanSpace ℝ (Fin k)) : ℝ :=
  (y i - a i) / ((b i - a i) / m)

/-- The grid node with multi-index `n`. -/
noncomputable def gnode (a b : Fin k → ℝ) (p m : ℕ) (n : Fin k → Fin m × Fin (p + 1)) :
    EuclideanSpace ℝ (Fin k) :=
  pt fun i => a i + (b i - a i) / m * xi p (n i).1 (n i).2

/-- The coefficient function of the multi-index `n`: a tensor product of one-dimensional
coefficient functions. -/
noncomputable def Phi (a b : Fin k → ℝ) (p m : ℕ) (κ : ℝ) (n : Fin k → Fin m × Fin (p + 1))
    (y : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∏ i, phi p m κ (n i) (ucoord a b m i y)

theorem cellw_pos {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) {m : ℕ} (hm : 1 ≤ m) (i : Fin k) :
    0 < (b i - a i) / m :=
  div_pos (sub_pos.mpr (hab i)) (by exact_mod_cast hm)

theorem cellw_mul {a b : Fin k → ℝ} {m : ℕ} (hm : 1 ≤ m) (i : Fin k) :
    (m : ℝ) * ((b i - a i) / m) = b i - a i := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  field_simp

theorem ucoord_spec {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) {m : ℕ} (hm : 1 ≤ m) (i : Fin k)
    (y : EuclideanSpace ℝ (Fin k)) :
    a i + (b i - a i) / m * ucoord a b m i y = y i := by
  unfold ucoord
  rw [mul_div_cancel₀ _ (cellw_pos hab hm i).ne']
  ring

theorem ucoord_mem {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) {m : ℕ} (hm : 1 ≤ m)
    {y : EuclideanSpace ℝ (Fin k)} (hy : y ∈ hyperrectangle a b) (i : Fin k) :
    0 ≤ ucoord a b m i y ∧ ucoord a b m i y ≤ m := by
  have hw := cellw_pos hab hm i
  unfold ucoord
  constructor
  · exact div_nonneg (by linarith [(hy i).1]) hw.le
  · rw [div_le_iff₀ hw, cellw_mul hm i]
    linarith [(hy i).2]

theorem gnode_mem {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) (p : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (n : Fin k → Fin m × Fin (p + 1)) : gnode a b p m n ∈ hyperrectangle a b := by
  intro i
  have hw := cellw_pos hab hm i
  obtain ⟨h1, h2⟩ := xi_mem p (n i).1 (n i).2
  have hj1 : (((n i).1 : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt (n i).1.2
  have hj0 : (0 : ℝ) ≤ (((n i).1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have e := cellw_mul (a := a) (b := b) hm i
  show a i ≤ a i + (b i - a i) / m * xi p (n i).1 (n i).2 ∧
    a i + (b i - a i) / m * xi p (n i).1 (n i).2 ≤ b i
  constructor
  · have h3 : 0 ≤ (b i - a i) / m * xi p (n i).1 (n i).2 := mul_nonneg hw.le (by linarith)
    linarith
  · have h3 : (b i - a i) / m * xi p (n i).1 (n i).2 ≤ (b i - a i) / m * (m : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) hw.le
    have h4 : (b i - a i) / m * (m : ℝ) = b i - a i := by rw [mul_comm]; exact e
    linarith

theorem contDiff_Phi (a b : Fin k → ℝ) (p : ℕ) {m : ℕ} (hm : 1 ≤ m) (κ : ℝ)
    (n : Fin k → Fin m × Fin (p + 1)) (r : WithTop ℕ∞) : ContDiff ℝ r (Phi a b p m κ n) := by
  unfold Phi
  refine contDiff_prod fun i _ => ?_
  have hproj : ContDiff ℝ r (fun y : EuclideanSpace ℝ (Fin k) => y i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).contDiff
  have hu : ContDiff ℝ r (ucoord a b m i) := by
    unfold ucoord
    exact (hproj.sub contDiff_const).div_const _
  exact (contDiff_phi p hm κ (n i) r).comp hu

/-! ### Reproduction of polynomials -/

/-- The operator reproduces products of coordinate powers with exponents at most `p`. -/
theorem Phi_repro_monomial {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) (p : ℕ) {m : ℕ}
    (hm : 1 ≤ m) (κ : ℝ) (e : Fin k → ℕ) (he : ∀ i, e i ≤ p)
    (y : EuclideanSpace ℝ (Fin k)) :
    ∑ n : Fin k → Fin m × Fin (p + 1),
      (∏ i, (gnode a b p m n) i ^ e i) * Phi a b p m κ n y = ∏ i, y i ^ e i := by
  have h1 : ∀ n : Fin k → Fin m × Fin (p + 1),
      (∏ i, (gnode a b p m n) i ^ e i) * Phi a b p m κ n y =
      ∏ i, ((a i + (b i - a i) / m * xi p (n i).1 (n i).2) ^ e i *
        phi p m κ (n i) (ucoord a b m i y)) := by
    intro n
    unfold Phi
    rw [← Finset.prod_mul_distrib]
    rfl
  rw [Finset.sum_congr rfl fun n _ => h1 n]
  rw [← Fintype.prod_sum (fun (i : Fin k) (ι : Fin m × Fin (p + 1)) =>
    (a i + (b i - a i) / m * xi p ι.1 ι.2) ^ e i * phi p m κ ι (ucoord a b m i y))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hlin : (Polynomial.C (a i) + Polynomial.C ((b i - a i) / m) * Polynomial.X :
      Polynomial ℝ).natDegree ≤ 1 := by
    rw [add_comm]
    exact Polynomial.natDegree_linear_le
  have hP : ((Polynomial.C (a i) + Polynomial.C ((b i - a i) / m) * Polynomial.X :
      Polynomial ℝ) ^ e i).natDegree ≤ p :=
    (Polynomial.natDegree_pow_le_of_le (e i) hlin).trans (by simpa using he i)
  have h2 := sum_phi_poly p hm κ hP (ucoord a b m i y)
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X] at h2
  rw [h2, ucoord_spec hab hm i y]

/-- The operator reproduces every polynomial of total degree at most `p`. -/
theorem Phi_repro_poly {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) (p : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (κ : ℝ) {q : EuclideanSpace ℝ (Fin k) → ℝ} (hq : q ∈ PolyLE k p)
    (y : EuclideanSpace ℝ (Fin k)) :
    ∑ n : Fin k → Fin m × Fin (p + 1), q (gnode a b p m n) * Phi a b p m κ n y = q y := by
  unfold PolyLE at hq
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.mp hq
  rw [MvPolynomial.mem_restrictTotalDegree] at hP
  have hev : ∀ z : EuclideanSpace ℝ (Fin k), polyEval k P z =
      ∑ s ∈ P.support, MvPolynomial.coeff s P * ∏ i, z i ^ s i := fun z =>
    MvPolynomial.eval_eq' (fun i => z i) P
  have hs : ∀ s ∈ P.support, ∑ n : Fin k → Fin m × Fin (p + 1),
      (∏ i, (gnode a b p m n) i ^ s i) * Phi a b p m κ n y = ∏ i, y i ^ s i := by
    intro s hs
    refine Phi_repro_monomial hab p hm κ (fun i => s i) (fun i => ?_) y
    have h1 : (s.sum fun _ e => e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
    exact (Finset.single_le_sum (f := fun i => s i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans (h1.trans hP)
  simp only [hev]
  calc ∑ n : Fin k → Fin m × Fin (p + 1),
        (∑ s ∈ P.support, MvPolynomial.coeff s P * ∏ i, (gnode a b p m n) i ^ s i) *
          Phi a b p m κ n y
      = ∑ s ∈ P.support, MvPolynomial.coeff s P *
          ∑ n : Fin k → Fin m × Fin (p + 1),
            (∏ i, (gnode a b p m n) i ^ s i) * Phi a b p m κ n y := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun n _ => ?_
        ring
    _ = ∑ s ∈ P.support, MvPolynomial.coeff s P * ∏ i, y i ^ s i :=
        Finset.sum_congr rfl fun s hs' => by rw [hs s hs']

/-- The operator reproduces every real polynomial map with components of degree at most
`p`, in particular Taylor polynomials. -/
theorem Phi_repro_polyMap {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) (p : ℕ) {m : ℕ}
    (hm : 1 ≤ m) (κ : ℝ) {T : EuclideanSpace ℝ (Fin k) → ℝ} (hT : IsPolyMap (PolyLE k p) T)
    (y : EuclideanSpace ℝ (Fin k)) :
    ∑ n : Fin k → Fin m × Fin (p + 1), T (gnode a b p m n) * Phi a b p m κ n y = T y := by
  obtain ⟨N, φ, g, hφ, rfl⟩ := hT
  simp only [smul_eq_mul]
  calc ∑ n : Fin k → Fin m × Fin (p + 1),
        (∑ c : Fin N, φ c (gnode a b p m n) * g c) * Phi a b p m κ n y
      = ∑ c : Fin N, (∑ n : Fin k → Fin m × Fin (p + 1),
          φ c (gnode a b p m n) * Phi a b p m κ n y) * g c := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun n _ => ?_
        ring
    _ = ∑ c : Fin N, φ c y * g c :=
        Finset.sum_congr rfl fun c _ => by rw [Phi_repro_poly hab p hm κ (hφ c) y]

/-! ### Distances to the nodes -/

theorem le_prod_of_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ)
    (hf : ∀ i, 1 ≤ f i) (i : ι) : f i ≤ ∏ j, f j := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
  have h1 : (1 : ℝ) ≤ ∏ j ∈ Finset.univ.erase i, f j := by
    calc (1 : ℝ) = ∏ _j ∈ Finset.univ.erase i, (1 : ℝ) := by simp
      _ ≤ ∏ j ∈ Finset.univ.erase i, f j :=
          Finset.prod_le_prod (fun _ _ => zero_le_one) fun j _ => hf j
  exact le_mul_of_one_le_right (le_trans zero_le_one (hf i)) h1

theorem one_le_prod_of_one_le {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 1 ≤ f i) :
    1 ≤ ∏ j, f j := by
  calc (1 : ℝ) = ∏ _j : ι, (1 : ℝ) := by simp
    _ ≤ ∏ j, f j := Finset.prod_le_prod (fun _ _ => zero_le_one) fun j _ => hf j

/-- The distance from a point to a node, in units of the cell diagonal, is at most the
product of the coordinatewise factors `1 + |ξ − u|`. -/
theorem norm_gnode_sub_le {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) (p : ℕ) {m : ℕ}
    (hm : 1 ≤ m) (n : Fin k → Fin m × Fin (p + 1)) (y : EuclideanSpace ℝ (Fin k)) :
    ‖gnode a b p m n - y‖ ≤ ‖pt b - pt a‖ / m *
      ∏ i, (1 + |xi p (n i).1 (n i).2 - ucoord a b m i y|) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hPr1 : ∀ i, |xi p (n i).1 (n i).2 - ucoord a b m i y| ≤
      ∏ i, (1 + |xi p (n i).1 (n i).2 - ucoord a b m i y|) := fun i =>
    le_trans (by linarith)
      (le_prod_of_one_le (fun i => 1 + |xi p (n i).1 (n i).2 - ucoord a b m i y|)
        (fun i => by linarith [abs_nonneg (xi p (n i).1 (n i).2 - ucoord a b m i y)]) i)
  have hPr0 : 0 ≤ ∏ i, (1 + |xi p (n i).1 (n i).2 - ucoord a b m i y|) :=
    Finset.prod_nonneg fun i _ => by positivity
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, div_pow, EuclideanSpace.real_norm_sq_eq,
    Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have e1 : (gnode a b p m n - y) i =
      (b i - a i) / m * (xi p (n i).1 (n i).2 - ucoord a b m i y) := by
    have hs := ucoord_spec hab hm i y
    show a i + (b i - a i) / m * xi p (n i).1 (n i).2 - y i = _
    linarith
  have e2 : (pt b - pt a) i = b i - a i := rfl
  rw [e1, e2, mul_pow, div_pow]
  have h3 : (xi p (n i).1 (n i).2 - ucoord a b m i y) ^ 2 ≤
      (∏ i, (1 + |xi p (n i).1 (n i).2 - ucoord a b m i y|)) ^ 2 := by
    rw [← sq_abs (xi p (n i).1 (n i).2 - ucoord a b m i y)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hPr1 i) 2
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

/-! ### The reconstruction error -/

/-- **Reconstruction error.**  With `m` blocks per axis and the sharpness `kap p m`, the
operator approximates every function of the Hölder class within
`a_{p,β} L h^{p+β} K₁^k`, where `h` is the diagonal of a block. -/
theorem recon_error {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) {p : ℕ} {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) {L : ℝ} (hL : 0 ≤ L) {m : ℕ} (hm : 1 ≤ m)
    {f : EuclideanSpace ℝ (Fin k) → ℝ} (hf : HolderNear (hyperrectangle a b) p β L f)
    {y : EuclideanSpace ℝ (Fin k)} (hy : y ∈ hyperrectangle a b) :
    |∑ n : Fin k → Fin m × Fin (p + 1), f (gnode a b p m n) * Phi a b p m (kap p m) n y - f y| ≤
      taylorConst p β * L * (‖pt b - pt a‖ / m) ^ ((p : ℝ) + β) * K1 p ^ k := by
  have hν : 0 < (p : ℝ) + β := by
    have h0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hA3 : ∀ z ∈ hyperrectangle a b,
      |f z - taylorPoly f p y z| ≤ taylorConst p β * L * ‖z - y‖ ^ ((p : ℝ) + β) := by
    intro z hz
    have h := lemma_A_3 (G := ℝ) p β L hβ0 hβ1 hL (hyperrectangle a b) (rect_convex a b) f hf
      y hy 0 (Nat.zero_le p) (z - y) (by rwa [add_sub_cancel])
    simpa [norm_iteratedFDeriv_zero] using h
  have hTy : taylorPoly f p y y = f y := by
    have h := hA3 y hy
    rw [sub_self, norm_zero, Real.zero_rpow hν.ne', mul_zero] at h
    have h' := abs_nonpos_iff.mp h
    linarith
  have hrep : ∑ n : Fin k → Fin m × Fin (p + 1),
      taylorPoly f p y (gnode a b p m n) * Phi a b p m (kap p m) n y = taylorPoly f p y y :=
    Phi_repro_polyMap hab p hm _ (isPolyMap_taylorPoly f p y) y
  have hdiff : ∑ n : Fin k → Fin m × Fin (p + 1),
      f (gnode a b p m n) * Phi a b p m (kap p m) n y - f y =
      ∑ n : Fin k → Fin m × Fin (p + 1),
        (f (gnode a b p m n) - taylorPoly f p y (gnode a b p m n)) *
          Phi a b p m (kap p m) n y := by
    rw [← hTy, ← hrep, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hdiff]
  have hh0 : 0 ≤ ‖pt b - pt a‖ / m := by positivity
  have hc0 : 0 ≤ taylorConst p β * L := mul_nonneg (taylorConst_nonneg p hβ0) hL
  calc |∑ n : Fin k → Fin m × Fin (p + 1),
          (f (gnode a b p m n) - taylorPoly f p y (gnode a b p m n)) *
            Phi a b p m (kap p m) n y|
      ≤ ∑ n : Fin k → Fin m × Fin (p + 1),
          |(f (gnode a b p m n) - taylorPoly f p y (gnode a b p m n)) *
            Phi a b p m (kap p m) n y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n : Fin k → Fin m × Fin (p + 1),
          taylorConst p β * L * (‖pt b - pt a‖ / m) ^ ((p : ℝ) + β) *
            ∏ i, ((1 + |xi p (n i).1 (n i).2 - ucoord a b m i y|) ^ (p + 1) *
              |phi p m (kap p m) (n i) (ucoord a b m i y)|) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [abs_mul]
        have h1 := hA3 (gnode a b p m n) (gnode_mem hab p hm n)
        have h2 := norm_gnode_sub_le hab p hm n y
        have hPr1 : 1 ≤ ∏ i, (1 + |xi p (n i).1 (n i).2 - ucoord a b m i y|) :=
          one_le_prod_of_one_le _ fun i => by
            linarith [abs_nonneg (xi p (n i).1 (n i).2 - ucoord a b m i y)]
        have h3 : ‖gnode a b p m n - y‖ ^ ((p : ℝ) + β) ≤
            (‖pt b - pt a‖ / m) ^ ((p : ℝ) + β) *
              (∏ i, (1 + |xi p (n i).1 (n i).2 - ucoord a b m i y|)) ^ (p + 1) := by
          calc ‖gnode a b p m n - y‖ ^ ((p : ℝ) + β)
              ≤ (‖pt b - pt a‖ / m *
                  ∏ i, (1 + |xi p (n i).1 (n i).2 - ucoord a b m i y|)) ^ ((p : ℝ) + β) :=
                Real.rpow_le_rpow (norm_nonneg _) h2 hν.le
            _ = (‖pt b - pt a‖ / m) ^ ((p : ℝ) + β) *
                  (∏ i, (1 + |xi p (n i).1 (n i).2 - ucoord a b m i y|)) ^ ((p : ℝ) + β) :=
                Real.mul_rpow hh0 (le_trans zero_le_one hPr1)
            _ ≤ (‖pt b - pt a‖ / m) ^ ((p : ℝ) + β) *
                  (∏ i, (1 + |xi p (n i).1 (n i).2 - ucoord a b m i y|)) ^ (((p + 1 : ℕ) : ℝ)) := by
                refine mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hPr1 ?_) (Real.rpow_nonneg hh0 _)
                push_cast
                linarith
            _ = (‖pt b - pt a‖ / m) ^ ((p : ℝ) + β) *
                  (∏ i, (1 + |xi p (n i).1 (n i).2 - ucoord a b m i y|)) ^ (p + 1) := by
                rw [Real.rpow_natCast]
        have h4 : |Phi a b p m (kap p m) n y| =
            ∏ i, |phi p m (kap p m) (n i) (ucoord a b m i y)| := by
          unfold Phi
          rw [Finset.abs_prod]
        rw [h4, Finset.prod_mul_distrib, Finset.prod_pow]
        calc |f (gnode a b p m n) - taylorPoly f p y (gnode a b p m n)| *
              ∏ i, |phi p m (kap p m) (n i) (ucoord a b m i y)|
            ≤ taylorConst p β * L * ((‖pt b - pt a‖ / m) ^ ((p : ℝ) + β) *
                (∏ i, (1 + |xi p (n i).1 (n i).2 - ucoord a b m i y|)) ^ (p + 1)) *
              ∏ i, |phi p m (kap p m) (n i) (ucoord a b m i y)| :=
              mul_le_mul_of_nonneg_right
                (h1.trans (mul_le_mul_of_nonneg_left h3 hc0))
                (Finset.prod_nonneg fun i _ => abs_nonneg _)
          _ = taylorConst p β * L * (‖pt b - pt a‖ / m) ^ ((p : ℝ) + β) *
                ((∏ i, (1 + |xi p (n i).1 (n i).2 - ucoord a b m i y|)) ^ (p + 1) *
                  ∏ i, |phi p m (kap p m) (n i) (ucoord a b m i y)|) := by ring
    _ = taylorConst p β * L * (‖pt b - pt a‖ / m) ^ ((p : ℝ) + β) *
          ∏ i : Fin k, ∑ ι : Fin m × Fin (p + 1),
            (1 + |xi p ι.1 ι.2 - ucoord a b m i y|) ^ (p + 1) *
              |phi p m (kap p m) ι (ucoord a b m i y)| := by
        rw [← Finset.mul_sum, Fintype.prod_sum]
    _ ≤ taylorConst p β * L * (‖pt b - pt a‖ / m) ^ ((p : ℝ) + β) * K1 p ^ k := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hc0 (Real.rpow_nonneg hh0 _))
        calc ∏ i : Fin k, ∑ ι : Fin m × Fin (p + 1),
              (1 + |xi p ι.1 ι.2 - ucoord a b m i y|) ^ (p + 1) *
                |phi p m (kap p m) ι (ucoord a b m i y)|
            ≤ ∏ _i : Fin k, K1 p :=
              Finset.prod_le_prod
                (fun i _ => Finset.sum_nonneg fun ι _ => by positivity)
                (fun i _ => phi_moment_bound p hm (ucoord_mem hab hm hy i).1
                  (ucoord_mem hab hm hy i).2)
          _ = K1 p ^ k := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end HOTrap.GlobalMin

namespace HOTrap.GlobalMin

open Set Metric HOTrap HOTrap.Supplement

variable {k : ℕ}

/-! ### The node set and the coefficient functions indexed by points -/

open Classical in
/-- The finite set of grid nodes. -/
noncomputable def nodeSet (a b : Fin k → ℝ) (p m : ℕ) : Finset (EuclideanSpace ℝ (Fin k)) :=
  Finset.univ.image (gnode a b p m)

open Classical in
/-- The coefficient function of a point: the sum of the coefficient functions of the
multi-indices whose node is that point. -/
noncomputable def Lcoef (a b : Fin k → ℝ) (p m : ℕ) (κ : ℝ)
    (v y : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∑ n ∈ Finset.univ.filter (fun n : Fin k → Fin m × Fin (p + 1) => gnode a b p m n = v),
    Phi a b p m κ n y

theorem nodeSet_mem {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) (p : ℕ) {m : ℕ} (hm : 1 ≤ m)
    {v : EuclideanSpace ℝ (Fin k)} (hv : v ∈ nodeSet a b p m) : v ∈ hyperrectangle a b := by
  classical
  unfold nodeSet at hv
  obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp hv
  exact gnode_mem hab p hm n

theorem nodeSet_card (a b : Fin k → ℝ) (p m : ℕ) :
    (nodeSet a b p m).card ≤ (m * (p + 1)) ^ k := by
  classical
  unfold nodeSet
  refine Finset.card_image_le.trans ?_
  simp [Finset.card_univ]

/-- Sums over the node set are sums over the multi-indices. -/
theorem sum_nodeSet (a b : Fin k → ℝ) (p m : ℕ) (κ : ℝ) (F : EuclideanSpace ℝ (Fin k) → ℝ)
    (y : EuclideanSpace ℝ (Fin k)) :
    ∑ v ∈ nodeSet a b p m, F v * Lcoef a b p m κ v y =
      ∑ n : Fin k → Fin m × Fin (p + 1), F (gnode a b p m n) * Phi a b p m κ n y := by
  classical
  have h1 : ∀ v ∈ nodeSet a b p m, F v * Lcoef a b p m κ v y =
      ∑ n ∈ Finset.univ.filter (fun n : Fin k → Fin m × Fin (p + 1) => gnode a b p m n = v),
        F (gnode a b p m n) * Phi a b p m κ n y := by
    intro v _
    unfold Lcoef
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [(Finset.mem_filter.mp hn).2]
  rw [Finset.sum_congr rfl h1]
  unfold nodeSet
  exact Finset.sum_fiberwise_of_maps_to
    (fun n _ => Finset.mem_image_of_mem _ (Finset.mem_univ n)) _

theorem sum_Lcoef {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) (p : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (κ : ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    ∑ v ∈ nodeSet a b p m, Lcoef a b p m κ v y = 1 := by
  have h := sum_nodeSet a b p m κ (fun _ => 1) y
  simp only [one_mul] at h
  rw [h]
  have h1 := Phi_repro_monomial hab p hm κ (fun _ => 0) (fun _ => Nat.zero_le p) y
  simpa using h1

theorem contDiff_Lcoef (a b : Fin k → ℝ) (p : ℕ) {m : ℕ} (hm : 1 ≤ m) (κ : ℝ)
    (v : EuclideanSpace ℝ (Fin k)) (r : WithTop ℕ∞) : ContDiff ℝ r (Lcoef a b p m κ v) := by
  classical
  unfold Lcoef
  exact ContDiff.sum fun n _ => contDiff_Phi a b p hm κ n r

/-! ### The number of blocks -/

/-- Choice of the number of blocks per axis: the reconstruction error is at most `δ/8` and
the number of blocks is controlled by `D (L/δ)^{1/ν}`. -/
theorem exists_blocks {c₀ ν : ℝ} (hc₀ : 0 ≤ c₀) (hν : 0 < ν) {D L δ : ℝ} (hD : 0 < D)
    (hL : 0 ≤ L) (hδ : 0 < δ) :
    ∃ m : ℕ, 1 ≤ m ∧ c₀ * L * (D / m) ^ ν ≤ δ / 8 ∧
      (m : ℝ) ≤ 1 + (8 * c₀) ^ (1 / ν) * (D * (L / δ) ^ (1 / ν)) := by
  have hA0 : 0 ≤ (8 * c₀) ^ (1 / ν) := Real.rpow_nonneg (by positivity) _
  have hB0 : 0 ≤ (L / δ) ^ (1 / ν) := Real.rpow_nonneg (div_nonneg hL hδ.le) _
  have hX0 : 0 ≤ (8 * c₀) ^ (1 / ν) * (D * (L / δ) ^ (1 / ν)) :=
    mul_nonneg hA0 (mul_nonneg hD.le hB0)
  refine ⟨⌊(8 * c₀) ^ (1 / ν) * (D * (L / δ) ^ (1 / ν))⌋₊ + 1, by omega, ?_, ?_⟩
  · have hmX : (8 * c₀) ^ (1 / ν) * (D * (L / δ) ^ (1 / ν)) ≤
        ((⌊(8 * c₀) ^ (1 / ν) * (D * (L / δ) ^ (1 / ν))⌋₊ + 1 : ℕ) : ℝ) := by
      have h := Nat.lt_floor_add_one ((8 * c₀) ^ (1 / ν) * (D * (L / δ) ^ (1 / ν)))
      push_cast
      linarith
    have hmpos : (0 : ℝ) <
        ((⌊(8 * c₀) ^ (1 / ν) * (D * (L / δ) ^ (1 / ν))⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast
      positivity
    generalize ((⌊(8 * c₀) ^ (1 / ν) * (D * (L / δ) ^ (1 / ν))⌋₊ + 1 : ℕ) : ℝ) = M at hmX hmpos
    have hMν : 0 < M ^ ν := Real.rpow_pos_of_pos hmpos _
    have hXν : ((8 * c₀) ^ (1 / ν) * (D * (L / δ) ^ (1 / ν))) ^ ν =
        8 * c₀ * (D ^ ν * (L / δ)) := by
      rw [Real.mul_rpow hA0 (mul_nonneg hD.le hB0), Real.mul_rpow hD.le hB0,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (div_nonneg hL hδ.le),
        one_div_mul_cancel hν.ne', Real.rpow_one, Real.rpow_one]
    have h1 : 8 * c₀ * (D ^ ν * (L / δ)) ≤ M ^ ν := by
      rw [← hXν]
      exact Real.rpow_le_rpow hX0 hmX hν.le
    rw [Real.div_rpow hD.le hmpos.le, ← mul_div_assoc, div_le_iff₀ hMν]
    have h4 : δ / 8 * (8 * c₀ * (D ^ ν * (L / δ))) = c₀ * L * D ^ ν := by
      field_simp
    calc c₀ * L * D ^ ν = δ / 8 * (8 * c₀ * (D ^ ν * (L / δ))) := h4.symm
      _ ≤ δ / 8 * M ^ ν := mul_le_mul_of_nonneg_left h1 (by positivity)
  · have h := Nat.floor_le hX0
    push_cast
    linarith

end HOTrap.GlobalMin

open HOTrap HOTrap.Supplement HOTrap.GlobalMin

theorem solution (k p : ℕ) (hk : 1 ≤ k) (hp : 1 ≤ p) (β : ℝ)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a b : Fin k → ℝ), (∀ i, a i < b i) →
      ∀ D L δ ν : ℝ, 0 ≤ L → 0 < δ → ν = (p : ℝ) + β →
        Metric.diam (hyperrectangle a b) ≤ D →
        ∃ (V : Finset (EuclideanSpace ℝ (Fin k)))
          (Lv : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ) (Λ₀ : ℝ),
          (∀ v ∈ V, v ∈ hyperrectangle a b) ∧
          (V.card : ℝ) ≤ C * max 1
            (D ^ k * Real.rpow (L / δ) ((k : ℝ) / ν)) ∧
          (∀ v ∈ V, ∃ U : Set (EuclideanSpace ℝ (Fin k)),
            hyperrectangle a b ⊆ U ∧ IsOpen U ∧ ContDiffOn ℝ ⊤ (Lv v) U) ∧
          0 < Λ₀ ∧
          Λ₀ = sSup (Set.range (fun y : {y // y ∈ hyperrectangle a b} =>
            ∑ v ∈ V, |Lv v y|)) ∧
          ∀ (f q : EuclideanSpace ℝ (Fin k) → ℝ),
            HOTrap.HolderNear (hyperrectangle a b) p β L f →
            ContinuousOn q (hyperrectangle a b) →
            ∀ τ : ℝ, 0 ≤ τ → τ ≤ δ / (8 * Λ₀) →
            ∀ vals : EuclideanSpace ℝ (Fin k) → ℝ,
              (∀ v ∈ V, |vals v - f v| ≤ τ) →
              (∀ y ∈ hyperrectangle a b,
                |(∑ v ∈ V, vals v * Lv v y) - f y| ≤ δ / 4) ∧
              ∀ yhat ∈ hyperrectangle a b,
                (∀ y ∈ hyperrectangle a b,
                  (∑ v ∈ V, vals v * Lv v yhat) + q yhat ≤
                    (∑ v ∈ V, vals v * Lv v y) + q y + δ / 2) →
                ∀ y ∈ hyperrectangle a b, f yhat + q yhat - (f y + q y) ≤ δ := by
  have hν0 : 0 < (p : ℝ) + β := by
    have h0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  have hc₀0 : 0 ≤ taylorConst p β * K1 p ^ k :=
    mul_nonneg (taylorConst_nonneg p hβ0) (pow_nonneg (K1_nonneg p) k)
  have hA0 : 0 ≤ (8 * (taylorConst p β * K1 p ^ k)) ^ (1 / ((p : ℝ) + β)) :=
    Real.rpow_nonneg (by positivity) _
  refine ⟨((p : ℝ) + 1) ^ k *
    (2 ^ k * max 1 (((8 * (taylorConst p β * K1 p ^ k)) ^ (1 / ((p : ℝ) + β))) ^ k)),
    by positivity, ?_⟩
  intro a b hab D L δ ν hL hδ hν hD
  subst hν
  simp only [Real.rpow_eq_pow]
  -- geometry of the rectangle
  have hdiag0 : 0 < ‖pt b - pt a‖ := diag_pos hk hab
  have hdiagD : ‖pt b - pt a‖ ≤ D := (diag_le_diam fun i => (hab i).le).trans hD
  have hD0 : 0 < D := hdiag0.trans_le hdiagD
  -- the number of blocks
  obtain ⟨m, hm, herr, hmle⟩ := exists_blocks hc₀0 hν0 hD0 hL hδ
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  -- the reconstruction error at exact values
  have hrec : ∀ (f : EuclideanSpace ℝ (Fin k) → ℝ),
      HolderNear (hyperrectangle a b) p β L f → ∀ y ∈ hyperrectangle a b,
      |∑ v ∈ nodeSet a b p m, f v * Lcoef a b p m (kap p m) v y - f y| ≤ δ / 8 := by
    intro f hf y hy
    rw [sum_nodeSet]
    refine (recon_error hab hβ0 hβ1 hL hm hf hy).trans ?_
    have h1 : (‖pt b - pt a‖ / m) ^ ((p : ℝ) + β) ≤ (D / m) ^ ((p : ℝ) + β) :=
      Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hdiagD hmpos.le) hν0.le
    calc taylorConst p β * L * (‖pt b - pt a‖ / m) ^ ((p : ℝ) + β) * K1 p ^ k
        = taylorConst p β * K1 p ^ k * L * (‖pt b - pt a‖ / m) ^ ((p : ℝ) + β) := by ring
      _ ≤ taylorConst p β * K1 p ^ k * L * (D / m) ^ ((p : ℝ) + β) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hc₀0 hL)
      _ ≤ δ / 8 := herr
  -- the stability constant
  obtain ⟨Λ₀, hΛ₀⟩ : ∃ Λ : ℝ, Λ = sSup (Set.range
      (fun y : {y // y ∈ hyperrectangle a b} =>
        ∑ v ∈ nodeSet a b p m, |Lcoef a b p m (kap p m) v y|)) := ⟨_, rfl⟩
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin k) =>
      ∑ v ∈ nodeSet a b p m, |Lcoef a b p m (kap p m) v y| :=
    continuous_finsetSum _ fun v _ =>
      ((contDiff_Lcoef a b p hm (kap p m) v 0).continuous).abs
  have hbdd : BddAbove (Set.range (fun y : {y // y ∈ hyperrectangle a b} =>
      ∑ v ∈ nodeSet a b p m, |Lcoef a b p m (kap p m) v y|)) := by
    have h := (rect_compact a b).bddAbove_image hcont.continuousOn
    rwa [Set.image_eq_range] at h
  have hΛle : ∀ y ∈ hyperrectangle a b,
      ∑ v ∈ nodeSet a b p m, |Lcoef a b p m (kap p m) v y| ≤ Λ₀ := by
    intro y hy
    rw [hΛ₀]
    exact le_csSup hbdd ⟨⟨y, hy⟩, rfl⟩
  have hΛ1 : 1 ≤ Λ₀ := by
    have hy0 : pt a ∈ hyperrectangle a b := pt_mem_rect fun i => ⟨le_rfl, (hab i).le⟩
    calc (1 : ℝ) = |∑ v ∈ nodeSet a b p m, Lcoef a b p m (kap p m) v (pt a)| := by
          rw [sum_Lcoef hab p hm, abs_one]
      _ ≤ ∑ v ∈ nodeSet a b p m, |Lcoef a b p m (kap p m) v (pt a)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ Λ₀ := hΛle _ hy0
  have hΛpos : 0 < Λ₀ := lt_of_lt_of_le zero_lt_one hΛ1
  refine ⟨nodeSet a b p m, Lcoef a b p m (kap p m), Λ₀,
    fun v hv => nodeSet_mem hab p hm hv, ?_, ?_, hΛpos, hΛ₀, ?_⟩
  · -- the number of nodes
    have hcardR : ((nodeSet a b p m).card : ℝ) ≤ ((m : ℝ) * ((p : ℝ) + 1)) ^ k := by
      exact_mod_cast nodeSet_card a b p m
    have hB0 : 0 ≤ (L / δ) ^ (1 / ((p : ℝ) + β)) := Real.rpow_nonneg (div_nonneg hL hδ.le) _
    have hY0 : 0 ≤ D ^ k * (L / δ) ^ ((k : ℝ) / ((p : ℝ) + β)) :=
      mul_nonneg (pow_nonneg hD0.le k) (Real.rpow_nonneg (div_nonneg hL hδ.le) _)
    have hXk : ((8 * (taylorConst p β * K1 p ^ k)) ^ (1 / ((p : ℝ) + β)) *
        (D * (L / δ) ^ (1 / ((p : ℝ) + β)))) ^ k =
        ((8 * (taylorConst p β * K1 p ^ k)) ^ (1 / ((p : ℝ) + β))) ^ k *
          (D ^ k * (L / δ) ^ ((k : ℝ) / ((p : ℝ) + β))) := by
      rw [mul_pow, mul_pow]
      congr 2
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hL hδ.le)]
      congr 1
      field_simp
    have hX0 : 0 ≤ (8 * (taylorConst p β * K1 p ^ k)) ^ (1 / ((p : ℝ) + β)) *
        (D * (L / δ) ^ (1 / ((p : ℝ) + β))) := mul_nonneg hA0 (mul_nonneg hD0.le hB0)
    have hmk : (m : ℝ) ^ k ≤ 2 ^ k *
        (max 1 (((8 * (taylorConst p β * K1 p ^ k)) ^ (1 / ((p : ℝ) + β))) ^ k) *
          max 1 (D ^ k * (L / δ) ^ ((k : ℝ) / ((p : ℝ) + β)))) := by
      have h1 : (m : ℝ) ≤ 2 * max 1 ((8 * (taylorConst p β * K1 p ^ k)) ^ (1 / ((p : ℝ) + β)) *
          (D * (L / δ) ^ (1 / ((p : ℝ) + β)))) := by
        have h2 := le_max_left (1 : ℝ) ((8 * (taylorConst p β * K1 p ^ k)) ^
          (1 / ((p : ℝ) + β)) * (D * (L / δ) ^ (1 / ((p : ℝ) + β))))
        have h3 := le_max_right (1 : ℝ) ((8 * (taylorConst p β * K1 p ^ k)) ^
          (1 / ((p : ℝ) + β)) * (D * (L / δ) ^ (1 / ((p : ℝ) + β))))
        linarith
      refine (pow_le_pow_left₀ hmpos.le h1 k).trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases le_total ((8 * (taylorConst p β * K1 p ^ k)) ^ (1 / ((p : ℝ) + β)) *
          (D * (L / δ) ^ (1 / ((p : ℝ) + β)))) 1 with hX1 | hX1
      · rw [max_eq_left hX1, one_pow]
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ _ := mul_le_mul (le_max_left _ _) (le_max_left _ _) zero_le_one
              (le_trans zero_le_one (le_max_left _ _))
      · rw [max_eq_right hX1, hXk]
        exact mul_le_mul (le_max_right _ _) (le_max_right _ _) hY0
          (le_trans zero_le_one (le_max_left _ _))
    calc ((nodeSet a b p m).card : ℝ) ≤ ((m : ℝ) * ((p : ℝ) + 1)) ^ k := hcardR
      _ = ((p : ℝ) + 1) ^ k * (m : ℝ) ^ k := by
          rw [mul_pow]
          ring
      _ ≤ ((p : ℝ) + 1) ^ k * (2 ^ k *
            (max 1 (((8 * (taylorConst p β * K1 p ^ k)) ^ (1 / ((p : ℝ) + β))) ^ k) *
              max 1 (D ^ k * (L / δ) ^ ((k : ℝ) / ((p : ℝ) + β))))) :=
          mul_le_mul_of_nonneg_left hmk (by positivity)
      _ = ((p : ℝ) + 1) ^ k *
            (2 ^ k * max 1 (((8 * (taylorConst p β * K1 p ^ k)) ^ (1 / ((p : ℝ) + β))) ^ k)) *
            max 1 (D ^ k * (L / δ) ^ ((k : ℝ) / ((p : ℝ) + β))) := by ring
  · -- analyticity of the coefficient functions
    intro v _
    exact ⟨Set.univ, Set.subset_univ _, isOpen_univ,
      (contDiff_Lcoef a b p hm (kap p m) v _).contDiffOn⟩
  · -- reconstruction and approximate minimization
    intro f q hf _ τ hτ0 hτ vals hvals
    have hmain : ∀ y ∈ hyperrectangle a b,
        |(∑ v ∈ nodeSet a b p m, vals v * Lcoef a b p m (kap p m) v y) - f y| ≤ δ / 4 := by
      intro y hy
      have h1 := hrec f hf y hy
      have h2 : |∑ v ∈ nodeSet a b p m, (vals v - f v) * Lcoef a b p m (kap p m) v y| ≤
          δ / 8 := by
        calc |∑ v ∈ nodeSet a b p m, (vals v - f v) * Lcoef a b p m (kap p m) v y|
            ≤ ∑ v ∈ nodeSet a b p m, |(vals v - f v) * Lcoef a b p m (kap p m) v y| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ v ∈ nodeSet a b p m, τ * |Lcoef a b p m (kap p m) v y| := by
              refine Finset.sum_le_sum fun v hv => ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hvals v hv) (abs_nonneg _)
          _ = τ * ∑ v ∈ nodeSet a b p m, |Lcoef a b p m (kap p m) v y| := by
              rw [Finset.mul_sum]
          _ ≤ τ * Λ₀ := mul_le_mul_of_nonneg_left (hΛle y hy) hτ0
          _ ≤ δ / 8 := by
              have h8 : (0 : ℝ) < 8 * Λ₀ := by positivity
              have h9 := (le_div_iff₀ h8).mp hτ
              linarith
      have h3 : (∑ v ∈ nodeSet a b p m, vals v * Lcoef a b p m (kap p m) v y) - f y =
          (∑ v ∈ nodeSet a b p m, (vals v - f v) * Lcoef a b p m (kap p m) v y) +
            ((∑ v ∈ nodeSet a b p m, f v * Lcoef a b p m (kap p m) v y) - f y) := by
        rw [← add_sub_assoc, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun v _ => ?_
        ring
      rw [h3]
      exact (abs_add_le _ _).trans (by linarith)
    refine ⟨hmain, fun yhat hyhat hmin y hy => ?_⟩
    have h1 := abs_le.mp (hmain yhat hyhat)
    have h2 := abs_le.mp (hmain y hy)
    have h3 := hmin y hy
    linarith
