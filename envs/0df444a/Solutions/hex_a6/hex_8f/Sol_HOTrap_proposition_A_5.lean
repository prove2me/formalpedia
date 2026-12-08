-- Prove2me | solution 1 for HOTrap.proposition_A_5
-- status  : ACCEPTED   (prove)
-- author  : @Huanjian Zhou
-- created : 2026-12-08T08:48:02.906618+00:00
-- url     : https://prove2.me/submissions/5b484e5b-4075-47c7-8f5b-5bf6a69c9dd8

import Mathlib
import Definitions.hex_a0.hex_23.Def_HOTrap_HolderNear
import Definitions.hex_6a.hex_25.Def_HOTrap_LocalReconstruction
import Definitions.hex_88.hex_9a.Def_HOTrap_taylorPoly
import Theorems.hex_61.hex_f3.Thm_HOTrap_lemma_A_3

/-!
# Proposition A.5 (local polynomial reconstruction)

Zhou–Sugiyama–Suzuki, *Finding Stationary Points under Higher-Order Smoothness: Trapping Algorithms
and First-Order Lower Bounds*, arXiv:2610.02791, Proposition A.5.

The node sets are contractions `c + s · A_j` of the simplex lattice
`A_j = {α ∈ ℕ^d : |α| ≤ j}`. The Lagrange basis of the lattice is explicit, which gives unisolvence
by a dimension count, and it has polynomial growth, which makes the two weighted stability sums
small for small `s`. The error bounds then follow from the Hölder Taylor remainder (Lemma A.3) and
the reproduction of the Taylor polynomial by interpolation.
-/

universe u

namespace HOTrap.LocalRecon

open Set Filter Topology

variable {d : ℕ}

/-! ### The index set `A_j` of multi-indices of total degree at most `j` -/

/-- Multi-indices `α ∈ ℕ^d` with `|α| ≤ j`. -/
noncomputable def idx (d j : ℕ) : Finset (Fin d →₀ ℕ) :=
  (Finset.range (j + 1)).biUnion fun k => (Finset.univ : Finset (Fin d)).finsuppAntidiag k

theorem mem_idx {j : ℕ} {α : Fin d →₀ ℕ} : α ∈ idx d j ↔ ∑ i, α i ≤ j := by
  simp [idx]

theorem sum_choose (d j : ℕ) :
    ∑ k ∈ Finset.range (j + 1), (d + k - 1).choose k = (d + j).choose j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    have h : d + (j + 1) - 1 = d + j := by omega
    rw [h, ← Nat.add_assoc, Nat.choose_succ_succ]

/-- `|A_j| = (d+j choose j)`. -/
theorem card_idx (d j : ℕ) : (idx d j).card = (d + j).choose j := by
  classical
  unfold idx
  rw [Finset.card_biUnion]
  · rw [← sum_choose d j]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin]
  · intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun α ha hb => ?_
    rw [Finset.mem_finsuppAntidiag] at ha hb
    exact hab (ha.1.symm.trans hb.1)

theorem idx_mono (d j : ℕ) : idx d j ⊆ idx d (j + 1) :=
  fun _ h => mem_idx.mpr ((mem_idx.mp h).trans (Nat.le_succ j))

theorem zero_mem_idx (d j : ℕ) : (0 : Fin d →₀ ℕ) ∈ idx d j := mem_idx.mpr (by simp)

theorem idx_zero (d : ℕ) : idx d 0 = {0} := by
  ext α
  rw [mem_idx, Finset.mem_singleton]
  constructor
  · intro h
    ext i
    have h1 : α i ≤ ∑ i, α i :=
      Finset.single_le_sum (f := fun i => α i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simpa using Nat.le_zero.mp (h1.trans h)
  · rintro rfl
    simp

/-! ### Lattice points -/

/-- The lattice point of a multi-index. -/
noncomputable def vec (α : Fin d →₀ ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => (α i : ℝ)

@[simp] theorem vec_apply (α : Fin d →₀ ℕ) (i : Fin d) : vec α i = (α i : ℝ) := rfl

theorem vec_zero : vec (0 : Fin d →₀ ℕ) = 0 := by
  ext i
  simp

theorem sum_vec (α : Fin d →₀ ℕ) : ∑ i, vec α i = ((∑ i, α i : ℕ) : ℝ) := by
  push_cast
  rfl

theorem norm_le_sum_abs (u : EuclideanSpace ℝ (Fin d)) : ‖u‖ ≤ ∑ a, |u a| := by
  classical
  have hu : u = ∑ a : Fin d, u a • EuclideanSpace.single a (1 : ℝ) := by
    ext b
    simp [Pi.single_apply]
  calc ‖u‖ = ‖∑ a : Fin d, u a • EuclideanSpace.single a (1 : ℝ)‖ := by rw [← hu]
    _ ≤ ∑ a, ‖u a • EuclideanSpace.single a (1 : ℝ)‖ := norm_sum_le _ _
    _ = ∑ a, |u a| := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        simp

theorem norm_vec_le {j : ℕ} {α : Fin d →₀ ℕ} (hα : α ∈ idx d j) : ‖vec α‖ ≤ j := by
  calc ‖vec α‖ ≤ ∑ a, |vec α a| := norm_le_sum_abs _
    _ = ((∑ a, α a : ℕ) : ℝ) := by
        push_cast
        exact Finset.sum_congr rfl fun a _ => by simp
    _ ≤ j := by exact_mod_cast mem_idx.mp hα

theorem node_inj (c : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : s ≠ 0) :
    Function.Injective fun α : Fin d →₀ ℕ => c + s • vec α := by
  intro α γ h
  have h1 : s • vec α = s • vec γ := add_left_cancel h
  have h2 : vec α = vec γ := smul_right_injective _ hs h1
  ext i
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v i) h2
  simpa using h3

/-! ### The Lagrange functions of the lattice -/

/-- The Lagrange function of the lattice point `α` among the points of total degree at most `j`,
in reference coordinates. -/
noncomputable def lagFun (j : ℕ) (α : Fin d →₀ ℕ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∏ i : Fin d, ∏ k ∈ Finset.range (α i), ((α i : ℝ) - k)⁻¹ * (w i - k)) *
    ∏ k ∈ Finset.Ioc (∑ i, α i) j, ((k : ℝ) - ((∑ i, α i : ℕ) : ℝ))⁻¹ * ((k : ℝ) - ∑ i, w i)

theorem lagFun_self (j : ℕ) (α : Fin d →₀ ℕ) : lagFun j α (vec α) = 1 := by
  unfold lagFun
  rw [sum_vec]
  have h1 : ∏ i : Fin d, ∏ k ∈ Finset.range (α i), ((α i : ℝ) - k)⁻¹ * (vec α i - k) = 1 := by
    refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun k hk => ?_
    have hk' : (k : ℝ) < α i := by exact_mod_cast Finset.mem_range.mp hk
    rw [vec_apply]
    exact inv_mul_cancel₀ (sub_pos.mpr hk').ne'
  have h2 : ∏ k ∈ Finset.Ioc (∑ i, α i) j,
      ((k : ℝ) - ((∑ i, α i : ℕ) : ℝ))⁻¹ * ((k : ℝ) - ((∑ i, α i : ℕ) : ℝ)) = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    have hk' : ((∑ i, α i : ℕ) : ℝ) < k := by exact_mod_cast (Finset.mem_Ioc.mp hk).1
    exact inv_mul_cancel₀ (sub_pos.mpr hk').ne'
  rw [h1, h2, one_mul]

theorem lagFun_ne {j : ℕ} {α γ : Fin d →₀ ℕ} (hγ : γ ∈ idx d j) (h : α ≠ γ) :
    lagFun j α (vec γ) = 0 := by
  unfold lagFun
  by_cases hlt : ∃ i, γ i < α i
  · obtain ⟨i, hi⟩ := hlt
    have h0 : ∏ i : Fin d, ∏ k ∈ Finset.range (α i), ((α i : ℝ) - k)⁻¹ * (vec γ i - k) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      refine Finset.prod_eq_zero (Finset.mem_range.mpr hi) ?_
      rw [vec_apply, sub_self, mul_zero]
    rw [h0, zero_mul]
  · push Not at hlt
    have hne : ∃ i, α i ≠ γ i := by
      by_contra hcon
      push Not at hcon
      exact h (Finsupp.ext hcon)
    obtain ⟨i, hi⟩ := hne
    have hsum : ∑ i, α i < ∑ i, γ i :=
      Finset.sum_lt_sum (fun i _ => hlt i) ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hlt i) hi⟩
    have h0 : ∏ k ∈ Finset.Ioc (∑ i, α i) j,
        ((k : ℝ) - ((∑ i, α i : ℕ) : ℝ))⁻¹ * ((k : ℝ) - ∑ i, vec γ i) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_Ioc.mpr ⟨hsum, mem_idx.mp hγ⟩) ?_
      rw [sum_vec, sub_self, mul_zero]
    rw [h0, mul_zero]

/-- The polynomial whose evaluation is the Lagrange function in physical coordinates
`y = c + s w`. -/
noncomputable def lagPoly (c : EuclideanSpace ℝ (Fin d)) (s : ℝ) (j : ℕ) (α : Fin d →₀ ℕ) :
    MvPolynomial (Fin d) ℝ :=
  (∏ i : Fin d, ∏ k ∈ Finset.range (α i),
      MvPolynomial.C (((α i : ℝ) - k)⁻¹ * s⁻¹) *
        (MvPolynomial.X i - MvPolynomial.C (c i + s * k))) *
    ∏ k ∈ Finset.Ioc (∑ i, α i) j,
      MvPolynomial.C (((k : ℝ) - ((∑ i, α i : ℕ) : ℝ))⁻¹ * s⁻¹) *
        (MvPolynomial.C (s * k + ∑ i, c i) - ∑ i, MvPolynomial.X i)

theorem polyEval_lagPoly (c : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : s ≠ 0) (j : ℕ)
    (α : Fin d →₀ ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    polyEval d (lagPoly c s j α) y = lagFun j α (s⁻¹ • (y - c)) := by
  unfold lagPoly lagFun
  show MvPolynomial.eval (fun i => y i) _ = _
  rw [map_mul, map_prod, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul]
    have h1 : s⁻¹ * (y i - (c i + s * k)) = s⁻¹ * (y i - c i) - k := by
      field_simp
      ring
    rw [mul_assoc, h1]
  · refine Finset.prod_congr rfl fun k _ => ?_
    simp only [map_mul, map_sub, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    have h1 : s⁻¹ * (s * k + ∑ i, c i - ∑ i, y i) = k - ∑ i, s⁻¹ * (y i - c i) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      field_simp
      ring
    rw [mul_assoc, h1]

theorem lagPoly_totalDegree (c : EuclideanSpace ℝ (Fin d)) (s : ℝ) {j : ℕ} {α : Fin d →₀ ℕ}
    (hα : α ∈ idx d j) : (lagPoly c s j α).totalDegree ≤ j := by
  unfold lagPoly
  have hα' := mem_idx.mp hα
  have hf1 : ∀ (i : Fin d) (a b : ℝ),
      (MvPolynomial.C a * (MvPolynomial.X i - MvPolynomial.C b) :
        MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 := by
    intro i a b
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_sub_C_le _ _).trans (MvPolynomial.totalDegree_X _).le
  have hf2 : ∀ a b : ℝ,
      (MvPolynomial.C a * (MvPolynomial.C b - ∑ i, MvPolynomial.X i) :
        MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 := by
    intro a b
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_C]
      exact Nat.zero_le 1
    · exact MvPolynomial.totalDegree_finsetSum_le fun i _ => (MvPolynomial.totalDegree_X i).le
  have h1 : (∏ i : Fin d, ∏ k ∈ Finset.range (α i),
      MvPolynomial.C (((α i : ℝ) - k)⁻¹ * s⁻¹) *
        (MvPolynomial.X i - MvPolynomial.C (c i + s * k)) :
        MvPolynomial (Fin d) ℝ).totalDegree ≤ ∑ i, α i := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => hf1 i _ _).trans ?_
    simp
  have h2 : (∏ k ∈ Finset.Ioc (∑ i, α i) j,
      MvPolynomial.C (((k : ℝ) - ((∑ i, α i : ℕ) : ℝ))⁻¹ * s⁻¹) *
        (MvPolynomial.C (s * k + ∑ i, c i) - ∑ i, MvPolynomial.X i) :
        MvPolynomial (Fin d) ℝ).totalDegree ≤ j - ∑ i, α i := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => hf2 _ _).trans ?_
    simp
  refine (MvPolynomial.totalDegree_mul _ _).trans ((add_le_add h1 h2).trans ?_)
  omega

/-! ### Polynomial growth -/

/-- A differentiable function whose values grow at most like `R ^ n`, and whose derivative grows at
most like `R ^ (n - 1)`, on the ball of radius `R ≥ 1`. -/
def Growth (n : ℕ) (q : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Differentiable ℝ q ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 1 ≤ R → ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ R →
    |q w| ≤ K * R ^ n ∧ ‖fderiv ℝ q w‖ * R ≤ K * R ^ n

theorem growth_affine (φ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (b : ℝ) :
    Growth 1 (fun w => φ w + b) := by
  refine ⟨φ.differentiable.add_const b, ‖φ‖ + |b|, by positivity, fun R hR w hw => ?_⟩
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  rw [pow_one]
  constructor
  · have h1 : |φ w| ≤ ‖φ‖ * R := by
      rw [← Real.norm_eq_abs]
      exact (φ.le_opNorm w).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
    have h2 : |b| ≤ |b| * R := le_mul_of_one_le_right (abs_nonneg _) hR
    calc |φ w + b| ≤ |φ w| + |b| := abs_add_le _ _
      _ ≤ ‖φ‖ * R + |b| * R := add_le_add h1 h2
      _ = (‖φ‖ + |b|) * R := by ring
  · have hfd : fderiv ℝ (fun w => φ w + b) w = φ := by
      rw [fderiv_add_const]
      exact φ.fderiv
    rw [hfd]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) hR0

theorem Growth.mul {m n : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Growth m f)
    (hg : Growth n g) : Growth (m + n) (fun w => f w * g w) := by
  obtain ⟨hfd, Kf, hKf, hf⟩ := hf
  obtain ⟨hgd, Kg, hKg, hg⟩ := hg
  refine ⟨hfd.mul hgd, 2 * Kf * Kg, by positivity, fun R hR w hw => ?_⟩
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  obtain ⟨hf1, hf2⟩ := hf R hR w hw
  obtain ⟨hg1, hg2⟩ := hg R hR w hw
  have hRm : 0 ≤ R ^ m := pow_nonneg hR0 m
  have hRn : 0 ≤ R ^ n := pow_nonneg hR0 n
  have hKm : 0 ≤ Kf * R ^ m := mul_nonneg hKf hRm
  have hKn : 0 ≤ Kg * R ^ n := mul_nonneg hKg hRn
  constructor
  · rw [abs_mul, pow_add]
    calc |f w| * |g w| ≤ (Kf * R ^ m) * (Kg * R ^ n) := mul_le_mul hf1 hg1 (abs_nonneg _) hKm
      _ ≤ 2 * Kf * Kg * (R ^ m * R ^ n) := by nlinarith [mul_nonneg hKm hKn]
  · have hfd' : fderiv ℝ (fun w => f w * g w) w = f w • fderiv ℝ g w + g w • fderiv ℝ f w :=
      ((hfd w).hasFDerivAt.mul (hgd w).hasFDerivAt).fderiv
    rw [hfd', pow_add]
    calc ‖f w • fderiv ℝ g w + g w • fderiv ℝ f w‖ * R
        ≤ (|f w| * ‖fderiv ℝ g w‖ + |g w| * ‖fderiv ℝ f w‖) * R := by
          refine mul_le_mul_of_nonneg_right ?_ hR0
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ = |f w| * (‖fderiv ℝ g w‖ * R) + |g w| * (‖fderiv ℝ f w‖ * R) := by ring
      _ ≤ (Kf * R ^ m) * (Kg * R ^ n) + (Kg * R ^ n) * (Kf * R ^ m) :=
          add_le_add
            (mul_le_mul hf1 hg2 (mul_nonneg (norm_nonneg _) hR0) hKm)
            (mul_le_mul hg1 hf2 (mul_nonneg (norm_nonneg _) hR0) hKn)
      _ = 2 * Kf * Kg * (R ^ m * R ^ n) := by ring

theorem growth_one : Growth 0 (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)) := by
  refine ⟨differentiable_const _, 1, zero_le_one, fun R _ w _ => ?_⟩
  simp

theorem growth_prod {ι : Type*} (s : Finset ι) (n : ι → ℕ)
    (f : ι → EuclideanSpace ℝ (Fin d) → ℝ) (h : ∀ k ∈ s, Growth (n k) (f k)) :
    Growth (∑ k ∈ s, n k) (fun w => ∏ k ∈ s, f k w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using growth_one (d := d)
  | insert a s ha ih =>
    have h1 : (fun w => ∏ k ∈ insert a s, f k w) = fun w => f a w * ∏ k ∈ s, f k w := by
      funext w
      rw [Finset.prod_insert ha]
    rw [h1, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem growth_prod_one {ι : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (h : ∀ k ∈ s, Growth 1 (f k)) : Growth s.card (fun w => ∏ k ∈ s, f k w) := by
  have h1 := growth_prod s (fun _ => 1) f h
  simpa using h1

theorem lagFun_growth {j : ℕ} {α : Fin d →₀ ℕ} (hα : α ∈ idx d j) : Growth j (lagFun j α) := by
  have hα' := mem_idx.mp hα
  have h1 : Growth (∑ i, α i) (fun w : EuclideanSpace ℝ (Fin d) =>
      ∏ i : Fin d, ∏ k ∈ Finset.range (α i), ((α i : ℝ) - k)⁻¹ * (w i - k)) := by
    refine growth_prod Finset.univ (fun i => α i) _ fun i _ => ?_
    have h0 := growth_prod_one (Finset.range (α i))
      (fun k (w : EuclideanSpace ℝ (Fin d)) => ((α i : ℝ) - k)⁻¹ * (w i - k)) fun k _ => ?_
    · simpa using h0
    · have he : (fun w : EuclideanSpace ℝ (Fin d) => ((α i : ℝ) - k)⁻¹ * (w i - k)) =
          fun w => ((((α i : ℝ) - k)⁻¹) •
            (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) w +
              (-(((α i : ℝ) - k)⁻¹ * k)) := by
        funext w
        simp
        ring
      rw [he]
      exact growth_affine _ _
  have h2 : Growth (j - ∑ i, α i) (fun w : EuclideanSpace ℝ (Fin d) =>
      ∏ k ∈ Finset.Ioc (∑ i, α i) j,
        ((k : ℝ) - ((∑ i, α i : ℕ) : ℝ))⁻¹ * ((k : ℝ) - ∑ i, w i)) := by
    have h0 := growth_prod_one (Finset.Ioc (∑ i, α i) j)
      (fun k (w : EuclideanSpace ℝ (Fin d)) =>
        ((k : ℝ) - ((∑ i, α i : ℕ) : ℝ))⁻¹ * ((k : ℝ) - ∑ i, w i)) fun k _ => ?_
    · simpa using h0
    · have he : (fun w : EuclideanSpace ℝ (Fin d) =>
          ((k : ℝ) - ((∑ i, α i : ℕ) : ℝ))⁻¹ * ((k : ℝ) - ∑ i, w i)) =
          fun w => ((-((k : ℝ) - ((∑ i, α i : ℕ) : ℝ))⁻¹) •
            ∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) w +
              ((k : ℝ) - ((∑ i, α i : ℕ) : ℝ))⁻¹ * k := by
        funext w
        simp
        ring
      rw [he]
      exact growth_affine _ _
  have h3 := h1.mul h2
  rw [Nat.add_sub_of_le hα'] at h3
  exact h3

/-- A growth constant that serves all Lagrange functions of degree `j`. -/
theorem exists_uniform_growth (d j : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ α ∈ idx d j, ∀ R : ℝ, 1 ≤ R → ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ R →
      |lagFun j α w| ≤ K * R ^ j ∧ ‖fderiv ℝ (lagFun j α) w‖ * R ≤ K * R ^ j := by
  classical
  have h : ∀ α : Fin d →₀ ℕ, ∃ K : ℝ, 0 ≤ K ∧ (α ∈ idx d j → ∀ R : ℝ, 1 ≤ R →
      ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ R →
      |lagFun j α w| ≤ K * R ^ j ∧ ‖fderiv ℝ (lagFun j α) w‖ * R ≤ K * R ^ j) := by
    intro α
    by_cases hα : α ∈ idx d j
    · obtain ⟨_, K, hK0, hK⟩ := lagFun_growth hα
      exact ⟨K, hK0, fun _ => hK⟩
    · exact ⟨0, le_rfl, fun h => absurd h hα⟩
  choose K hK0 hK using h
  refine ⟨∑ α ∈ idx d j, K α, Finset.sum_nonneg fun α _ => hK0 α, fun α hα R hR w hw => ?_⟩
  have hle : K α ≤ ∑ α ∈ idx d j, K α := Finset.single_le_sum (fun a _ => hK0 a) hα
  obtain ⟨h1, h2⟩ := hK α hα R hR w hw
  have hRj : 0 ≤ R ^ j := pow_nonneg (zero_le_one.trans hR) j
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hle hRj),
    h2.trans (mul_le_mul_of_nonneg_right hle hRj)⟩

/-! ### Dimension and unisolvence -/

theorem polyLE_le_span (d j : ℕ) :
    PolyLE d j ≤ Submodule.span ℝ
      (Set.range fun m : idx d j => polyEval d (MvPolynomial.monomial m.1 (1 : ℝ))) := by
  intro φ hφ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.mp hφ
  rw [MvPolynomial.mem_restrictTotalDegree] at hP
  rw [← MvPolynomial.support_sum_monomial_coeff P, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hmon : MvPolynomial.monomial m (MvPolynomial.coeff m P) =
      MvPolynomial.coeff m P • MvPolynomial.monomial m (1 : ℝ) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmon, map_smul]
  have hm' : m ∈ idx d j := by
    refine mem_idx.mpr ?_
    have h := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    exact h.trans hP
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨m, hm'⟩, rfl⟩)

theorem finiteDimensional_polyLE (d j : ℕ) : FiniteDimensional ℝ (PolyLE d j) := by
  have : FiniteDimensional ℝ (Submodule.span ℝ
      (Set.range fun m : idx d j => polyEval d (MvPolynomial.monomial m.1 (1 : ℝ)))) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  exact Submodule.finiteDimensional_of_le (polyLE_le_span d j)

theorem finrank_polyLE_le (d j : ℕ) : Module.finrank ℝ (PolyLE d j) ≤ (idx d j).card := by
  have hfd : FiniteDimensional ℝ (Submodule.span ℝ
      (Set.range fun m : idx d j => polyEval d (MvPolynomial.monomial m.1 (1 : ℝ)))) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  calc Module.finrank ℝ (PolyLE d j)
      ≤ Module.finrank ℝ (Submodule.span ℝ
          (Set.range fun m : idx d j => polyEval d (MvPolynomial.monomial m.1 (1 : ℝ)))) :=
        Submodule.finrank_mono (polyLE_le_span d j)
    _ ≤ Fintype.card (idx d j) := finrank_range_le_card _
    _ = (idx d j).card := Fintype.card_coe _

/-- Nodes that carry a Lagrange basis of a space of dimension at most their number are
unisolvent. -/
theorem unisolvent_of_lagrange {ι : Type*} [Fintype ι]
    {Q : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)} [FiniteDimensional ℝ Q]
    {z : ι → EuclideanSpace ℝ (Fin d)} {ℓ : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hℓ : IsLagrangeBasis Q z ℓ) (hdim : Module.finrank ℝ Q ≤ Fintype.card ι) :
    IsUnisolvent Q z := by
  classical
  obtain ⟨hmem, hone, hzero⟩ := hℓ
  let ev : Q →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun q i => (q : EuclideanSpace ℝ (Fin d) → ℝ) (z i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective ev := by
    intro v
    refine ⟨⟨∑ i, v i • ℓ i, Q.sum_mem fun i _ => Q.smul_mem _ (hmem i)⟩, ?_⟩
    funext k
    show (∑ i, v i • ℓ i) (z k) = v k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp [hone k]
    · intro i _ hik
      simp [hzero i k hik]
    · intro h
      exact absurd (Finset.mem_univ k) h
  have hfin : Module.finrank ℝ Q = Module.finrank ℝ (ι → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card]
    refine le_antisymm hdim ?_
    have h := LinearMap.finrank_le_finrank_of_surjective hsurj
    rwa [Module.finrank_fintype_fun_eq_card] at h
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj, hsurj⟩

/-! ### The contracted node sets -/

/-- The node set `c + s · A_j`. -/
noncomputable def nodes (c : EuclideanSpace ℝ (Fin d)) (s : ℝ) (j : ℕ) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  (idx d j).image fun α => c + s • vec α

/-- The multi-index of a node. -/
noncomputable def expo (c : EuclideanSpace ℝ (Fin d)) (s : ℝ) (j : ℕ) (x : nodes c s j) :
    Fin d →₀ ℕ :=
  Classical.choose (Finset.mem_image.mp x.2)

theorem expo_spec (c : EuclideanSpace ℝ (Fin d)) (s : ℝ) (j : ℕ) (x : nodes c s j) :
    expo c s j x ∈ idx d j ∧ c + s • vec (expo c s j x) = x.1 :=
  Classical.choose_spec (Finset.mem_image.mp x.2)

/-- The Lagrange basis of the node set, in physical coordinates. -/
noncomputable def lag (c : EuclideanSpace ℝ (Fin d)) (s : ℝ) (j : ℕ) (x : nodes c s j) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  fun y => lagFun j (expo c s j x) (s⁻¹ • (y - c))

theorem nodes_card (c : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : s ≠ 0) (j : ℕ) :
    (nodes c s j).card = (d + j).choose j := by
  rw [nodes, Finset.card_image_of_injective _ (node_inj c hs), card_idx]

theorem nodes_mono (c : EuclideanSpace ℝ (Fin d)) (s : ℝ) (j : ℕ) :
    nodes c s j ⊆ nodes c s (j + 1) :=
  Finset.image_subset_image (idx_mono d j)

theorem nodes_zero (c : EuclideanSpace ℝ (Fin d)) (s : ℝ) : nodes c s 0 = {c} := by
  rw [nodes, idx_zero, Finset.image_singleton, vec_zero, smul_zero, add_zero]

theorem center_mem (c : EuclideanSpace ℝ (Fin d)) (s : ℝ) (j : ℕ) : c ∈ nodes c s j :=
  Finset.mem_image.mpr ⟨0, zero_mem_idx d j, by rw [vec_zero, smul_zero, add_zero]⟩

theorem lag_mem (c : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : s ≠ 0) (j : ℕ) (x : nodes c s j) :
    lag c s j x ∈ PolyLE d j := by
  refine Submodule.mem_map.mpr ⟨lagPoly c s j (expo c s j x), ?_, ?_⟩
  · exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
      (lagPoly_totalDegree c s (expo_spec c s j x).1)
  · funext y
    exact polyEval_lagPoly c hs j _ y

theorem scaled_node (c : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : s ≠ 0) (j : ℕ)
    (x : nodes c s j) : s⁻¹ • ((x : EuclideanSpace ℝ (Fin d)) - c) = vec (expo c s j x) := by
  rw [← (expo_spec c s j x).2, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs, one_smul]

theorem lag_isLagrange (c : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : s ≠ 0) (j : ℕ) :
    IsLagrangeBasis (PolyLE d j) (Subtype.val : nodes c s j → EuclideanSpace ℝ (Fin d))
      (lag c s j) := by
  refine ⟨lag_mem c hs j, fun x => ?_, fun x x' hxx' => ?_⟩
  · show lagFun j _ (s⁻¹ • ((x : EuclideanSpace ℝ (Fin d)) - c)) = 1
    rw [scaled_node c hs j x]
    exact lagFun_self j _
  · show lagFun j _ (s⁻¹ • ((x' : EuclideanSpace ℝ (Fin d)) - c)) = 0
    rw [scaled_node c hs j x']
    refine lagFun_ne (expo_spec c s j x').1 fun h => hxx' ?_
    apply Subtype.ext
    rw [← (expo_spec c s j x).2, ← (expo_spec c s j x').2, h]

theorem nodes_unisolvent (c : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : s ≠ 0) (j : ℕ) :
    IsUnisolvent (PolyLE d j) (Subtype.val : nodes c s j → EuclideanSpace ℝ (Fin d)) := by
  have : FiniteDimensional ℝ (PolyLE d j) := finiteDimensional_polyLE d j
  refine unisolvent_of_lagrange (lag_isLagrange c hs j) ?_
  rw [Fintype.card_coe, nodes_card c hs j, ← card_idx]
  exact finrank_polyLE_le d j

theorem norm_node_sub_le (c : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : 0 ≤ s) (j : ℕ)
    (x : nodes c s j) : ‖(x : EuclideanSpace ℝ (Fin d)) - c‖ ≤ s * j := by
  rw [← (expo_spec c s j x).2, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
  exact mul_le_mul_of_nonneg_left (norm_vec_le (expo_spec c s j x).1) hs

end HOTrap.LocalRecon

namespace HOTrap.LocalRecon

open Set Filter Topology

variable {d : ℕ}

/-! ### Polynomial functions and polynomial maps -/

/-- Polynomial functions on `ℝ^d` are differentiable. -/
lemma differentiable_polyEval (P : MvPolynomial (Fin d) ℝ) : Differentiable ℝ (polyEval d P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : polyEval d (MvPolynomial.C a) = fun _ => a := by
      funext y
      simp [polyEval]
    rw [h]
    exact differentiable_const a
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    have h : polyEval d (p * MvPolynomial.X i) =
        fun y => polyEval d p y * (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) y := by
      funext y
      simp [polyEval]
    rw [h]
    exact hp.mul (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).differentiable

lemma differentiable_of_mem_polyLE {p : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : φ ∈ PolyLE d p) : Differentiable ℝ φ := by
  obtain ⟨P, -, rfl⟩ := Submodule.mem_map.mp hφ
  exact differentiable_polyEval P

/-- The norm of the gradient is the norm of the derivative. -/
lemma norm_gradient_eq (f : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient f y‖ = ‖fderiv ℝ f y‖ := by
  unfold gradient
  exact LinearIsometryEquiv.norm_map _ _

/-- Interpolation reproduces every element of `Q`: `φ = ∑ᵢ φ(zᵢ) ℓᵢ`. -/
lemma reproduce {ι : Type*} [Fintype ι] {Q : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    {z : ι → EuclideanSpace ℝ (Fin d)} (huni : IsUnisolvent Q z)
    {ℓ : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : IsLagrangeBasis Q z ℓ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : φ ∈ Q) (y : EuclideanSpace ℝ (Fin d)) :
    φ y = ∑ i, φ (z i) * ℓ i y := by
  classical
  obtain ⟨hmem, hone, hzero⟩ := hℓ
  have hsum : (∑ i, φ (z i) • ℓ i) ∈ Q :=
    Q.sum_mem fun i _ => Q.smul_mem _ (hmem i)
  have hval : ∀ w, (∑ i, φ (z i) • ℓ i) w = ∑ i, φ (z i) * ℓ i w := by
    intro w
    simp [Finset.sum_apply]
  have heq : (⟨φ, hφ⟩ : Q) = ⟨∑ i, φ (z i) • ℓ i, hsum⟩ := by
    apply huni.1
    funext k
    show φ (z k) = (∑ i, φ (z i) • ℓ i) (z k)
    rw [hval, Finset.sum_eq_single k]
    · rw [hone k, mul_one]
    · intro i _ hik
      rw [hzero i k hik, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ k) h
  have h2 : φ = ∑ i, φ (z i) • ℓ i := congrArg Subtype.val heq
  calc φ y = (∑ i, φ (z i) • ℓ i) y := by rw [← h2]
    _ = ∑ i, φ (z i) * ℓ i y := hval y

/-- Interpolation reproduces every polynomial map with components in `Q`. -/
lemma polyMap_reproduce {ι : Type*} [Fintype ι] {G : Type u} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {Q : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    {z : ι → EuclideanSpace ℝ (Fin d)} (huni : IsUnisolvent Q z)
    {ℓ : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : IsLagrangeBasis Q z ℓ)
    {T : EuclideanSpace ℝ (Fin d) → G} (hT : IsPolyMap Q T) (y : EuclideanSpace ℝ (Fin d)) :
    T y = ∑ i, ℓ i y • T (z i) := by
  obtain ⟨m, φ, g, hφ, rfl⟩ := hT
  have h : ∀ k, φ k y • g k = ∑ i, ℓ i y • (φ k (z i) • g k) := by
    intro k
    rw [reproduce huni hℓ (hφ k) y, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, mul_comm]
  show ∑ k, φ k y • g k = ∑ i, ℓ i y • ∑ k, φ k (z i) • g k
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]

/-- The error identity `I = T + ∑ᵢ ℓᵢ eᵢ` with `eᵢ = F̃ᵢ − T(zᵢ)`. -/
lemma interpolant_eq {ι : Type*} [Fintype ι] {G : Type u} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {Q : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    {z : ι → EuclideanSpace ℝ (Fin d)} (huni : IsUnisolvent Q z)
    {ℓ : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : IsLagrangeBasis Q z ℓ)
    {T : EuclideanSpace ℝ (Fin d) → G} (hT : IsPolyMap Q T) (Ft : ι → G)
    (y : EuclideanSpace ℝ (Fin d)) :
    interpolant ℓ Ft y = T y + ∑ i, ℓ i y • (Ft i - T (z i)) := by
  rw [polyMap_reproduce huni hℓ hT y]
  unfold interpolant
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_add]
  congr 1
  abel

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

lemma taylorConst_le_pred {p : ℕ} (hp : 1 ≤ p) {β : ℝ} (hβ0 : 0 < β) :
    taylorConst p β ≤ taylorConst (p - 1) β := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  unfold taylorConst
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ q + 1)]
  have h1 : (β + ((q + 1 : ℕ) : ℝ))⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    push_cast
    linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have h0 : 0 ≤ ∏ i ∈ Finset.Icc 1 q, (β + (i : ℝ))⁻¹ :=
    Finset.prod_nonneg fun i _ => inv_nonneg.mpr (by positivity)
  exact mul_le_of_le_one_right h0 h1

/-! ### The reconstruction bounds from the two weighted stability sums -/

/-- **Eq. (58) from the weighted stability sums.** If the nodal weights `‖zᵢ − c‖^{p+β}` are small
against the Lagrange basis on `S`, the interpolant satisfies the two bounds of Proposition A.5. -/
theorem recon_bounds {ι : Type*} [Fintype ι] {G : Type u} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] {p : ℕ} (hp : 1 ≤ p) (β L : ℝ) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hL : 0 ≤ L) (S : Set (EuclideanSpace ℝ (Fin d))) (hSv : Convex ℝ S)
    (c : EuclideanSpace ℝ (Fin d)) (hcS : c ∈ S) (ρ : ℝ) (hρ : ∀ y ∈ S, ‖y - c‖ ≤ ρ)
    {z : ι → EuclideanSpace ℝ (Fin d)} (hz : ∀ i, z i ∈ S) (huni : IsUnisolvent (PolyLE d p) z)
    {ℓ : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : IsLagrangeBasis (PolyLE d p) z ℓ)
    (hK0 : ∀ y ∈ S, ∑ i, |ℓ i y| * ‖z i - c‖ ^ ((p : ℝ) + β) ≤ 1 / 2 * ρ ^ ((p : ℝ) + β))
    (hK1 : ∀ y ∈ S, ∑ i, ‖gradient (ℓ i) y‖ * ‖z i - c‖ ^ ((p : ℝ) + β) ≤
      1 / 2 * ρ ^ (((p - 1 : ℕ) : ℝ) + β))
    (F : EuclideanSpace ℝ (Fin d) → G) (hF : HolderNear S p β L F) (Ft : ι → G) (τ : ℝ)
    (hτ : 0 ≤ τ) (hFt : ∀ i, ‖Ft i - F (z i)‖ ≤ τ) (Λ₀ Λ₁ : ℝ)
    (hΛ₀ : ∀ y ∈ S, ∑ i, |ℓ i y| ≤ Λ₀) (hΛ₁ : ∀ y ∈ S, ∑ i, ‖gradient (ℓ i) y‖ ≤ Λ₁) :
    (∀ y ∈ S, ‖interpolant ℓ Ft y - F y‖ ≤
        3 / 2 * taylorConst p β * L * ρ ^ ((p : ℝ) + β) + Λ₀ * τ) ∧
      (∀ y ∈ S, ‖fderiv ℝ (fun w => interpolant ℓ Ft w - F w) y‖ ≤
        3 / 2 * taylorConst (p - 1) β * L * ρ ^ (((p - 1 : ℕ) : ℝ) + β) + Λ₁ * τ) := by
  have hρ0 : 0 ≤ ρ := by simpa using hρ c hcS
  have ha0 : 0 ≤ taylorConst p β := taylorConst_nonneg p hβ0
  have ha1 : 0 ≤ taylorConst (p - 1) β := taylorConst_nonneg (p - 1) hβ0
  have haa : taylorConst p β ≤ taylorConst (p - 1) β := taylorConst_le_pred hp hβ0
  have hT : IsPolyMap (PolyLE d p) (taylorPoly F p c) := isPolyMap_taylorPoly F p c
  -- the Taylor remainder, values
  have hA3 : ∀ w ∈ S, ‖F w - taylorPoly F p c w‖ ≤
      taylorConst p β * L * ‖w - c‖ ^ ((p : ℝ) + β) := by
    intro w hw
    have h := HOTrap.lemma_A_3 p β L hβ0 hβ1 hL S hSv F hF c hcS 0 (Nat.zero_le p) (w - c)
      (by simpa using hw)
    rw [norm_iteratedFDeriv_zero] at h
    simpa only [add_sub_cancel, Nat.sub_zero] using h
  -- the nodal errors
  have he : ∀ i, ‖Ft i - taylorPoly F p c (z i)‖ ≤
      τ + taylorConst p β * L * ‖z i - c‖ ^ ((p : ℝ) + β) := by
    intro i
    calc ‖Ft i - taylorPoly F p c (z i)‖
        = ‖(Ft i - F (z i)) + (F (z i) - taylorPoly F p c (z i))‖ := by
          congr 1
          abel
      _ ≤ ‖Ft i - F (z i)‖ + ‖F (z i) - taylorPoly F p c (z i)‖ := norm_add_le _ _
      _ ≤ τ + taylorConst p β * L * ‖z i - c‖ ^ ((p : ℝ) + β) :=
          add_le_add (hFt i) (hA3 (z i) (hz i))
  constructor
  · intro y hy
    have hy1 : ‖taylorPoly F p c y - F y‖ ≤ taylorConst p β * L * ρ ^ ((p : ℝ) + β) := by
      rw [norm_sub_rev]
      refine (hA3 y hy).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg ha0 hL))
      exact Real.rpow_le_rpow (norm_nonneg _) (hρ y hy) (by positivity)
    have hy2 : ‖∑ i, ℓ i y • (Ft i - taylorPoly F p c (z i))‖ ≤
        Λ₀ * τ + taylorConst p β * L * (1 / 2 * ρ ^ ((p : ℝ) + β)) := by
      calc ‖∑ i, ℓ i y • (Ft i - taylorPoly F p c (z i))‖
          ≤ ∑ i, |ℓ i y| * (τ + taylorConst p β * L * ‖z i - c‖ ^ ((p : ℝ) + β)) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)
        _ = (∑ i, |ℓ i y|) * τ +
              taylorConst p β * L * ∑ i, |ℓ i y| * ‖z i - c‖ ^ ((p : ℝ) + β) := by
            rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
        _ ≤ Λ₀ * τ + taylorConst p β * L * (1 / 2 * ρ ^ ((p : ℝ) + β)) :=
            add_le_add (mul_le_mul_of_nonneg_right (hΛ₀ y hy) hτ)
              (mul_le_mul_of_nonneg_left (hK0 y hy) (mul_nonneg ha0 hL))
    rw [interpolant_eq huni hℓ hT Ft y]
    calc ‖taylorPoly F p c y + ∑ i, ℓ i y • (Ft i - taylorPoly F p c (z i)) - F y‖
        = ‖(taylorPoly F p c y - F y) + ∑ i, ℓ i y • (Ft i - taylorPoly F p c (z i))‖ := by
          congr 1
          abel
      _ ≤ ‖taylorPoly F p c y - F y‖ + ‖∑ i, ℓ i y • (Ft i - taylorPoly F p c (z i))‖ :=
          norm_add_le _ _
      _ ≤ taylorConst p β * L * ρ ^ ((p : ℝ) + β) +
            (Λ₀ * τ + taylorConst p β * L * (1 / 2 * ρ ^ ((p : ℝ) + β))) := add_le_add hy1 hy2
      _ = 3 / 2 * taylorConst p β * L * ρ ^ ((p : ℝ) + β) + Λ₀ * τ := by ring
  · intro y hy
    have hF' := hF
    obtain ⟨U, hSU, hUo, hFU, -⟩ := hF'
    have hFdiff : DifferentiableAt ℝ F y :=
      (hFU.differentiableOn (by exact_mod_cast (show p ≠ 0 by omega))).differentiableAt
        (hUo.mem_nhds (hSU hy))
    have hTdiff : Differentiable ℝ (taylorPoly F p c) := by
      obtain ⟨m, φ, g, hφ, hTeq⟩ := hT
      rw [hTeq]
      exact Differentiable.fun_sum fun k _ => (differentiable_of_mem_polyLE (hφ k)).smul_const (g k)
    have hnorm1 : ∀ (g : EuclideanSpace ℝ (Fin d) → G) (x : EuclideanSpace ℝ (Fin d)),
        ‖iteratedFDeriv ℝ 1 g x‖ = ‖fderiv ℝ g x‖ := by
      intro g x
      have h1 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := g) (x := x) (n := 0)
      rw [norm_iteratedFDeriv_zero] at h1
      exact h1.symm
    -- the Taylor remainder, derivatives
    have hy1 : ‖fderiv ℝ (taylorPoly F p c) y - fderiv ℝ F y‖ ≤
        taylorConst (p - 1) β * L * ρ ^ (((p - 1 : ℕ) : ℝ) + β) := by
      have h := HOTrap.lemma_A_3 p β L hβ0 hβ1 hL S hSv F hF c hcS 1 hp (y - c)
        (by simpa using hy)
      rw [hnorm1] at h
      simp only [add_sub_cancel] at h
      have hsub : fderiv ℝ (fun y => F y - taylorPoly F p c y) y =
          fderiv ℝ F y - fderiv ℝ (taylorPoly F p c) y :=
        (hFdiff.hasFDerivAt.sub (hTdiff y).hasFDerivAt).fderiv
      rw [hsub, norm_sub_rev] at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg ha1 hL))
      exact Real.rpow_le_rpow (norm_nonneg _) (hρ y hy) (by positivity)
    have hI : (fun w => interpolant ℓ Ft w - F w) =
        fun w => taylorPoly F p c w + ∑ i, ℓ i w • (Ft i - taylorPoly F p c (z i)) - F w := by
      funext w
      rw [interpolant_eq huni hℓ hT Ft w]
    have hsum : HasFDerivAt (fun w => ∑ i, ℓ i w • (Ft i - taylorPoly F p c (z i)))
        (∑ i, (fderiv ℝ (ℓ i) y).smulRight (Ft i - taylorPoly F p c (z i))) y :=
      HasFDerivAt.fun_sum fun i _ =>
        (((differentiable_of_mem_polyLE (hℓ.1 i)) y).hasFDerivAt).smul_const _
    have hfd : fderiv ℝ (fun w => interpolant ℓ Ft w - F w) y =
        fderiv ℝ (taylorPoly F p c) y +
          ∑ i, (fderiv ℝ (ℓ i) y).smulRight (Ft i - taylorPoly F p c (z i)) - fderiv ℝ F y := by
      rw [hI]
      exact (((hTdiff y).hasFDerivAt.add hsum).sub hFdiff.hasFDerivAt).fderiv
    have hy2 : ‖∑ i, (fderiv ℝ (ℓ i) y).smulRight (Ft i - taylorPoly F p c (z i))‖ ≤
        Λ₁ * τ + taylorConst (p - 1) β * L * (1 / 2 * ρ ^ (((p - 1 : ℕ) : ℝ) + β)) := by
      calc ‖∑ i, (fderiv ℝ (ℓ i) y).smulRight (Ft i - taylorPoly F p c (z i))‖
          ≤ ∑ i, ‖gradient (ℓ i) y‖ *
              (τ + taylorConst p β * L * ‖z i - c‖ ^ ((p : ℝ) + β)) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            rw [ContinuousLinearMap.norm_smulRight_apply, norm_gradient_eq]
            exact mul_le_mul_of_nonneg_left (he i) (norm_nonneg _)
        _ = (∑ i, ‖gradient (ℓ i) y‖) * τ +
              taylorConst p β * L * ∑ i, ‖gradient (ℓ i) y‖ * ‖z i - c‖ ^ ((p : ℝ) + β) := by
            rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
        _ ≤ Λ₁ * τ + taylorConst p β * L * (1 / 2 * ρ ^ (((p - 1 : ℕ) : ℝ) + β)) :=
            add_le_add (mul_le_mul_of_nonneg_right (hΛ₁ y hy) hτ)
              (mul_le_mul_of_nonneg_left (hK1 y hy) (mul_nonneg ha0 hL))
        _ ≤ Λ₁ * τ + taylorConst (p - 1) β * L * (1 / 2 * ρ ^ (((p - 1 : ℕ) : ℝ) + β)) := by
            have hpow : 0 ≤ 1 / 2 * ρ ^ (((p - 1 : ℕ) : ℝ) + β) :=
              mul_nonneg (by norm_num) (Real.rpow_nonneg hρ0 _)
            have := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right haa hL) hpow
            linarith
    rw [hfd]
    calc ‖fderiv ℝ (taylorPoly F p c) y +
            ∑ i, (fderiv ℝ (ℓ i) y).smulRight (Ft i - taylorPoly F p c (z i)) - fderiv ℝ F y‖
        = ‖(fderiv ℝ (taylorPoly F p c) y - fderiv ℝ F y) +
            ∑ i, (fderiv ℝ (ℓ i) y).smulRight (Ft i - taylorPoly F p c (z i))‖ := by
          congr 1
          abel
      _ ≤ ‖fderiv ℝ (taylorPoly F p c) y - fderiv ℝ F y‖ +
            ‖∑ i, (fderiv ℝ (ℓ i) y).smulRight (Ft i - taylorPoly F p c (z i))‖ :=
          norm_add_le _ _
      _ ≤ taylorConst (p - 1) β * L * ρ ^ (((p - 1 : ℕ) : ℝ) + β) +
            (Λ₁ * τ + taylorConst (p - 1) β * L * (1 / 2 * ρ ^ (((p - 1 : ℕ) : ℝ) + β))) :=
          add_le_add hy1 hy2
      _ = 3 / 2 * taylorConst (p - 1) β * L * ρ ^ (((p - 1 : ℕ) : ℝ) + β) + Λ₁ * τ := by ring

/-! ### Contraction of the nodes -/

/-- The value and derivative of a function of polynomial growth after the change of variables
`y = c + s w`, on the ball of radius `ρ ≥ s`. -/
theorem scaled_bounds {q : EuclideanSpace ℝ (Fin d) → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hq : Differentiable ℝ q) {K : ℝ}
    (hK : ∀ R : ℝ, 1 ≤ R → ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ R →
      |q w| ≤ K * R ^ n ∧ ‖fderiv ℝ q w‖ * R ≤ K * R ^ n)
    (c : EuclideanSpace ℝ (Fin d)) {s ρ : ℝ} (hs : 0 < s) (hsρ : s ≤ ρ)
    (y : EuclideanSpace ℝ (Fin d)) (hy : ‖y - c‖ ≤ ρ) :
    |q (s⁻¹ • (y - c))| * s ^ n ≤ K * ρ ^ n ∧
      ‖fderiv ℝ (fun y => q (s⁻¹ • (y - c))) y‖ * s ^ n ≤ K * ρ ^ (n - 1) := by
  have hρ : 0 < ρ := hs.trans_le hsρ
  have hR : 1 ≤ ρ / s := (one_le_div hs).mpr hsρ
  have hw : ‖s⁻¹ • (y - c)‖ ≤ ρ / s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hy (inv_pos.mpr hs).le
  obtain ⟨h1, h2⟩ := hK (ρ / s) hR _ hw
  have hRs : ∀ m : ℕ, (ρ / s) ^ m * s ^ m = ρ ^ m := by
    intro m
    rw [← mul_pow, div_mul_cancel₀ _ hs.ne']
  constructor
  · calc |q (s⁻¹ • (y - c))| * s ^ n ≤ K * (ρ / s) ^ n * s ^ n :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg hs.le n)
      _ = K * ρ ^ n := by rw [mul_assoc, hRs]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have hinner : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => s⁻¹ • (y - c))
        (s⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) y :=
      ((hasFDerivAt_id y).sub_const c).const_smul s⁻¹
    have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => q (s⁻¹ • (y - c)))
        ((fderiv ℝ q (s⁻¹ • (y - c))).comp
          (s⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) y :=
      (hq _).hasFDerivAt.comp y hinner
    rw [hcomp.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    have h3 : ‖fderiv ℝ q (s⁻¹ • (y - c))‖ ≤ K * (ρ / s) ^ m := by
      have hpos : 0 < ρ / s := div_pos hρ hs
      rw [pow_succ, ← mul_assoc] at h2
      exact le_of_mul_le_mul_right h2 hpos
    calc s⁻¹ * ‖fderiv ℝ q (s⁻¹ • (y - c))‖ * s ^ (m + 1)
        = ‖fderiv ℝ q (s⁻¹ • (y - c))‖ * s ^ m := by
          rw [pow_succ]
          field_simp
      _ ≤ K * (ρ / s) ^ m * s ^ m := mul_le_mul_of_nonneg_right h3 (pow_nonneg hs.le m)
      _ = K * ρ ^ m := by rw [mul_assoc, hRs]

/-- The two weighted stability sums of the contracted lattice are small. -/
theorem weighted_sums {j : ℕ} (hj : 1 ≤ j) {β : ℝ} (hβ0 : 0 < β) {K : ℝ}
    (hK : ∀ α ∈ idx d j, ∀ R : ℝ, 1 ≤ R → ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ R →
      |lagFun j α w| ≤ K * R ^ j ∧ ‖fderiv ℝ (lagFun j α) w‖ * R ≤ K * R ^ j)
    (c : EuclideanSpace ℝ (Fin d)) {s ρ : ℝ} (hs : 0 < s) (hsρ : s ≤ ρ)
    (hsmall : 2 * ((d + j).choose j : ℝ) * K * (j : ℝ) ^ ((j : ℝ) + β) * s ^ β ≤ ρ ^ β)
    (y : EuclideanSpace ℝ (Fin d)) (hy : ‖y - c‖ ≤ ρ) :
    (∑ x : nodes c s j, |lag c s j x y| * ‖(x : EuclideanSpace ℝ (Fin d)) - c‖ ^ ((j : ℝ) + β) ≤
        1 / 2 * ρ ^ ((j : ℝ) + β)) ∧
      (∑ x : nodes c s j,
        ‖gradient (lag c s j x) y‖ * ‖(x : EuclideanSpace ℝ (Fin d)) - c‖ ^ ((j : ℝ) + β) ≤
        1 / 2 * ρ ^ (((j - 1 : ℕ) : ℝ) + β)) := by
  have hρ : 0 < ρ := hs.trans_le hsρ
  obtain ⟨cj, hcj⟩ : ∃ cj : ℝ, cj = (j : ℝ) ^ ((j : ℝ) + β) := ⟨_, rfl⟩
  rw [← hcj] at hsmall
  have hcj0 : 0 ≤ cj := by
    rw [hcj]
    exact Real.rpow_nonneg (Nat.cast_nonneg j) _
  have hsβ : 0 ≤ s ^ β := Real.rpow_nonneg hs.le β
  -- the nodal weights
  have hwt : ∀ x : nodes c s j,
      ‖(x : EuclideanSpace ℝ (Fin d)) - c‖ ^ ((j : ℝ) + β) ≤ s ^ j * (s ^ β * cj) := by
    intro x
    have h1 : ‖(x : EuclideanSpace ℝ (Fin d)) - c‖ ^ ((j : ℝ) + β) ≤ (s * j) ^ ((j : ℝ) + β) :=
      Real.rpow_le_rpow (norm_nonneg _) (norm_node_sub_le c hs.le j x) (by positivity)
    rw [Real.mul_rpow hs.le (Nat.cast_nonneg j), Real.rpow_add hs, Real.rpow_natCast, ← hcj] at h1
    linarith
  have hdiff : ∀ x : nodes c s j, Differentiable ℝ (lagFun j (expo c s j x)) :=
    fun x => (lagFun_growth (expo_spec c s j x).1).1
  have hsc : ∀ x : nodes c s j, |lag c s j x y| * s ^ j ≤ K * ρ ^ j ∧
      ‖gradient (lag c s j x) y‖ * s ^ j ≤ K * ρ ^ (j - 1) := by
    intro x
    have h := scaled_bounds hj (hdiff x) (hK _ (expo_spec c s j x).1) c hs hsρ y hy
    rw [norm_gradient_eq]
    exact h
  have hcard : (Finset.univ : Finset (nodes c s j)).card = (d + j).choose j := by
    rw [Finset.card_univ, Fintype.card_coe, nodes_card c hs.ne' j]
  have hρβ : 0 ≤ ρ ^ β := Real.rpow_nonneg hρ.le β
  constructor
  · have hterm : ∀ x : nodes c s j,
        |lag c s j x y| * ‖(x : EuclideanSpace ℝ (Fin d)) - c‖ ^ ((j : ℝ) + β) ≤
          K * ρ ^ j * (s ^ β * cj) := by
      intro x
      calc |lag c s j x y| * ‖(x : EuclideanSpace ℝ (Fin d)) - c‖ ^ ((j : ℝ) + β)
          ≤ |lag c s j x y| * (s ^ j * (s ^ β * cj)) :=
            mul_le_mul_of_nonneg_left (hwt x) (abs_nonneg _)
        _ = |lag c s j x y| * s ^ j * (s ^ β * cj) := by ring
        _ ≤ K * ρ ^ j * (s ^ β * cj) :=
            mul_le_mul_of_nonneg_right (hsc x).1 (mul_nonneg hsβ hcj0)
    calc ∑ x : nodes c s j, |lag c s j x y| * ‖(x : EuclideanSpace ℝ (Fin d)) - c‖ ^ ((j : ℝ) + β)
        ≤ ∑ _x : nodes c s j, K * ρ ^ j * (s ^ β * cj) := Finset.sum_le_sum fun x _ => hterm x
      _ = ((d + j).choose j : ℝ) * (K * ρ ^ j * (s ^ β * cj)) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ = 1 / 2 * ρ ^ j * (2 * ((d + j).choose j : ℝ) * K * cj * s ^ β) := by ring
      _ ≤ 1 / 2 * ρ ^ j * ρ ^ β :=
          mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = 1 / 2 * ρ ^ ((j : ℝ) + β) := by
          rw [Real.rpow_add hρ, Real.rpow_natCast]
          ring
  · have hterm : ∀ x : nodes c s j,
        ‖gradient (lag c s j x) y‖ * ‖(x : EuclideanSpace ℝ (Fin d)) - c‖ ^ ((j : ℝ) + β) ≤
          K * ρ ^ (j - 1) * (s ^ β * cj) := by
      intro x
      calc ‖gradient (lag c s j x) y‖ * ‖(x : EuclideanSpace ℝ (Fin d)) - c‖ ^ ((j : ℝ) + β)
          ≤ ‖gradient (lag c s j x) y‖ * (s ^ j * (s ^ β * cj)) :=
            mul_le_mul_of_nonneg_left (hwt x) (norm_nonneg _)
        _ = ‖gradient (lag c s j x) y‖ * s ^ j * (s ^ β * cj) := by ring
        _ ≤ K * ρ ^ (j - 1) * (s ^ β * cj) :=
            mul_le_mul_of_nonneg_right (hsc x).2 (mul_nonneg hsβ hcj0)
    calc ∑ x : nodes c s j,
          ‖gradient (lag c s j x) y‖ * ‖(x : EuclideanSpace ℝ (Fin d)) - c‖ ^ ((j : ℝ) + β)
        ≤ ∑ _x : nodes c s j, K * ρ ^ (j - 1) * (s ^ β * cj) :=
          Finset.sum_le_sum fun x _ => hterm x
      _ = ((d + j).choose j : ℝ) * (K * ρ ^ (j - 1) * (s ^ β * cj)) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ = 1 / 2 * ρ ^ (j - 1) * (2 * ((d + j).choose j : ℝ) * K * cj * s ^ β) := by ring
      _ ≤ 1 / 2 * ρ ^ (j - 1) * ρ ^ β :=
          mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = 1 / 2 * ρ ^ (((j - 1 : ℕ) : ℝ) + β) := by
          rw [Real.rpow_add hρ, Real.rpow_natCast]
          ring

end HOTrap.LocalRecon

namespace HOTrap.LocalRecon

open Set Filter Topology

variable {d : ℕ}

/-! ### The choice of the scale -/

/-- A scale below which `κ s^β ≤ ρ^β`. -/
theorem exists_small_scale {ρ β κ : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (hκ : 1 ≤ κ) :
    ∃ s₁ : ℝ, 0 < s₁ ∧ s₁ ≤ ρ ∧ ∀ s : ℝ, 0 < s → s ≤ s₁ → κ * s ^ β ≤ ρ ^ β := by
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  refine ⟨ρ * κ ^ (-(1 / β)), mul_pos hρ (Real.rpow_pos_of_pos hκ0 _), ?_, fun s hs hss => ?_⟩
  · have h1 : κ ^ (-(1 / β)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hκ (by
        rw [neg_nonpos]
        positivity)
    exact mul_le_of_le_one_right hρ.le h1
  · have h1 : s ^ β ≤ (ρ * κ ^ (-(1 / β))) ^ β := Real.rpow_le_rpow hs.le hss hβ.le
    rw [Real.mul_rpow hρ.le (Real.rpow_nonneg hκ0.le _), ← Real.rpow_mul hκ0.le] at h1
    have h2 : -(1 / β) * β = -1 := by
      field_simp
    rw [h2, Real.rpow_neg_one] at h1
    calc κ * s ^ β ≤ κ * (ρ ^ β * κ⁻¹) := mul_le_mul_of_nonneg_left h1 hκ0.le
      _ = ρ ^ β := by
          field_simp

/-- **Proposition A.5 at one degree.** Every sufficiently small contraction of the lattice
`c + s · A_j` is a degree-`j` local reconstruction. -/
theorem exists_scale {j : ℕ} (hj : 1 ≤ j) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (S : Set (EuclideanSpace ℝ (Fin d))) (hSv : Convex ℝ S) (c : EuclideanSpace ℝ (Fin d))
    (hc : c ∈ interior S) (ρ : ℝ) (hρ : IsGreatest ((fun y => ‖y - c‖) '' S) ρ) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
      LocalReconstruction.{u} S c ρ j β (nodes c s j) (lag c s j) := by
  have hcS : c ∈ S := interior_subset hc
  have hρle : ∀ y ∈ S, ‖y - c‖ ≤ ρ := fun y hy => hρ.2 (Set.mem_image_of_mem _ hy)
  have hρ0 : 0 ≤ ρ := by simpa using hρle c hcS
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  obtain ⟨K, hK0, hK⟩ := exists_uniform_growth d j
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ,
      κ = 2 * ((d + j).choose j : ℝ) * K * (j : ℝ) ^ ((j : ℝ) + β) + 1 := ⟨_, rfl⟩
  have hκ1 : 1 ≤ κ := by
    rw [hκ]
    have h0 : 0 ≤ 2 * ((d + j).choose j : ℝ) * K * (j : ℝ) ^ ((j : ℝ) + β) :=
      mul_nonneg (mul_nonneg (by positivity) hK0) (Real.rpow_nonneg (Nat.cast_nonneg j) _)
    linarith
  obtain ⟨s₁, hs₁, hs₁'⟩ : ∃ s₁ : ℝ, 0 < s₁ ∧
      (0 < ρ → s₁ ≤ ρ ∧ ∀ s : ℝ, 0 < s → s ≤ s₁ → κ * s ^ β ≤ ρ ^ β) := by
    by_cases hρpos : 0 < ρ
    · obtain ⟨s₁, h1, h2, h3⟩ := exists_small_scale hρpos hβ0 hκ1
      exact ⟨s₁, h1, fun _ => ⟨h2, h3⟩⟩
    · exact ⟨1, one_pos, fun h => absurd h hρpos⟩
  refine ⟨min s₁ (r₀ / (2 * j)), lt_min hs₁ (div_pos hr₀ (mul_pos two_pos hj0)),
    fun s hs hss => ?_⟩
  have hs1 : s ≤ s₁ := hss.trans (min_le_left _ _)
  have hs2 : s * j ≤ r₀ / 2 := by
    have h := hss.trans (min_le_right _ _)
    rw [le_div_iff₀ (mul_pos two_pos hj0)] at h
    linarith
  have hsne : s ≠ 0 := hs.ne'
  -- the nodes lie in `S`
  have hXS : ∀ x : nodes c s j, (x : EuclideanSpace ℝ (Fin d)) ∈ S := by
    intro x
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_node_sub_le c hs.le j x).trans_lt (by linarith)
  -- the two weighted stability sums
  have hW : ∀ y ∈ S,
      (∑ x : nodes c s j,
          |lag c s j x y| * ‖(x : EuclideanSpace ℝ (Fin d)) - c‖ ^ ((j : ℝ) + β) ≤
        1 / 2 * ρ ^ ((j : ℝ) + β)) ∧
      (∑ x : nodes c s j,
          ‖gradient (lag c s j x) y‖ * ‖(x : EuclideanSpace ℝ (Fin d)) - c‖ ^ ((j : ℝ) + β) ≤
        1 / 2 * ρ ^ (((j - 1 : ℕ) : ℝ) + β)) := by
    intro y hy
    by_cases hρpos : 0 < ρ
    · obtain ⟨hsρ, hsm⟩ := hs₁' hρpos
      refine weighted_sums hj hβ0 hK c hs (hs1.trans hsρ) ?_ y (hρle y hy)
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hs.le β)) (hsm s hs hs1)
      rw [hκ]
      linarith
    · have hρ0' : ρ = 0 := le_antisymm (not_lt.mp hρpos) hρ0
      have hzero : ∀ x : nodes c s j,
          ‖(x : EuclideanSpace ℝ (Fin d)) - c‖ ^ ((j : ℝ) + β) = 0 := by
        intro x
        have h1 : ‖(x : EuclideanSpace ℝ (Fin d)) - c‖ ≤ 0 := by
          have h2 := hρle x (hXS x)
          rwa [hρ0'] at h2
        rw [le_antisymm h1 (norm_nonneg _), Real.zero_rpow (by positivity)]
      constructor
      · simp only [hzero, mul_zero, Finset.sum_const_zero]
        exact mul_nonneg (by norm_num) (Real.rpow_nonneg hρ0 _)
      · simp only [hzero, mul_zero, Finset.sum_const_zero]
        exact mul_nonneg (by norm_num) (Real.rpow_nonneg hρ0 _)
  refine ⟨fun x hx => hXS ⟨x, Finset.mem_coe.mp hx⟩, nodes_card c hsne j,
    nodes_unisolvent c hsne j, lag_isLagrange c hsne j, center_mem c s j, ?_⟩
  intro G _ _ _ F Ft L τ Λ₀ Λ₁ hL hτ hF hFt hΛ₀ hΛ₁
  have hb := recon_bounds hj β L hβ0 hβ1 hL S hSv c hcS ρ hρle (z := Subtype.val) hXS
    (nodes_unisolvent c hsne j) (lag_isLagrange c hsne j) (fun y hy => (hW y hy).1)
    (fun y hy => (hW y hy).2) F hF Ft τ hτ hFt Λ₀ Λ₁ hΛ₀ hΛ₁
  refine ⟨?_, ?_, hb.1, hb.2⟩
  · exact isPolyMap_sum Finset.univ (fun x y => lag c s j x y • Ft x)
      fun x _ => isPolyMap_smul_const (lag_mem c hsne j x) (Ft x)
  · classical
    show ∑ x : nodes c s j, lag c s j x c • Ft x = Ft ⟨c, center_mem c s j⟩
    rw [Finset.sum_eq_single (⟨c, center_mem c s j⟩ : nodes c s j)]
    · have h1 : lag c s j ⟨c, center_mem c s j⟩ c = 1 :=
        (lag_isLagrange c hsne j).2.1 ⟨c, center_mem c s j⟩
      rw [h1, one_smul]
    · intro x _ hx
      have h0 : lag c s j x c = 0 :=
        (lag_isLagrange c hsne j).2.2 x ⟨c, center_mem c s j⟩ hx
      rw [h0, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- At degree zero the only Lagrange function is the constant one. -/
theorem lag_zero (c : EuclideanSpace ℝ (Fin d)) (s : ℝ) (x : nodes c s 0)
    (y : EuclideanSpace ℝ (Fin d)) : lag c s 0 x y = 1 := by
  have h0 : expo c s 0 x = 0 := by
    have h := (expo_spec c s 0 x).1
    rw [idx_zero, Finset.mem_singleton] at h
    exact h
  unfold lag
  rw [h0]
  simp [lagFun]

end HOTrap.LocalRecon

open HOTrap HOTrap.LocalRecon

/-- **Proposition A.5 (local polynomial reconstruction).** -/
theorem solution {d p : ℕ} (hp : 1 ≤ p) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (S : Set (EuclideanSpace ℝ (Fin d))) (hSc : IsCompact S) (hSv : Convex ℝ S) (c : EuclideanSpace ℝ (Fin d)) (hc : c ∈ interior S)
    (ρ : ℝ) (hρ : IsGreatest ((fun y => ‖y - c‖) '' S) ρ) :
    (∃ (X : Finset (EuclideanSpace ℝ (Fin d))) (ℓ : X → EuclideanSpace ℝ (Fin d) → ℝ), LocalReconstruction.{u} S c ρ p β X ℓ) ∧
    (∀ b : ℕ → ℝ, (∀ j, 1 ≤ j → j ≤ p → 0 < b j ∧ b j ≤ 1) →
      ∃ (X : ℕ → Finset (EuclideanSpace ℝ (Fin d))) (ℓ : ∀ j, X j → EuclideanSpace ℝ (Fin d) → ℝ),
        X 0 = {c} ∧ (∀ j, j < p → X j ⊆ X (j + 1)) ∧
        (∀ x y, ℓ 0 x y = 1) ∧
        (∀ y, ∑ x, |ℓ 0 x y| = 1 ∧ ∑ x, ‖gradient (ℓ 0 x) y‖ = 0) ∧
        ∀ j, 1 ≤ j → j ≤ p → LocalReconstruction.{u} S c ρ j (b j) (X j) (ℓ j)) ∧
    (∀ (G : Type u) [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      (F : EuclideanSpace ℝ (Fin d) → G) (Fc : G) (L τ : ℝ), 0 ≤ L → 0 ≤ τ → HolderNear S 0 β L F →
      ‖Fc - F c‖ ≤ τ → ∀ y ∈ S, ‖Fc - F y‖ ≤ L * ρ ^ β + τ) := by
  have hcS : c ∈ S := interior_subset hc
  have hρle : ∀ y ∈ S, ‖y - c‖ ≤ ρ := fun y hy => hρ.2 (Set.mem_image_of_mem _ hy)
  refine ⟨?_, ?_, ?_⟩
  · -- (i) one degree
    obtain ⟨s₀, hs₀, h⟩ := exists_scale.{u} hp β hβ0 hβ1 S hSv c hc ρ hρ
    exact ⟨nodes c s₀ p, lag c s₀ p, h s₀ hs₀ le_rfl⟩
  · -- (ii) nested node sets with a common scale
    intro b hb
    have hex : ∀ j : ℕ, ∃ s₀ : ℝ, 0 < s₀ ∧ (1 ≤ j → j ≤ p → ∀ s : ℝ, 0 < s → s ≤ s₀ →
        LocalReconstruction.{u} S c ρ j (b j) (nodes c s j) (lag c s j)) := by
      intro j
      by_cases hj : 1 ≤ j ∧ j ≤ p
      · obtain ⟨s₀, hs₀, h⟩ := exists_scale.{u} hj.1 (b j) (hb j hj.1 hj.2).1 (hb j hj.1 hj.2).2
          S hSv c hc ρ hρ
        exact ⟨s₀, hs₀, fun _ _ => h⟩
      · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
    choose σ hσ0 hσ using hex
    obtain ⟨s, hs, hsle⟩ : ∃ s : ℝ, 0 < s ∧ ∀ j, j ≤ p → s ≤ σ j := by
      have hne : (Finset.range (p + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos p)⟩
      refine ⟨(Finset.range (p + 1)).inf' hne σ, ?_, fun j hj => ?_⟩
      · exact (Finset.lt_inf'_iff hne).mpr fun j _ => hσ0 j
      · exact Finset.inf'_le σ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    refine ⟨fun j => nodes c s j, fun j => lag c s j, nodes_zero c s,
      fun j _ => nodes_mono c s j, fun x y => lag_zero c s x y, fun y => ⟨?_, ?_⟩,
      fun j hj1 hjp => hσ j hj1 hjp s hs (hsle j hjp)⟩
    · have h1 : ∑ x : nodes c s 0, |lag c s 0 x y| = ((nodes c s 0).card : ℝ) := by
        rw [Finset.sum_congr rfl fun x _ => by rw [lag_zero c s x y, abs_one]]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
      rw [h1, nodes_zero, Finset.card_singleton, Nat.cast_one]
    · refine Finset.sum_eq_zero fun x _ => ?_
      have hfun : lag c s 0 x = fun _ => (1 : ℝ) := funext (lag_zero c s x)
      show ‖gradient (lag c s 0 x) y‖ = 0
      rw [hfun, gradient_fun_const, norm_zero]
  · -- (iii) degree zero
    intro G _ _ _ F Fc L τ hL _ hF hFc y hy
    obtain ⟨U, hSU, -, -, hH⟩ := hF
    have h := hH c (hSU hcS) y (hSU hy)
    have h0 : ‖iteratedFDeriv ℝ 0 F c - iteratedFDeriv ℝ 0 F y‖ = ‖F c - F y‖ := by
      rw [iteratedFDeriv_zero_eq_comp]
      simp only [Function.comp_apply]
      rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
    rw [h0] at h
    have hpow : ‖c - y‖ ^ β ≤ ρ ^ β := by
      rw [norm_sub_rev]
      exact Real.rpow_le_rpow (norm_nonneg _) (hρle y hy) hβ0.le
    calc ‖Fc - F y‖ = ‖(Fc - F c) + (F c - F y)‖ := by
          congr 1
          abel
      _ ≤ ‖Fc - F c‖ + ‖F c - F y‖ := norm_add_le _ _
      _ ≤ τ + L * ρ ^ β := add_le_add hFc (h.trans (mul_le_mul_of_nonneg_left hpow hL))
      _ = L * ρ ^ β + τ := add_comm _ _
