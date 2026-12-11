-- Prove2me | solution 1 for SymQStab.Half.qHalfToOneBounded
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T13:54:56.002115+00:00
-- url     : https://prove2.me/submissions/b19b62cb-64d4-4d28-bafb-0df9dbbd4124
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_8b.hex_71.Def_SymQStabHull
import Theorems.hex_cc.hex_95.Thm_SymQStab_Hull_split
import Theorems.hex_13.hex_d9.Thm_SymQStab_Nine_intervalInterpolationMid
import Theorems.hex_00.hex_d6.Thm_SymQStab_Half_fullBoundedEq
import Theorems.hex_6a.hex_0e.Thm_SymQStab_Half_fullBounded
set_option autoImplicit false


/-!
# Phase 1 library: basic `expect` / `noiseOp` API, `Sq` / `h2` convexity, endpoints

Minimal-diff port of the relevant lemmas from the upstream repo
(`YuQ9/SpecSanity.lean`, `YuQ9/Bridge/Defs.lean`, `YuQ9/Reduction/SortHull.lean` Part 1,
`YuHalf/SpecSanity.lean`), adapted to the platform spec `Definitions.Def_SymQStabSpec`,
whose core defs are textually identical to upstream `YuQ9/Spec.lean`.

Adaptations from upstream (see report for the full list):
* Upstream routes through `QStab` (`QStab.E`, `QStab.T`, `QStab.T_sgn`, ...) are replaced by
  proofs from the platform defs (`expect`, `noiseOp`, `noiseKernel`).
* `D_eq_Sq_half` carries the hypothesis `|t| ≤ 1`: the unhypothesised `∀ t` statement is
  FALSE (`t = 2`: `D 2 = 1` but `Sq (1/2) 2 = √(3/2)`).
* `sq_half_strict_of_halfEq` takes an extra hypothesis `hFull : HalfFullBounded`: `hEq`
  alone gives `deficit ρ g ≠ 0` but not its sign; the `0 ≤ deficit` direction is `HalfFullBounded`.
* `noiseOp_injective` is proved by the semigroup route (`T_ρ ∘ T_σ = T_{ρσ}`, so `T_{1/ρ}`
  inverts `T_ρ`); no Fourier analysis and no Kronecker determinant are needed.
* `expect_lt_of_le_of_lt` takes the existential witness `(∃ x₀, f x₀ < g x₀)` as tasked,
  rather than upstream's explicit `x₀` argument.
-/

open SymQStab.Spec

namespace Phase1

/-! ## §1. Elementary values and symmetry of `Sq`, `h2`, and `expect` -/

theorem Sq_neg (q t : ℝ) : Sq q (-t) = Sq q t := by
  unfold Sq
  have h1 : (1 + -t) / 2 = (1 - t) / 2 := by ring
  have h2 : (1 - -t) / 2 = (1 + t) / 2 := by ring
  rw [h1, h2, add_comm]

theorem Sq_one_exp (t : ℝ) : Sq 1 t = 1 := by
  unfold Sq
  simp only [Real.rpow_one]
  ring

theorem h2_one_sub (p : ℝ) : h2 (1 - p) = h2 p := by
  unfold h2
  have h1 : 1 - (1 - p) = p := by ring
  rw [h1, add_comm]

theorem h2_half_neg (t : ℝ) : h2 ((1 + -t) / 2) = h2 ((1 + t) / 2) := by
  have h1 : (1 + -t) / 2 = 1 - (1 + t) / 2 := by ring
  rw [h1, h2_one_sub]

theorem expect_const {N : ℕ} (c : ℝ) : expect (fun _ : Fin N → Bool => c) = c := by
  show (∑ _x : Fin N → Bool, c) / 2 ^ N = c
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    div_eq_iff (by positivity : (2 : ℝ) ^ N ≠ 0)]
  ring

theorem expect_neg {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    expect (fun x => -f x) = -expect f := by
  unfold expect
  rw [← neg_div, ← Finset.sum_neg_distrib]

/-! ## §2. Strict convexity / concavity and monotonicity on `[0, 1]` -/

/-- Exact match between `SymQStab.Spec.h2` and Mathlib's `Real.binEntropy`. -/
theorem h2_eq_binEntropy (p : ℝ) : h2 p = Real.binEntropy p := by
  unfold h2 Real.binEntropy
  rw [Real.log_inv, Real.log_inv]
  ring

/-- Composition of a strictly convex function on `[0, ∞)` with `t ↦ (1 + c * t) / 2` (`c = ±1`). -/
private lemma strictConvexOn_comp_half_affine {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Set.Ici 0) f) {c : ℝ} (hc : c = 1 ∨ c = -1) :
    StrictConvexOn ℝ (Set.Icc (-1) 1) (fun t : ℝ => f ((1 + c * t) / 2)) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hcx : 0 ≤ (1 + c * x) / 2 := by
    rcases hc with rfl | rfl <;> linarith [hx.1, hx.2]
  have hcy : 0 ≤ (1 + c * y) / 2 := by
    rcases hc with rfl | rfl <;> linarith [hy.1, hy.2]
  have hne : (1 + c * x) / 2 ≠ (1 + c * y) / 2 := by
    intro h; apply hxy; rcases hc with rfl | rfl <;> linarith
  have h := hf.2 (Set.mem_Ici.2 hcx) (Set.mem_Ici.2 hcy) hne ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have he : (1 + c * (a * x + b * y)) / 2 = a * ((1 + c * x) / 2) + b * ((1 + c * y) / 2) := by
    linear_combination (-1 / 2 : ℝ) * hab
  rw [he]
  exact h

/-- Composition of a strictly concave function on `[0, ∞)` with `t ↦ (1 + c * t) / 2` (`c = ±1`). -/
private lemma strictConcaveOn_comp_half_affine {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ (Set.Ici 0) f) {c : ℝ} (hc : c = 1 ∨ c = -1) :
    StrictConcaveOn ℝ (Set.Icc (-1) 1) (fun t : ℝ => f ((1 + c * t) / 2)) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hcx : 0 ≤ (1 + c * x) / 2 := by
    rcases hc with rfl | rfl <;> linarith [hx.1, hx.2]
  have hcy : 0 ≤ (1 + c * y) / 2 := by
    rcases hc with rfl | rfl <;> linarith [hy.1, hy.2]
  have hne : (1 + c * x) / 2 ≠ (1 + c * y) / 2 := by
    intro h; apply hxy; rcases hc with rfl | rfl <;> linarith
  have h := hf.2 (Set.mem_Ici.2 hcx) (Set.mem_Ici.2 hcy) hne ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have he : (1 + c * (a * x + b * y)) / 2 = a * ((1 + c * x) / 2) + b * ((1 + c * y) / 2) := by
    linear_combination (-1 / 2 : ℝ) * hab
  rw [he]
  exact h

/-- For `0 < q < 1`, `Sq q` is strictly concave on `[-1, 1]`. -/
theorem strictConcaveOn_Sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    StrictConcaveOn ℝ (Set.Icc (-1) 1) (Sq q) := by
  have h1 := strictConcaveOn_comp_half_affine (Real.strictConcaveOn_rpow hq0 hq1) (Or.inl rfl)
  have h2 := strictConcaveOn_comp_half_affine (Real.strictConcaveOn_rpow hq0 hq1) (Or.inr rfl)
  refine (h1.add h2).congr ?_
  intro t _
  simp only [Pi.add_apply, one_mul, neg_one_mul, ← sub_eq_add_neg, Sq]

/-- For `q > 1`, `Sq q` is strictly convex on `[-1, 1]`. -/
theorem strictConvexOn_Sq {q : ℝ} (hq : 1 < q) :
    StrictConvexOn ℝ (Set.Icc (-1) 1) (Sq q) := by
  have h1 := strictConvexOn_comp_half_affine (strictConvexOn_rpow hq) (Or.inl rfl)
  have h2 := strictConvexOn_comp_half_affine (strictConvexOn_rpow hq) (Or.inr rfl)
  refine (h1.add h2).congr ?_
  intro t _
  simp only [Pi.add_apply, one_mul, neg_one_mul, ← sub_eq_add_neg, Sq]

/-- `t ↦ h2 ((1 + t) / 2)` is strictly concave on `[-1, 1]`. -/
theorem strictConcaveOn_h2_half :
    StrictConcaveOn ℝ (Set.Icc (-1) 1) (fun t : ℝ => h2 ((1 + t) / 2)) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hx' : (1 + x) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy' : (1 + y) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hne : (1 + x) / 2 ≠ (1 + y) / 2 := by intro h; apply hxy; linarith
  have h := Real.strictConcave_binEntropy.2 hx' hy' hne ha hb hab
  simp only [smul_eq_mul, ← h2_eq_binEntropy] at h ⊢
  have he : (1 + (a * x + b * y)) / 2 = a * ((1 + x) / 2) + b * ((1 + y) / 2) := by
    linear_combination (-1 / 2 : ℝ) * hab
  rw [he]
  exact h

/-- Any even strictly convex function on `[-1, 1]` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_of_even_strictConvexOn {Ψ : ℝ → ℝ}
    (heven : ∀ t, Ψ (-t) = Ψ t) (hconv : StrictConvexOn ℝ (Set.Icc (-1) 1) Ψ) :
    StrictMonoOn Ψ (Set.Icc 0 1) := by
  intro a ha b hb hab
  have hbpos : 0 < b := lt_of_le_of_lt ha.1 hab
  have hmem_b : b ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hb.1], hb.2⟩
  have hmem_nb : -b ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have hne : b ≠ -b := by intro h; linarith
  set w₁ : ℝ := (b + a) / (2 * b)
  set w₂ : ℝ := (b - a) / (2 * b)
  have hw1 : 0 < w₁ := div_pos (by linarith [ha.1]) (by linarith)
  have hw2 : 0 < w₂ := div_pos (by linarith) (by linarith)
  have hwsum : w₁ + w₂ = 1 := by
    simp only [w₁, w₂]; field_simp; ring
  have hcomb : w₁ • b + w₂ • (-b) = a := by
    simp only [smul_eq_mul, w₁, w₂]; field_simp; ring
  have hlt := hconv.2 hmem_b hmem_nb hne hw1 hw2 hwsum
  rw [hcomb, heven b] at hlt
  simp only [smul_eq_mul] at hlt
  have hrhs : w₁ * Ψ b + w₂ * Ψ b = Ψ b := by rw [← add_mul, hwsum, one_mul]
  linarith

/-- Any even strictly concave function on `[-1, 1]` is strictly decreasing on `[0, 1]`. -/
theorem strictAntiOn_of_even_strictConcaveOn {Ψ : ℝ → ℝ}
    (heven : ∀ t, Ψ (-t) = Ψ t) (hconc : StrictConcaveOn ℝ (Set.Icc (-1) 1) Ψ) :
    StrictAntiOn Ψ (Set.Icc 0 1) := by
  have hmono := strictMonoOn_of_even_strictConvexOn
    (Ψ := fun t => -Ψ t) (fun t => by rw [heven]) hconc.neg
  intro a ha b hb hab
  have h := hmono ha hb hab
  linarith

theorem strictMonoOn_Sq {q : ℝ} (hq : 1 < q) : StrictMonoOn (Sq q) (Set.Icc 0 1) :=
  strictMonoOn_of_even_strictConvexOn (Sq_neg q) (strictConvexOn_Sq hq)

theorem strictAntiOn_Sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    StrictAntiOn (Sq q) (Set.Icc 0 1) :=
  strictAntiOn_of_even_strictConcaveOn (Sq_neg q) (strictConcaveOn_Sq hq0 hq1)

theorem strictAntiOn_h2_half : StrictAntiOn (fun t : ℝ => h2 ((1 + t) / 2)) (Set.Icc 0 1) :=
  strictAntiOn_of_even_strictConcaveOn h2_half_neg strictConcaveOn_h2_half

/-! ## §3. `expect` API (from the `expect` def) -/

theorem expect_mono {N : ℕ} {f g : (Fin N → Bool) → ℝ} (h : ∀ x, f x ≤ g x) :
    expect f ≤ expect g := by
  unfold expect
  exact (div_le_div_iff_of_pos_right (show (0 : ℝ) < 2 ^ N by positivity)).mpr
    (Finset.sum_le_sum fun x _ => h x)


/-! ## §4. `noiseOp` API (from the `noiseOp` / `noiseKernel` defs) -/

/-- For every `x`, `∑_y noiseKernel ρ x y = 1`. -/
theorem sum_noiseKernel {N : ℕ} (ρ : ℝ) (x : Fin N → Bool) :
    ∑ y, noiseKernel ρ x y = 1 := by
  unfold noiseKernel
  rw [← Fintype.prod_sum (fun i b => if x i = b then (1 + ρ) / 2 else (1 - ρ) / 2)]
  apply Finset.prod_eq_one
  intro i _
  have huniv : (Finset.univ : Finset Bool) = {true, false} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  cases x i <;> simp <;> ring

theorem noiseOp_comb {N : ℕ} (ρ : ℝ) (f₁ f₂ : (Fin N → Bool) → ℝ) (a b : ℝ)
    (x : Fin N → Bool) :
    noiseOp ρ (fun y => a * f₁ y + b * f₂ y) x =
      a * noiseOp ρ f₁ x + b * noiseOp ρ f₂ x := by
  unfold noiseOp
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring

theorem abs_noiseOp_le_one {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hf : IsBounded f) (hρ : |ρ| ≤ 1) (x : Fin N → Bool) : |noiseOp ρ f x| ≤ 1 := by
  have hρ' := abs_le.mp hρ
  have hk_nn : ∀ y, 0 ≤ noiseKernel ρ x y := by
    intro y
    apply Finset.prod_nonneg
    intro i _
    split_ifs <;> linarith
  unfold noiseOp
  calc |∑ y, noiseKernel ρ x y * f y|
      ≤ ∑ y, |noiseKernel ρ x y * f y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, noiseKernel ρ x y * |f y| := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [abs_mul, abs_of_nonneg (hk_nn y)]
    _ ≤ ∑ y, noiseKernel ρ x y * 1 := by
        refine Finset.sum_le_sum fun y _ => ?_
        exact mul_le_mul_of_nonneg_left (hf y) (hk_nn y)
    _ = 1 := by simp [sum_noiseKernel]

/-- At `ρ = 1`, `noiseOp 1 f x = f x`. -/
theorem noiseOp_one {N : ℕ} (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp 1 f x = f x := by
  unfold noiseOp noiseKernel
  rw [Finset.sum_eq_single x]
  · have hk1 : (∏ i : Fin N, if x i = x i then (1 + (1 : ℝ)) / 2 else (1 - 1) / 2) = 1 := by
      apply Finset.prod_eq_one; intro i _; simp
    rw [hk1, one_mul]
  · intro y _ hyx
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hall
      exact hyx (funext fun i => Classical.not_not.mp fun (hni : y i ≠ x i) => hall ⟨i, hni.symm⟩)
    have hk0 : (∏ j : Fin N, if x j = y j then (1 + (1 : ℝ)) / 2 else (1 - 1) / 2) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [hk0, zero_mul]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- The kernel composes: `∑_y K_ρ(x,y) K_σ(y,z) = K_{ρσ}(x,z)`. -/
theorem kernel_compose {N : ℕ} (ρ σ : ℝ) (x z : Fin N → Bool) :
    ∑ y, noiseKernel ρ x y * noiseKernel σ y z = noiseKernel (ρ * σ) x z := by
  unfold noiseKernel
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b =>
    (if x i = b then (1 + ρ) / 2 else (1 - ρ) / 2) *
      (if b = z i then (1 + σ) / 2 else (1 - σ) / 2))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have huniv : (Finset.univ : Finset Bool) = {true, false} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  cases hxi : x i <;> cases hzi : z i <;> simp [hxi, hzi] <;> ring

/-- The noise operator is a semigroup: `T_ρ (T_σ f) = T_{ρσ} f`. -/
theorem noiseOp_comp {N : ℕ} (ρ σ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp ρ (noiseOp σ f) x = noiseOp (ρ * σ) f x := by
  unfold noiseOp
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp_rw [← mul_assoc, ← Finset.sum_mul, kernel_compose]

/-- `noiseOp ρ` is injective for `ρ ≠ 0`: `T_{1/ρ}` inverts it. -/
theorem noiseOp_injective {N : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0) {f₁ f₂ : (Fin N → Bool) → ℝ}
    (h : ∀ x, noiseOp ρ f₁ x = noiseOp ρ f₂ x) : f₁ = f₂ := by
  have hfun : noiseOp ρ f₁ = noiseOp ρ f₂ := funext h
  have hkey : ∀ f : (Fin N → Bool) → ℝ, ∀ x, noiseOp (1 / ρ) (noiseOp ρ f) x = f x := by
    intro f x
    rw [noiseOp_comp, one_div_mul_cancel hρ, noiseOp_one]
  funext x
  rw [← hkey f₁ x, ← hkey f₂ x, hfun]

/-! ## §5. Endpoint lemmas -/

/-- At `ρ = 0`, `noiseOp 0 f x = 0` for any balanced `f`. -/
theorem noiseOp_zero_of_isBalanced {N : ℕ} {f : (Fin N → Bool) → ℝ} (hf : IsBalanced f)
    (x : Fin N → Bool) : noiseOp 0 f x = 0 := by
  unfold noiseOp noiseKernel
  have hk : ∀ y : Fin N → Bool,
      (∏ i : Fin N, if x i = y i then (1 + (0 : ℝ)) / 2 else (1 - 0) / 2) = (1 / 2) ^ N := by
    intro y
    have : ∀ i : Fin N, (if x i = y i then (1 + (0 : ℝ)) / 2 else (1 - 0) / 2) = 1 / 2 := by
      intro i; split_ifs <;> norm_num
    simp_rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [IsBalanced] at hf
  simp_rw [hk, ← Finset.mul_sum, hf, mul_zero]

/-- At `ρ = 0`, any balanced `f` satisfies `E[Ψ(T_0 f)] = Ψ(0)`. -/
theorem expect_noiseOp_zero_of_isBalanced {N : ℕ} (Ψ : ℝ → ℝ) {f : (Fin N → Bool) → ℝ}
    (hbal : IsBalanced f) :
    expect (fun x => Ψ (noiseOp 0 f x)) = Ψ 0 := by
  have hpt : ∀ x, Ψ (noiseOp 0 f x) = Ψ 0 := fun x => by
    rw [noiseOp_zero_of_isBalanced hbal x]
  simp_rw [hpt]
  exact expect_const (Ψ 0)

/-- `(T_{-ρ} f)(x) = (T_ρ f)(-x)` for every `f`, `ρ`, and `x` (proved from the kernel def). -/
theorem noiseOp_neg_rho {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp (-ρ) f x = noiseOp ρ f (fun i => !x i) := by
  have hker : ∀ y : Fin N → Bool,
      noiseKernel (-ρ) x y = noiseKernel ρ (fun i => !x i) y := by
    intro y
    unfold noiseKernel
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hxi : x i <;> cases hyi : y i <;> simp [hxi, hyi] <;> ring
  unfold noiseOp
  simp_rw [hker]

/-- Sign-reflection invariance: `E[Ψ(T_{-ρ} f)] = E[Ψ(T_ρ f)]` for any `Ψ : ℝ → ℝ`. -/
theorem expect_noiseOp_neg_rho {N : ℕ} (Ψ : ℝ → ℝ) (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    expect (fun x => Ψ (noiseOp (-ρ) f x)) = expect (fun x => Ψ (noiseOp ρ f x)) := by
  simp_rw [noiseOp_neg_rho]
  unfold expect
  congr 1
  exact Fintype.sum_bijective (fun x : Fin N → Bool => fun i => !x i)
    (Function.Involutive.bijective (fun x => funext fun i => by simp)) _ _
    (fun _ => rfl)

/-- Sign-reflection invariance with `|ρ|`: `E[Ψ(T_ρ f)] = E[Ψ(T_{|ρ|} f)]` for any `Ψ : ℝ → ℝ`. -/
theorem expect_noiseOp_abs_rho {N : ℕ} (Ψ : ℝ → ℝ) (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    expect (fun x => Ψ (noiseOp ρ f x)) = expect (fun x => Ψ (noiseOp |ρ| f x)) := by
  rcases le_or_gt 0 ρ with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, expect_noiseOp_neg_rho]

/-- At `|ρ| = 1`, `E[Ψ(T_ρ f)] = E[Ψ(f)]` for any `Ψ : ℝ → ℝ`. -/
theorem expect_noiseOp_abs_one {N : ℕ} (Ψ : ℝ → ℝ) {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hρ : |ρ| = 1) :
    expect (fun x => Ψ (noiseOp ρ f x)) = expect (fun x => Ψ (f x)) := by
  rw [expect_noiseOp_abs_rho Ψ ρ f, hρ]
  congr 1
  funext x
  rw [noiseOp_one]

/-- At `|ρ| = 1`, any Boolean `f` and even `Ψ` satisfy `E[Ψ(T_ρ f)] = Ψ(1)`. -/
theorem expect_noiseOp_abs_one_of_isBoolean {N : ℕ} {Ψ : ℝ → ℝ} (heven : ∀ t, Ψ (-t) = Ψ t)
    {f : (Fin N → Bool) → ℝ} (hB : IsBoolean f) {ρ : ℝ} (hρ : |ρ| = 1) :
    expect (fun x => Ψ (noiseOp ρ f x)) = Ψ 1 := by
  rw [expect_noiseOp_abs_one Ψ hρ]
  have hpt : ∀ x, Ψ (f x) = Ψ 1 := by
    intro x
    rcases hB x with h | h
    · rw [h]
    · rw [h, heven]
  simp_rw [hpt]
  exact expect_const (Ψ 1)

/-- Action of `noiseOp ρ` on a single coordinate `x_i`. -/
theorem noiseOp_coord {N : ℕ} (ρ : ℝ) (i : Fin N) (x : Fin N → Bool) :
    noiseOp ρ (fun y => if y i then (1 : ℝ) else -1) x = ρ * (if x i then 1 else -1) := by
  unfold noiseOp noiseKernel
  have hprod : ∀ y : Fin N → Bool,
      (∏ j, if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2) * (if y i then 1 else -1) =
        ∏ j, ((if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2) *
          if j = i then (if y j then 1 else -1) else 1) := by
    intro y
    rw [Finset.prod_mul_distrib]
    congr 1
    symm
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have h1 : ∏ j ∈ Finset.univ.erase i,
        (if j = i then (if y j then (1 : ℝ) else -1) else 1) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      simp [Finset.ne_of_mem_erase hj]
    rw [h1, mul_one]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun j b =>
    (if x j = b then (1 + ρ) / 2 else (1 - ρ) / 2) *
      if j = i then (if b then 1 else -1) else 1)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : (∑ b : Bool, (if x i = b then (1 + ρ) / 2 else (1 - ρ) / 2) *
      if i = i then (if b then 1 else -1) else 1) = ρ * (if x i then 1 else -1) := by
    have huniv : (Finset.univ : Finset Bool) = {true, false} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
    cases x i <;> simp <;> ring
  have hrest : ∏ j ∈ Finset.univ.erase i,
      (∑ b : Bool, (if x j = b then (1 + ρ) / 2 else (1 - ρ) / 2) *
        if j = i then (if b then 1 else -1) else 1) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    have huniv : (Finset.univ : Finset Bool) = {true, false} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
    cases x j <;> simp [hne] <;> ring
  rw [hi, hrest, mul_one]

/-- `noiseOp ρ` commutes with negation of the function. -/
theorem noiseOp_neg {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp ρ (fun y => -f y) x = -noiseOp ρ f x := by
  unfold noiseOp
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun y _ => by rw [mul_neg]

/-- On a dictator, `noiseOp ρ f x = ρ * f x`. -/
theorem noiseOp_dictator {N : ℕ} {ρ : ℝ} {f : (Fin N → Bool) → ℝ}
    (hd : IsDictator f) (x : Fin N → Bool) : noiseOp ρ f x = ρ * f x := by
  obtain ⟨i, hi | hi⟩ := hd
  · have h1 : noiseOp ρ f x = noiseOp ρ (fun y => if y i then (1 : ℝ) else -1) x := by
      unfold noiseOp
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hi y]
    rw [h1, noiseOp_coord, hi x]
  · have h1 : noiseOp ρ f x =
        noiseOp ρ (fun y => -(if y i then (1 : ℝ) else -1)) x := by
      unfold noiseOp
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hi y]
      cases h : y i <;> simp [h]
    rw [h1, noiseOp_neg, noiseOp_coord, hi x]
    cases h : x i <;> simp [h] <;> ring

/-- Any dictator attains `E[Ψ(T_ρ f)] = Ψ(|ρ|)` for every even potential `Ψ` and every `ρ : ℝ`. -/
theorem expect_noiseOp_dictator {N : ℕ} {Ψ : ℝ → ℝ} (heven : ∀ t, Ψ (-t) = Ψ t)
    {f : (Fin N → Bool) → ℝ} (hd : IsDictator f) (ρ : ℝ) :
    expect (fun x => Ψ (noiseOp ρ f x)) = Ψ |ρ| := by
  have hΨabs : Ψ |ρ| = Ψ ρ := by
    rcases le_or_gt 0 ρ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, heven]
  rw [hΨabs]
  have hpt : ∀ x, Ψ (noiseOp ρ f x) = Ψ ρ := by
    intro x
    rw [noiseOp_dictator hd x]
    obtain ⟨i, hi | hi⟩ := hd
    · rw [hi x]
      cases x i <;> simp [heven]
    · rw [hi x]
      cases x i <;> simp [heven]
  simp_rw [hpt]
  exact expect_const (Ψ ρ)

/-! ## §6. `D = Sq (1/2)` on `[-1, 1]` -/

/-- On `[-1, 1]`, `D(t) = √((1 + t)/2) + √((1 - t)/2)`. -/
theorem D_eq_add_sqrt {t : ℝ} (ht : |t| ≤ 1) :
    D t = Real.sqrt ((1 + t) / 2) + Real.sqrt ((1 - t) / 2) := by
  have ht' := abs_le.mp ht
  have h1 : 0 ≤ (1 + t) / 2 := by linarith
  have h2 : 0 ≤ (1 - t) / 2 := by linarith
  have h1t2 : 0 ≤ 1 - t ^ 2 := by nlinarith
  unfold D
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  congr 1
  rw [add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2, mul_assoc, ← Real.sqrt_mul h1]
  have hmul : (1 + t) / 2 * ((1 - t) / 2) = (1 - t ^ 2) / 4 := by ring
  have hsq4 : Real.sqrt 4 = (2 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hmul, Real.sqrt_div h1t2, hsq4]
  ring

/-- `D t = Sq (1/2) t` for `|t| ≤ 1`.
    (ADAPTATION: the hypothesis is needed — the unhypothesised `∀ t` statement is false:
    `D 2 = 1` while `Sq (1/2) 2 = √(3/2)`.) -/
theorem D_eq_Sq_half {t : ℝ} (ht : |t| ≤ 1) : D t = Sq (1 / 2) t := by
  rw [D_eq_add_sqrt ht]
  unfold Sq
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

/-! ## §7. Strict half-order inequality from the equality case -/

theorem isBounded_of_isBoolean {N : ℕ} {f : (Fin N → Bool) → ℝ} (hf : IsBoolean f) :
    IsBounded f := by
  intro x
  rcases hf x with h | h <;> rw [h] <;> norm_num

/-- Strict `Sq (1/2)` inequality for a balanced Boolean non-dictator at `0 < ρ < 1`.
    (ADAPTATION: takes the extra hypothesis `hFull : HalfFullBounded`. `hEq` alone yields
    `deficit ρ g ≠ 0` but not its sign; `0 ≤ deficit ρ g` is exactly `HalfFullBounded`.) -/
theorem sq_half_strict_of_halfEq (hEq : HalfFullBoundedEq) (hFull : HalfFullBounded)
    {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced g) (hB : IsBoolean g) (hnd : ¬ IsDictator g)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Sq (1 / 2) ρ < expect (fun x => Sq (1 / 2) (noiseOp ρ g x)) := by
  have habs : |ρ| = ρ := abs_of_pos hρ0
  have hρabs0 : 0 < |ρ| := by rw [habs]; exact hρ0
  have hρabs1 : |ρ| < 1 := by rw [habs]; exact hρ1
  have hρle1 : |ρ| ≤ 1 := hρabs1.le
  have hbd : IsBounded g := isBounded_of_isBoolean hB
  have hEqg := hEq N g ρ hbal hbd hρabs0 hρabs1
  have hne : deficit ρ g ≠ 0 := fun h => hnd (hEqg.mp h)
  have hge : 0 ≤ deficit ρ g := hFull N g ρ hbal hbd hρle1
  have hpos : 0 < deficit ρ g := lt_of_le_of_ne hge hne.symm
  have hD : ∀ x, D (noiseOp ρ g x) = Sq (1 / 2) (noiseOp ρ g x) := fun x =>
    D_eq_Sq_half (abs_noiseOp_le_one hbd hρle1 x)
  have hDρ : D ρ = Sq (1 / 2) ρ := D_eq_Sq_half hρle1
  unfold deficit at hpos
  rw [habs] at hpos
  simp_rw [hD] at hpos
  rw [hDρ] at hpos
  linarith

end Phase1


/-!
# Phase 1: convex-hull mechanism (platform-native port)

Minimal-diff port of the convex-hull mechanism from the upstream repo:

* `YuQ9/Reduction/SortHull.lean` lines 100-320 (`E_psi_comb`, `E_psi_comb_strict`,
  `hull_concave_aux`, `hull_concave_ineq`, `hull_concave_strict`,
  `even_strictConcave_bounded_and_eq`, `even_strictConvex_bounded_and_eq`);
* `QStab/Stage1/Hull.lean` lines 40-110 (`mem_fracPts`, `isBoolean_of_fracPts_eq_empty`,
  `card_fracPts_ne_one`).

Adaptations from upstream (see also the worker report):

* `QStab.E` / `QStab.T` / `QStab.IsBounded` / `QStab.IsBoolean` are replaced by the
  platform `expect` / `noiseOp` / `IsBounded` / `IsBoolean` from
  `Definitions.Def_SymQStabSpec` (textually identical definitions); `QStab.E f = 0` is
  replaced by `IsBalanced f`; `QStab.Hull.fracPts` by `SymQStab.Hull.fracPts`.
* The split step uses the already-proved platform card `SymQStab.Hull.split`, which
  gives the fractional-point cardinal inequalities directly (upstream's `exists_split`
  gave subset facts instead). In `hull_concave_strict` the missing `f₁ ≠ f₂`
  hypothesis of upstream is derived from the card inequalities plus `a + b = 1`.
* `hull_convex_ineq` / `hull_convex_strict` are NOT ported (not in the export list);
  `even_strictConvex_bounded_and_eq` is proved directly from
  `even_strictConcave_bounded_and_eq` applied to `-Ψ`, as upstream.
* The `expect` / `noiseOp` API lemmas needed here (`expect_add`, `expect_smul`,
  `expect_neg`, `expect_mono`, `expect_lt_of_le_of_lt`, `noiseOp_comb`,
  `abs_noiseOp_le_one`, `noiseOp_injective`) are proved inline in this file.
* `noiseOp_injective` is proved by an explicit inverse kernel (the per-coordinate
  inverse of the `2 × 2` kernel, whose determinant is `ρ`), NOT by upstream's Fourier
  route (`T_injective` via Walsh coefficients), which has no platform counterpart.
* `strictMonoOn_of_even_strictConvexOn` / `strictAntiOn_of_even_strictConcaveOn` are
  ported from `YuQ9/SpecSanity.lean` since `even_strictConcave_bounded_and_eq` needs
  the latter.
* The endpoint lemmas `expect_noiseOp_zero_of_isBalanced`,
  `expect_noiseOp_abs_one_of_isBoolean`, `expect_noiseOp_abs_rho`,
  `expect_noiseOp_dictator` are NOT proved here; they are referenced by name (proved
  in another lib file).
-/

open SymQStab.Spec
open SymQStab.Hull

namespace Phase1

/-! ## `expect` API (ported from upstream `YuQ9/Bridge/Defs.lean`) -/

theorem expect_add {N : ℕ} (f g : (Fin N → Bool) → ℝ) :
    expect (fun x => f x + g x) = expect f + expect g := by
  unfold expect
  rw [Finset.sum_add_distrib, add_div]

theorem expect_smul {N : ℕ} (c : ℝ) (f : (Fin N → Bool) → ℝ) :
    expect (fun x => c * f x) = c * expect f := by
  unfold expect
  rw [← Finset.mul_sum, mul_div_assoc]



theorem expect_lt_of_le_of_lt {N : ℕ} {f g : (Fin N → Bool) → ℝ} (h : ∀ x, f x ≤ g x)
    (x₀ : Fin N → Bool) (h₀ : f x₀ < g x₀) : expect f < expect g :=
  div_lt_div_of_pos_right (Finset.sum_lt_sum (fun x _ => h x) ⟨x₀, Finset.mem_univ _, h₀⟩)
    (by positivity)

/-! ## `noiseOp` API -/




/-! ## Injectivity of `noiseOp` for `ρ ≠ 0`, via an explicit inverse kernel

Upstream proves `QStab.T_injective` by Fourier expansion (`T_eq_sum_fc` and the
Walsh inversion formula), which has no platform counterpart in this file. Instead we
exhibit the inverse operator directly: the per-coordinate kernel
`[[(1+ρ)/2, (1-ρ)/2], [(1-ρ)/2, (1+ρ)/2]]` has determinant `ρ`, so its inverse is
`(1/ρ) * [[(1+ρ)/2, -(1-ρ)/2], [-(1-ρ)/2, (1+ρ)/2]]`, and the product kernel
inverts `noiseOp` by the sum–product interchange. -/






/-! ## Even potentials are monotone/antitone on `[0, 1]` (ported from `YuQ9/SpecSanity.lean`) -/



/-! ## Fractional points (ported from `QStab/Stage1/Hull.lean`, `ι` specialized to `Fin N`) -/

theorem mem_fracPts {N : ℕ} {f : (Fin N → Bool) → ℝ} {x : Fin N → Bool} :
    x ∈ SymQStab.Hull.fracPts f ↔ |f x| < 1 := by
  simp [SymQStab.Hull.fracPts]

/-- A bounded function without fractional points is Boolean. -/
theorem isBoolean_of_fracPts_eq_empty {N : ℕ} {f : (Fin N → Bool) → ℝ} (hf : IsBounded f)
    (h : SymQStab.Hull.fracPts f = ∅) :
    IsBoolean f := by
  intro x
  have hx : x ∉ SymQStab.Hull.fracPts f := by rw [h]; exact Finset.notMem_empty x
  rw [mem_fracPts, not_lt] at hx
  exact (abs_eq zero_le_one).mp (le_antisymm (hf x) hx)

/-- Parity: a balanced bounded function on a nonempty cube cannot have exactly one
fractional point. -/
theorem card_fracPts_ne_one {N : ℕ} [Nonempty (Fin N)] {f : (Fin N → Bool) → ℝ}
    (hf : IsBounded f) (hbal : IsBalanced f) :
    (SymQStab.Hull.fracPts f).card ≠ 1 := by
  intro h1
  obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp h1
  have hx0f : |f x0| < 1 := mem_fracPts.mp (by rw [hx0]; exact Finset.mem_singleton_self x0)
  have hpm : ∀ z, z ≠ x0 → f z = 1 ∨ f z = -1 := by
    intro z hz
    have hz' : z ∉ SymQStab.Hull.fracPts f := by rw [hx0]; simpa using hz
    rw [mem_fracPts, not_lt] at hz'
    exact (abs_eq zero_le_one).mp (le_antisymm (hf z) hz')
  have hsum : ∑ x, f x = 0 := hbal
  set s := (Finset.univ : Finset (Fin N → Bool)).erase x0 with hs_def
  -- every value off `x₀` is `2 [f z = 1] - 1`
  have hrest : ∑ z ∈ s, f z = ∑ z ∈ s, (2 * (if f z = 1 then (1 : ℝ) else 0) - 1) := by
    apply Finset.sum_congr rfl
    intro z hz
    rcases hpm z (Finset.ne_of_mem_erase hz) with h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    nsmul_eq_mul, mul_one] at hrest
  have hcard : (s.card : ℝ) + 1 = 2 ^ N := by
    have hthis := Finset.card_erase_add_one (Finset.mem_univ x0)
      (s := (Finset.univ : Finset (Fin N → Bool)))
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hthis
    rw [hs_def]
    exact_mod_cast hthis
  have htot := Finset.add_sum_erase (Finset.univ : Finset (Fin N → Bool)) f
    (Finset.mem_univ x0)
  obtain ⟨m, hm⟩ : ∃ m, N = m + 1 := by
    have h := Fintype.card_ne_zero (α := Fin N)
    rw [Fintype.card_fin] at h
    exact Nat.exists_eq_succ_of_ne_zero h
  have hN : (2 : ℝ) ^ N = 2 * 2 ^ m := by
    rw [hm, pow_succ]; ring
  rw [hN] at hcard
  set c := (s.filter (fun z => f z = 1)).card
  -- `f x₀ = 2^{m+1} - 1 - 2c` is an odd integer
  have key : f x0 = 2 * 2 ^ m - 1 - 2 * (c : ℝ) := by linarith
  rcases Nat.lt_or_ge c (2 ^ m) with hc | hc
  · have : (c : ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast hc
    have := (abs_lt.mp hx0f).2
    linarith
  · have : (2 : ℝ) ^ m ≤ c := by exact_mod_cast hc
    have := (abs_lt.mp hx0f).1
    linarith

/-! ## Concavity of `g ↦ E[Ψ(T_ρ g)]` on bounded functions
(ported from `YuQ9/Reduction/SortHull.lean`, `E_psi_comb` / `E_psi_comb_strict`) -/

private lemma E_psi_comb {N : ℕ} {Ψ : ℝ → ℝ} (hΨ : ConcaveOn ℝ (Set.Icc (-1) 1) Ψ)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) {f₁ f₂ : (Fin N → Bool) → ℝ} (h₁ : IsBounded f₁)
    (h₂ : IsBounded f₂) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * expect (fun x => Ψ (noiseOp ρ f₁ x)) + b * expect (fun x => Ψ (noiseOp ρ f₂ x)) ≤
      expect (fun x => Ψ (noiseOp ρ (fun y => a * f₁ y + b * f₂ y) x)) := by
  rw [← expect_smul, ← expect_smul, ← expect_add]
  apply expect_mono
  intro x
  rw [noiseOp_comb]
  have hx1 : noiseOp ρ f₁ x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (abs_noiseOp_le_one h₁ hρ x)
  have hx2 : noiseOp ρ f₂ x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (abs_noiseOp_le_one h₂ hρ x)
  simpa only [smul_eq_mul] using hΨ.2 hx1 hx2 ha hb hab

private lemma E_psi_comb_strict {N : ℕ} {Ψ : ℝ → ℝ}
    (hΨ : StrictConcaveOn ℝ (Set.Icc (-1) 1) Ψ)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (hρ0 : ρ ≠ 0) {f₁ f₂ : (Fin N → Bool) → ℝ} (h₁ : IsBounded f₁)
    (h₂ : IsBounded f₂) (hne : f₁ ≠ f₂) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    a * expect (fun x => Ψ (noiseOp ρ f₁ x)) + b * expect (fun x => Ψ (noiseOp ρ f₂ x)) <
      expect (fun x => Ψ (noiseOp ρ (fun y => a * f₁ y + b * f₂ y) x)) := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, noiseOp ρ f₁ x ≠ noiseOp ρ f₂ x := by
    by_contra h
    exact hne (noiseOp_injective hρ0 fun x => not_not.mp (not_exists.mp h x))
  have hI : ∀ g : (Fin N → Bool) → ℝ, IsBounded g → ∀ x, noiseOp ρ g x ∈ Set.Icc (-1 : ℝ) 1 :=
    fun g hg x => abs_le.mp (abs_noiseOp_le_one hg hρ x)
  rw [← expect_smul, ← expect_smul, ← expect_add]
  refine expect_lt_of_le_of_lt (fun x => ?_) x₀ ?_
  · rw [noiseOp_comb]
    simpa only [smul_eq_mul] using
      hΨ.concaveOn.2 (hI f₁ h₁ x) (hI f₂ h₂ x) ha.le hb.le hab
  · rw [noiseOp_comb]
    simpa only [smul_eq_mul] using hΨ.2 (hI f₁ h₁ x₀) (hI f₂ h₂ x₀) hx₀ ha hb hab

/-! ## Induction on the number of fractional points -/

private lemma hull_concave_aux {N : ℕ} [Nonempty (Fin N)] {Ψ : ℝ → ℝ}
    (hΨ : ConcaveOn ℝ (Set.Icc (-1) 1) Ψ) {ρ B : ℝ} (hρ : |ρ| ≤ 1)
    (hBool : ∀ g : (Fin N → Bool) → ℝ, IsBoolean g → IsBalanced g →
      B ≤ expect (fun x => Ψ (noiseOp ρ g x))) :
    ∀ n : ℕ, ∀ f : (Fin N → Bool) → ℝ, IsBounded f → IsBalanced f →
      (SymQStab.Hull.fracPts f).card ≤ n → B ≤ expect (fun x => Ψ (noiseOp ρ f x)) := by
  intro n
  induction n with
  | zero =>
    intro f hf hbal hn
    exact hBool f (isBoolean_of_fracPts_eq_empty hf
      (Finset.card_eq_zero.mp (Nat.le_zero.mp hn))) hbal
  | succ n ih =>
    intro f hf hbal hn
    by_cases h1 : (SymQStab.Hull.fracPts f).card ≤ 1
    · have h0 : (SymQStab.Hull.fracPts f).card = 0 := by
        have := card_fracPts_ne_one hf hbal
        omega
      exact hBool f (isBoolean_of_fracPts_eq_empty hf (Finset.card_eq_zero.mp h0)) hbal
    · replace h1 : 1 < (SymQStab.Hull.fracPts f).card := not_le.mp h1
      obtain ⟨f₁, f₂, a, b, ha, hb, hab, hcomb, hbal₁, hbd₁, hbal₂, hbd₂, hc₁, hc₂⟩ :=
        SymQStab.Hull.split N f hbal hf h1
      have e₁ := ih f₁ hbd₁ hbal₁ (by omega)
      have e₂ := ih f₂ hbd₂ hbal₂ (by omega)
      have hfeq : f = fun y => a * f₁ y + b * f₂ y := funext hcomb
      rw [hfeq]
      calc B = a * B + b * B := by rw [← add_mul, hab, one_mul]
        _ ≤ a * expect (fun x => Ψ (noiseOp ρ f₁ x))
            + b * expect (fun x => Ψ (noiseOp ρ f₂ x)) :=
          add_le_add (mul_le_mul_of_nonneg_left e₁ ha.le) (mul_le_mul_of_nonneg_left e₂ hb.le)
        _ ≤ _ := E_psi_comb hΨ hρ hbd₁ hbd₂ ha.le hb.le hab

/-- **Concave convex-hull lift (inequality):** for `N > 0`, `|ρ| ≤ 1`, and concave `Ψ` on
`[-1, 1]`, a lower bound `B ≤ E[Ψ(T_ρ g)]` for all balanced Boolean `g` extends to all
balanced bounded `f`. -/
theorem hull_concave_ineq {N : ℕ} (hN : 0 < N) {Ψ : ℝ → ℝ}
    (hΨ : ConcaveOn ℝ (Set.Icc (-1) 1) Ψ)
    {ρ B : ℝ} (hρ : |ρ| ≤ 1)
    (hBool : ∀ g : (Fin N → Bool) → ℝ, IsBalanced g → IsBoolean g →
      B ≤ expect (fun x => Ψ (noiseOp ρ g x)))
    {f : (Fin N → Bool) → ℝ} (hbal : IsBalanced f) (hbd : IsBounded f) :
    B ≤ expect (fun x => Ψ (noiseOp ρ f x)) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact hull_concave_aux hΨ hρ (fun g hgB hgE => hBool g hgE hgB) _ f hbd hbal le_rfl

/-- **Concave convex-hull lift (strictness):** for `N > 0`, `|ρ| ≤ 1`, `ρ ≠ 0`, and strictly
concave `Ψ` on `[-1, 1]`, any non-Boolean balanced bounded `f` strictly exceeds `B`. -/
theorem hull_concave_strict {N : ℕ} (hN : 0 < N) {Ψ : ℝ → ℝ}
    (hΨ : StrictConcaveOn ℝ (Set.Icc (-1) 1) Ψ)
    {ρ B : ℝ} (hρ : |ρ| ≤ 1) (hρ0 : ρ ≠ 0)
    (hBool : ∀ g : (Fin N → Bool) → ℝ, IsBalanced g → IsBoolean g →
      B ≤ expect (fun x => Ψ (noiseOp ρ g x)))
    {f : (Fin N → Bool) → ℝ} (hbal : IsBalanced f) (hbd : IsBounded f) (hnb : ¬ IsBoolean f) :
    B < expect (fun x => Ψ (noiseOp ρ f x)) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have h1 : 1 < (SymQStab.Hull.fracPts f).card := by
    have hne : (SymQStab.Hull.fracPts f).card ≠ 0 := fun h0 =>
      hnb (isBoolean_of_fracPts_eq_empty hbd (Finset.card_eq_zero.mp h0))
    have := card_fracPts_ne_one hbd hbal
    omega
  obtain ⟨f₁, f₂, a, b, ha, hb, hab, hcomb, hbal₁, hbd₁, hbal₂, hbd₂, hc₁, hc₂⟩ :=
    SymQStab.Hull.split N f hbal hbd h1
  -- Upstream's `exists_split` supplied `f₁ ≠ f₂`; the platform split does not, so
  -- derive it from the card inequalities: if `f₁ = f₂` then `f = f₁` (as `a + b = 1`),
  -- contradicting `(fracPts f₁).card < (fracPts f).card`.
  have hne : f₁ ≠ f₂ := by
    intro h12
    subst h12
    have hff : f = f₁ := by
      funext z
      have hz := hcomb z
      rw [← add_mul, hab, one_mul] at hz
      exact hz
    rw [hff] at hc₁
    exact lt_irrefl _ hc₁
  have e₁ : B ≤ expect (fun x => Ψ (noiseOp ρ f₁ x)) :=
    hull_concave_ineq hN hΨ.concaveOn hρ hBool hbal₁ hbd₁
  have e₂ : B ≤ expect (fun x => Ψ (noiseOp ρ f₂ x)) :=
    hull_concave_ineq hN hΨ.concaveOn hρ hBool hbal₂ hbd₂
  have hfeq : f = fun y => a * f₁ y + b * f₂ y := funext hcomb
  rw [hfeq]
  calc B = a * B + b * B := by rw [← add_mul, hab, one_mul]
    _ ≤ a * expect (fun x => Ψ (noiseOp ρ f₁ x)) + b * expect (fun x => Ψ (noiseOp ρ f₂ x)) :=
      add_le_add (mul_le_mul_of_nonneg_left e₁ ha.le) (mul_le_mul_of_nonneg_left e₂ hb.le)
    _ < _ := E_psi_comb_strict hΨ hρ hρ0 hbd₁ hbd₂ hne ha hb hab

/-! ## Master even-potential bounded + equality combinators -/

/-- For any even strictly concave `Ψ` on `[-1, 1]`, strict inequality for balanced Boolean
non-dictators at `0 < ρ < 1` implies the full bounded inequality across `|ρ| ≤ 1` AND full
dictator-only equality characterization across `0 < |ρ| < 1`. -/
theorem even_strictConcave_bounded_and_eq {Ψ : ℝ → ℝ}
    (heven : ∀ t, Ψ (-t) = Ψ t) (hconc : StrictConcaveOn ℝ (Set.Icc (-1) 1) Ψ)
    (hpos : ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < ρ → ρ < 1 →
        Ψ ρ < expect (fun x => Ψ (noiseOp ρ f x))) :
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → |ρ| ≤ 1 →
        Ψ |ρ| ≤ expect (fun x => Ψ (noiseOp ρ f x))) ∧
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 →
        (expect (fun x => Ψ (noiseOp ρ f x)) = Ψ |ρ| ↔ IsDictator f)) := by
  have hanti := strictAntiOn_of_even_strictConcaveOn heven hconc
  -- First establish the Boolean inequality for all `|ρ| ≤ 1`.
  have hBoolAll : ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → |ρ| ≤ 1 →
        Ψ |ρ| ≤ expect (fun x => Ψ (noiseOp ρ g x)) := by
    intro N g ρ hbal hB hρ1
    rcases (abs_nonneg ρ).eq_or_lt with hρ0 | hρ0
    · have hzero : ρ = 0 := abs_eq_zero.mp hρ0.symm
      subst hzero
      rw [abs_zero, expect_noiseOp_zero_of_isBalanced Ψ hbal]
    · rcases hρ1.eq_or_lt with hρeq | hρlt
      · rw [expect_noiseOp_abs_one_of_isBoolean heven hB hρeq, hρeq]
      · rw [expect_noiseOp_abs_rho Ψ ρ g]
        by_cases hd : IsDictator g
        · rw [expect_noiseOp_dictator heven hd |ρ|, abs_abs]
        · exact (hpos N g |ρ| hbal hB hd hρ0 hρlt).le
  -- Lift to bounded functions across all `N` and `|ρ| ≤ 1`.
  have hBdd : ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → |ρ| ≤ 1 →
        Ψ |ρ| ≤ expect (fun x => Ψ (noiseOp ρ f x)) := by
    intro N f ρ hbal hbd hρ1
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have huniv : ∀ x : Fin 0 → Bool, (Finset.univ : Finset (Fin 0 → Bool)) = {x} := by
        intro x; ext y; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i
        exact i.elim0
      have h0 : ∀ x : Fin 0 → Bool, f x = 0 := by
        intro x; have h := hbal; rwa [IsBalanced, huniv x, Finset.sum_singleton] at h
      have hexp : expect (fun x => Ψ (noiseOp ρ f x)) = Ψ 0 := by
        rw [expect, huniv Fin.elim0, Finset.sum_singleton]; norm_num [noiseOp, h0]
      rw [hexp]
      exact hanti.antitoneOn ⟨le_rfl, zero_le_one⟩ ⟨abs_nonneg ρ, hρ1⟩ (abs_nonneg ρ)
    · exact hull_concave_ineq hN hconc.concaveOn hρ1
        (fun g hgb hgB => hBoolAll N g ρ hgb hgB hρ1) hbal hbd
  refine ⟨hBdd, ?_⟩
  intro N f ρ hbal hbd hρ0 hρ1
  refine ⟨fun heq => ?_, fun hd => expect_noiseOp_dictator heven hd ρ⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have huniv : ∀ x : Fin 0 → Bool, (Finset.univ : Finset (Fin 0 → Bool)) = {x} := by
      intro x; ext y; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i
      exact i.elim0
    have h0 : ∀ x : Fin 0 → Bool, f x = 0 := by
      intro x; have h := hbal; rwa [IsBalanced, huniv x, Finset.sum_singleton] at h
    have hexp : expect (fun x => Ψ (noiseOp ρ f x)) = Ψ 0 := by
      rw [expect, huniv Fin.elim0, Finset.sum_singleton]; norm_num [noiseOp, h0]
    have hlt := hanti ⟨le_rfl, zero_le_one⟩ ⟨hρ0.le, hρ1.le⟩ hρ0
    linarith
  · by_cases hB : IsBoolean f
    · by_contra hnd
      rw [expect_noiseOp_abs_rho Ψ ρ f] at heq
      have hlt := hpos N f |ρ| hbal hB hnd hρ0 hρ1
      linarith
    · have hρne : ρ ≠ 0 := abs_pos.mp hρ0
      have hlt := hull_concave_strict hN hconc hρ1.le hρne
        (fun g hgb hgB => hBoolAll N g ρ hgb hgB hρ1.le) hbal hbd hB
      linarith

/-- Dual combinator for any even strictly convex `Ψ` on `[-1, 1]`. -/
theorem even_strictConvex_bounded_and_eq {Ψ : ℝ → ℝ}
    (heven : ∀ t, Ψ (-t) = Ψ t) (hconv : StrictConvexOn ℝ (Set.Icc (-1) 1) Ψ)
    (hneg : ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < ρ → ρ < 1 →
        expect (fun x => Ψ (noiseOp ρ f x)) < Ψ ρ) :
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → |ρ| ≤ 1 →
        expect (fun x => Ψ (noiseOp ρ f x)) ≤ Ψ |ρ|) ∧
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 →
        (expect (fun x => Ψ (noiseOp ρ f x)) = Ψ |ρ| ↔ IsDictator f)) := by
  have h := even_strictConcave_bounded_and_eq (Ψ := fun t => -Ψ t)
    (fun t => by rw [heven]) hconv.neg (fun N f ρ hbal hB hnd h0 h1 => by
      rw [expect_neg]; linarith [hneg N f ρ hbal hB hnd h0 h1])
  refine ⟨fun N f ρ hbal hbd hρ1 => ?_, fun N f ρ hbal hbd hρ0 hρ1 => ?_⟩
  · have h1 := h.1 N f ρ hbal hbd hρ1
    rw [expect_neg] at h1
    linarith
  · have h2 := h.2 N f ρ hbal hbd hρ0 hρ1
    rw [expect_neg, neg_inj] at h2
    exact h2

end Phase1


/-!
# Phase 1 library: bridge gap lemmas (assembly file)

Lemmas that the four translation workers' files reference by name but that no
lib file proved, plus the two `delta_two_neg` / `exists_abs_noiseOp_ne_rho`
inputs that upstream proves by Fourier analysis.

* `Sq_abs`, `Sq_zero_exp`, `Sq_two_exp`, `h2_half_abs`: verbatim ports of
  `YuQ9/SpecSanity.lean` (lines 42-57, 96), using `Sq_neg` / `h2_half_neg`
  from `lib_api`.
* `exists_pos_neg_of_balanced_boolean`, `abs_noiseOp_lt_one_of_balanced_boolean`:
  verbatim ports of `YuQ9/Bridge/Defs.lean` (lines 245-268, 269-308), using
  `sum_noiseKernel` / `isBounded_of_isBoolean` from `lib_api`.
* `exists_abs_noiseOp_ne_rho`: NOT the upstream Fourier proof. Upstream proves
  it from the strict `L^2` contraction `expect_noiseOp_sq_lt_sq_of_not_dictator`
  (Parseval over `QStab.fc`, which has no platform counterpart). Here it is
  proved from the PROVED platform card
  `SymQStab.Nine.intervalInterpolationMid` at `q = 2`:
  `E[Sq 2 (T f)] < Sq 2 ρ` is exactly `E[(T f)^2] < ρ^2` via `Sq_two_exp`,
  and `|T f| ≡ ρ` would force `E[(T f)^2] = ρ^2`.
  `delta_two_neg` in `lib_descartes2` is patched at assembly to the same donor.

This file is never checked standalone: it is concatenated into the four card
proof files (after `lib_api` and `lib_hull`, before `lib_descartes1` /
`lib_descartes2`), where `expect_smul` / `expect_add` (from `lib_hull`) and
`expect_const` (from `lib_api`) are in scope. No `sorry`.
-/

open SymQStab.Spec

namespace Phase1

/-! ## `Sq` / `h2` absolute-value and endpoint identities (SpecSanity) -/

theorem Sq_abs (q t : ℝ) : Sq q |t| = Sq q t := by
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, Sq_neg]

theorem Sq_zero_exp {t : ℝ} : Sq 0 t = 2 := by
  unfold Sq
  simp only [Real.rpow_zero]
  norm_num

theorem Sq_two_exp (t : ℝ) : Sq 2 t = (1 + t ^ 2) / 2 := by
  unfold Sq
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  ring

theorem h2_half_abs (t : ℝ) : h2 ((1 + |t|) / 2) = h2 ((1 + t) / 2) := by
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, h2_half_neg]

/-! ## Strict interior bound `|T_ρ f| < 1` (Bridge) -/

/-- Any balanced Boolean function takes both `+1` and `-1`. -/
theorem exists_pos_neg_of_balanced_boolean {N : ℕ} {f : (Fin N → Bool) → ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) :
    (∃ y₁, f y₁ = 1) ∧ (∃ y₂, f y₂ = -1) := by
  have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hcard : ∑ _x : Fin N → Bool, (1 : ℝ) = 2 ^ N := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  constructor
  · by_contra hno
    push Not at hno
    have hall : ∀ y, f y = -1 := fun y => (hB y).resolve_left (hno y)
    have hsum : ∑ y, f y = -(2 : ℝ) ^ N := by
      simp_rw [hall, Finset.sum_neg_distrib, hcard]
    rw [IsBalanced] at hbal
    linarith
  · by_contra hno
    push Not at hno
    have hall : ∀ y, f y = 1 := fun y => (hB y).resolve_right (hno y)
    have hsum : ∑ y, f y = (2 : ℝ) ^ N := by
      simp_rw [hall, hcard]
    rw [IsBalanced] at hbal
    linarith

/-- For any balanced Boolean `f` and `|ρ| < 1`, `|(T_ρ f)(x)| < 1` strictly at every `x`. -/
theorem abs_noiseOp_lt_one_of_balanced_boolean {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) (hρ : |ρ| < 1) (x : Fin N → Bool) :
    |noiseOp ρ f x| < 1 := by
  obtain ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ := exists_pos_neg_of_balanced_boolean hbal hB
  have hρ' := abs_lt.mp hρ
  have hK : ∀ y : Fin N → Bool, 0 < noiseKernel ρ x y := by
    intro y
    unfold noiseKernel
    apply Finset.prod_pos
    intro i _
    split_ifs <;> linarith
  have hsumK : ∑ y, noiseKernel ρ x y = 1 := sum_noiseKernel ρ x
  have hbd : IsBounded f := isBounded_of_isBoolean hB
  rw [abs_lt]
  constructor
  · have hpos : 0 < 1 + noiseOp ρ f x := by
      rw [← hsumK, noiseOp, ← Finset.sum_add_distrib]
      refine Finset.sum_pos' (fun y _ => ?_) ⟨y₁, Finset.mem_univ _, ?_⟩
      · have hfy := (abs_le.mp (hbd y)).1
        have : noiseKernel ρ x y + noiseKernel ρ x y * f y = noiseKernel ρ x y * (1 + f y) := by ring
        rw [this]
        exact mul_nonneg (hK y).le (by linarith)
      · rw [hy₁]; linarith [hK y₁]
    linarith
  · have hpos : 0 < 1 - noiseOp ρ f x := by
      rw [← hsumK, noiseOp, ← Finset.sum_sub_distrib]
      refine Finset.sum_pos' (fun y _ => ?_) ⟨y₂, Finset.mem_univ _, ?_⟩
      · have hfy := (abs_le.mp (hbd y)).2
        have : noiseKernel ρ x y - noiseKernel ρ x y * f y = noiseKernel ρ x y * (1 - f y) := by ring
        rw [this]
        exact mul_nonneg (hK y).le (by linarith)
      · rw [hy₂]; linarith [hK y₂]
    linarith

/-! ## `|T_ρ f|` is not identically `ρ` (via the Proved `q = 2` interpolation card) -/

/-- For any balanced Boolean non-dictator `f` and `0 < ρ < 1`,
`|T_ρ f|` cannot equal `ρ` everywhere. -/
theorem exists_abs_noiseOp_ne_rho {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) (hnd : ¬ IsDictator f)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ x : Fin N → Bool, |noiseOp ρ f x| ≠ ρ := by
  by_contra hall
  push Not at hall
  have hsq : expect (fun x => noiseOp ρ f x ^ 2) = ρ ^ 2 := by
    have hpt : ∀ x, noiseOp ρ f x ^ 2 = ρ ^ 2 := fun x => by
      rw [← sq_abs, hall x]
    simp_rw [hpt]
    exact expect_const (ρ ^ 2)
  have h2 := SymQStab.Nine.intervalInterpolationMid N f ρ hbal hB hnd hρ0 hρ1 2
    (by norm_num) (by norm_num)
  simp only [Sq_two_exp] at h2
  have hLHS : expect (fun x => (1 + noiseOp ρ f x ^ 2) / 2)
      = (1 / 2 : ℝ) * (1 + expect (fun x => noiseOp ρ f x ^ 2)) := by
    have hrew : (fun x => (1 + noiseOp ρ f x ^ 2) / 2) =
        fun x => (1 / 2 : ℝ) * (1 + noiseOp ρ f x ^ 2) := by funext x; ring
    rw [hrew, expect_smul, expect_add, expect_const]
  rw [hLHS] at h2
  linarith

end Phase1
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Reduction.Descartes`: Exponential Descartes Rule of Signs & Real-`q` Reductions

Proves from Mathlib calculus (Rolle's theorem + Laguerre shift-at-sign-change induction):

1. **Exponential Descartes Rule of Signs with Multiplicities (`exp_descartes`):**
   For any nonempty finite exponential sum `F(x) = ∑_{(c, a) ∈ L} c · exp(a x)` with strictly
   increasing exponents and nonzero coefficients, any strictly increasing witness of real zeros with
   multiplicities satisfies `totalMult rs ≤ signChanges (L.map Prod.fst)`.
2. **Application to `Δ(q) := E[S_q(T_ρ f)] - S_q(ρ)`** for any balanced Boolean non-dictator `f`
   and `ρ ∈ (0, 1)`:
   - Merges coincident positive bases into a valid exponential list with at most `2` negative
     coefficients (`u_± = (1 ± ρ)/2`), hence at most `4` sign changes (`signChanges ≤ 4`).
   - Combines with `YuHalf` (`Δ(1/2) > 0`), `Δ(0) = Δ(1) = 0`, `Δ(2) < 0`, and asymptotics as
     `q → ±∞` (when `max_x |T_ρ f(x)| > ρ`; otherwise pointwise monotonicity gives every strict
     inequality directly) to prove:
     * **Strict `q ∈ [1/2, 1)`** (`delta_pos_Ico_half_one`): `S_q(ρ) < E[S_q(T_ρ f)]`.
     * **Strict Balanced Courtade–Kumar (`q = 1`)** (`ck_strict_boolean`):
       `h_2((1 + ρ)/2) < E[h_2((1 + T_ρ f)/2)]`.
     * **Strict `q ∈ (1, 2]`** (`delta_neg_Ioc_one_two`): `E[S_q(T_ρ f)] < S_q(ρ)`.
     * **`q = 9` endpoint-to-interval reductions** (`delta_neg_Ioc_one_nine_of_nine_neg` and
       `delta_nonpos_Icc_one_nine_of_nine_nonpos`): `Δ(9) < 0 ⟹ Δ(q) < 0` on `(1, 9]` and
       `Δ(9) ≤ 0 ⟹ Δ(q) ≤ 0` on `[1, 9]`.
-/

namespace Phase1

open Filter Topology

/-! ## Part 1: Exponential Sums, Smoothness, and Sign Changes -/

/-- Finite exponential sum `∑_{(c, a) ∈ L} c · exp(a · x)`. -/
noncomputable def expSum (L : List (ℝ × ℝ)) (x : ℝ) : ℝ :=
  (L.map fun p => p.1 * Real.exp (p.2 * x)).sum

/-- Valid exponential list: all coefficients nonzero and exponents strictly increasing. -/
def ValidExpList (L : List (ℝ × ℝ)) : Prop :=
  (∀ p ∈ L, p.1 ≠ 0) ∧ (L.map Prod.snd).Pairwise (· < ·)

/-- Number of strict sign changes in a list of real numbers. -/
noncomputable def signChanges : List ℝ → ℕ
  | [] => 0
  | [_] => 0
  | c₁ :: c₂ :: rest => (if c₁ * c₂ < 0 then 1 else 0) + signChanges (c₂ :: rest)

/-- `F` has iterated derivatives of all orders on `ℝ`. -/
def Smooth (F : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, Differentiable ℝ (deriv^[k] F)

/-- A root-multiplicity witness for `F`: strictly increasing points `(r, m)` with `m ≥ 1` and
`F^{(k)}(r) = 0` for all `k < m`. -/
def RootWitness (F : ℝ → ℝ) (rs : List (ℝ × ℕ)) : Prop :=
  (rs.map Prod.fst).Pairwise (· < ·) ∧
    ∀ p ∈ rs, 1 ≤ p.2 ∧ ∀ k < p.2, deriv^[k] F p.1 = 0

/-- Total multiplicity of a root witness. -/
def totalMult (rs : List (ℝ × ℕ)) : ℕ :=
  (rs.map Prod.snd).sum

/-! ### Derivatives and Smoothness of `expSum` -/

lemma expSum_nil (x : ℝ) : expSum [] x = 0 := rfl

lemma expSum_cons (p : ℝ × ℝ) (L : List (ℝ × ℝ)) (x : ℝ) :
    expSum (p :: L) x = p.1 * Real.exp (p.2 * x) + expSum L x := rfl

lemma hasDerivAt_expSum (L : List (ℝ × ℝ)) (x : ℝ) :
    HasDerivAt (expSum L) (expSum (L.map fun p => (p.1 * p.2, p.2)) x) x := by
  induction L with
  | nil =>
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  | cons p L ih =>
    have hlin : HasDerivAt (fun t : ℝ => p.2 * t) p.2 x := by
      simpa using (hasDerivAt_id x).const_mul p.2
    have hterm : HasDerivAt (fun t => p.1 * Real.exp (p.2 * t))
        ((p.1 * p.2) * Real.exp (p.2 * x)) x :=
      (hlin.exp.const_mul p.1).congr_deriv (by ring)
    have hsum : HasDerivAt (fun t => p.1 * Real.exp (p.2 * t) + expSum L t)
        ((p.1 * p.2) * Real.exp (p.2 * x) + expSum (L.map fun p => (p.1 * p.2, p.2)) x) x :=
      hterm.add ih
    exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)

lemma differentiable_expSum (L : List (ℝ × ℝ)) : Differentiable ℝ (expSum L) :=
  fun x => (hasDerivAt_expSum L x).differentiableAt

lemma deriv_expSum (L : List (ℝ × ℝ)) :
    deriv (expSum L) = expSum (L.map fun p => (p.1 * p.2, p.2)) := by
  funext x
  exact (hasDerivAt_expSum L x).deriv

lemma smooth_expSum (L : List (ℝ × ℝ)) : Smooth (expSum L) := by
  intro k
  induction k generalizing L with
  | zero => exact differentiable_expSum L
  | succ k ih =>
    rw [Function.iterate_succ_apply, deriv_expSum]
    exact ih _

lemma exp_mul_expSum (b : ℝ) (L : List (ℝ × ℝ)) (x : ℝ) :
    Real.exp (b * x) * expSum L x = expSum (L.map fun p => (p.1, p.2 + b)) x := by
  induction L with
  | nil => simp [expSum]
  | cons p L ih =>
    simp only [expSum_cons, List.map_cons, mul_add, ih]
    congr 1
    rw [show p.1 * Real.exp ((p.2 + b) * x) = p.1 * (Real.exp (p.2 * x) * Real.exp (b * x)) by
      rw [add_mul, Real.exp_add]]
    ring

lemma smooth_deriv {F : ℝ → ℝ} (hF : Smooth F) : Smooth (deriv F) := by
  intro k
  rw [← Function.iterate_succ_apply]
  exact hF (k + 1)

lemma smooth_add {F G : ℝ → ℝ} (hF : Smooth F) (hG : Smooth G) :
    Smooth (fun x => F x + G x) ∧
      ∀ k x, deriv^[k] (fun t => F t + G t) x = deriv^[k] F x + deriv^[k] G x := by
  have heq : ∀ k, deriv^[k] (fun t => F t + G t) = fun x => deriv^[k] F x + deriv^[k] G x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      funext x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact deriv_add (hF k x) (hG k x)
  refine ⟨fun k => ?_, fun k x => congrFun (heq k) x⟩
  rw [heq k]
  exact (hF k).add (hG k)

lemma smooth_const_mul {F : ℝ → ℝ} (c : ℝ) (hF : Smooth F) :
    Smooth (fun x => c * F x) ∧
      ∀ k x, deriv^[k] (fun t => c * F t) x = c * deriv^[k] F x := by
  have heq : ∀ k, deriv^[k] (fun t => c * F t) = fun x => c * deriv^[k] F x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      funext x
      rw [Function.iterate_succ_apply']
      exact deriv_const_mul c (hF k x)
  refine ⟨fun k => ?_, fun k x => congrFun (heq k) x⟩
  rw [heq k]
  exact (hF k).const_mul c

/-- Multiplying a smooth function by `exp(c x)` preserves vanishing of the first `m` derivatives. -/
lemma iterDeriv_exp_mul_eq_zero :
    ∀ (m : ℕ) (F : ℝ → ℝ) (c r : ℝ), Smooth F →
      (∀ k < m, deriv^[k] F r = 0) →
      ∀ k < m, deriv^[k] (fun x => Real.exp (c * x) * F x) r = 0 := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ k hk; omega
  | succ m ih =>
    intro F c r hF hzero k hk
    cases k with
    | zero =>
      simp only [Function.iterate_zero, id_eq]
      have h0 : F r = 0 := hzero 0 (Nat.zero_lt_succ m)
      rw [h0, mul_zero]
    | succ k =>
      rw [Function.iterate_succ_apply]
      have hderivG : deriv (fun x => Real.exp (c * x) * F x) =
          fun x => Real.exp (c * x) * (c * F x + deriv F x) := by
        funext x
        have he : HasDerivAt (fun t => Real.exp (c * t)) (c * Real.exp (c * x)) x := by
          have hlin : HasDerivAt (fun t : ℝ => c * t) c x := by
            simpa using (hasDerivAt_id x).const_mul c
          exact hlin.exp.congr_deriv (by ring)
        have hf : HasDerivAt F (deriv F x) x := (hF 0 x).hasDerivAt
        have hmul : HasDerivAt (fun t => Real.exp (c * t) * F t)
            (c * Real.exp (c * x) * F x + Real.exp (c * x) * deriv F x) x := he.mul hf
        rw [hmul.deriv]
        ring
      rw [hderivG]
      let F₁ : ℝ → ℝ := fun x => c * F x + deriv F x
      have hcm := smooth_const_mul c hF
      have hadd := smooth_add hcm.1 (smooth_deriv hF)
      have hzero₁ : ∀ j < m, deriv^[j] F₁ r = 0 := by
        intro j hj
        rw [hadd.2 j r, hcm.2 j r, ← Function.iterate_succ_apply]
        rw [hzero j (by omega), hzero (j + 1) (by omega)]
        ring
      exact ih F₁ c r hadd.1 hzero₁ k (by omega)

/-! ### Sign Changes Combinatorics -/

lemma sameSign_of_signChanges_zero :
    ∀ (cs : List ℝ), (∀ c ∈ cs, c ≠ 0) → signChanges cs = 0 →
      (∀ c ∈ cs, 0 < c) ∨ (∀ c ∈ cs, c < 0) := by
  intro cs
  induction cs with
  | nil => intro _ _; left; intro _ h; simp at h
  | cons c rest ih =>
    cases rest with
    | nil =>
      intro hne _
      rcases lt_or_gt_of_ne (hne c (List.mem_cons_self ..)) with hlt | hgt
      · right; intro x hx; rw [List.mem_singleton.mp hx]; exact hlt
      · left; intro x hx; rw [List.mem_singleton.mp hx]; exact hgt
    | cons c₂ tail =>
      intro hne hsc
      simp only [signChanges] at hsc
      have hprod : ¬ c * c₂ < 0 := by
        intro hlt; simp [hlt] at hsc
      have hsc' : signChanges (c₂ :: tail) = 0 := by
        simp [hprod] at hsc; exact hsc
      have hne' : ∀ x ∈ c₂ :: tail, x ≠ 0 := fun x hx => hne x (List.mem_cons_of_mem c hx)
      have hc0 : c ≠ 0 := hne c (List.mem_cons_self ..)
      rcases ih hne' hsc' with hpos | hneg
      · left
        have hc₂pos : 0 < c₂ := hpos c₂ (List.mem_cons_self ..)
        have hcpos : 0 < c := by
          rcases lt_or_gt_of_ne hc0 with hlt | hgt
          · exact absurd (mul_neg_of_neg_of_pos hlt hc₂pos) hprod
          · exact hgt
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hcpos
        · exact hpos x hx'
      · right
        have hc₂neg : c₂ < 0 := hneg c₂ (List.mem_cons_self ..)
        have hcneg : c < 0 := by
          rcases lt_or_gt_of_ne hc0 with hlt | hgt
          · exact hlt
          · exact absurd (mul_neg_of_pos_of_neg hgt hc₂neg) hprod
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hcneg
        · exact hneg x hx'

lemma expSum_pos_of_pos {L : List (ℝ × ℝ)} (hne : L ≠ []) (hpos : ∀ p ∈ L, 0 < p.1) (x : ℝ) :
    0 < expSum L x := by
  induction L with
  | nil => exact absurd rfl hne
  | cons p L ih =>
    rw [expSum_cons]
    have hp : 0 < p.1 * Real.exp (p.2 * x) :=
      mul_pos (hpos p (List.mem_cons_self ..)) (Real.exp_pos _)
    cases L with
    | nil => simpa [expSum] using hp
    | cons q tail =>
      have htail : 0 < expSum (q :: tail) x :=
        ih (List.cons_ne_nil _ _) (fun r hr => hpos r (List.mem_cons_of_mem p hr))
      linarith

lemma expSum_neg_of_neg {L : List (ℝ × ℝ)} (hne : L ≠ []) (hneg : ∀ p ∈ L, p.1 < 0) (x : ℝ) :
    expSum L x < 0 := by
  induction L with
  | nil => exact absurd rfl hne
  | cons p L ih =>
    rw [expSum_cons]
    have hp : p.1 * Real.exp (p.2 * x) < 0 :=
      mul_neg_of_neg_of_pos (hneg p (List.mem_cons_self ..)) (Real.exp_pos _)
    cases L with
    | nil => simpa [expSum] using hp
    | cons q tail =>
      have htail : expSum (q :: tail) x < 0 :=
        ih (List.cons_ne_nil _ _) (fun r hr => hneg r (List.mem_cons_of_mem p hr))
      linarith

lemma expSum_ne_zero_of_signChanges_zero {L : List (ℝ × ℝ)} (hV : ValidExpList L)
    (hne : L ≠ []) (hsc : signChanges (L.map Prod.fst) = 0) (x : ℝ) :
    expSum L x ≠ 0 := by
  have hne_cs : ∀ c ∈ L.map Prod.fst, c ≠ 0 := by
    intro c hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    exact hV.1 p hp
  rcases sameSign_of_signChanges_zero (L.map Prod.fst) hne_cs hsc with hpos | hneg
  · exact (expSum_pos_of_pos hne (fun p hp => hpos p.1 (List.mem_map_of_mem hp)) x).ne'
  · exact (expSum_neg_of_neg hne (fun p hp => hneg p.1 (List.mem_map_of_mem hp)) x).ne

lemma exists_signChange_split :
    ∀ (L : List (ℝ × ℝ)), 0 < signChanges (L.map Prod.fst) →
      ∃ L₁ p₁ p₂ L₂, L = L₁ ++ p₁ :: p₂ :: L₂ ∧ p₁.1 * p₂.1 < 0 := by
  intro L
  induction L with
  | nil => intro h; simp [signChanges] at h
  | cons p₁ rest ih =>
    cases rest with
    | nil => intro h; simp [signChanges] at h
    | cons p₂ tail =>
      intro h
      simp only [List.map_cons, signChanges] at h
      by_cases hlt : p₁.1 * p₂.1 < 0
      · exact ⟨[], p₁, p₂, tail, rfl, hlt⟩
      · simp only [hlt, ↓reduceIte, zero_add] at h
        obtain ⟨L₁, q₁, q₂, L₂, heq, hq⟩ := ih h
        exact ⟨p₁ :: L₁, q₁, q₂, L₂, by simp [heq], hq⟩

lemma signChanges_append (a₁ : List ℝ) (x y : ℝ) (a₂ : List ℝ) :
    signChanges (a₁ ++ x :: y :: a₂) =
      signChanges (a₁ ++ [x]) + (if x * y < 0 then 1 else 0) + signChanges (y :: a₂) := by
  induction a₁ with
  | nil => simp [signChanges]
  | cons z rest ih =>
    cases rest with
    | nil =>
      simp [signChanges]
      omega
    | cons w rest' =>
      simp only [List.cons_append, signChanges] at ih ⊢
      omega

lemma signChanges_map_pos :
    ∀ (ws : List (ℝ × ℝ)), (∀ p ∈ ws, 0 < p.2) →
      signChanges (ws.map fun p => p.1 * p.2) = signChanges (ws.map Prod.fst) := by
  intro ws
  induction ws with
  | nil => intro _; rfl
  | cons p rest ih =>
    cases rest with
    | nil => intro _; rfl
    | cons q tail =>
      intro hpos
      have hp : 0 < p.2 := hpos p (List.mem_cons_self ..)
      have hq : 0 < q.2 := hpos q (List.mem_cons_of_mem p (List.mem_cons_self ..))
      have hiff : (p.1 * p.2) * (q.1 * q.2) < 0 ↔ p.1 * q.1 < 0 := by
        have hpos_prod : 0 < p.2 * q.2 := mul_pos hp hq
        rw [show (p.1 * p.2) * (q.1 * q.2) = (p.1 * q.1) * (p.2 * q.2) by ring]
        constructor <;> intro h <;> nlinarith
      simp only [List.map_cons, signChanges, hiff]
      congr 1
      exact ih (fun r hr => hpos r (List.mem_cons_of_mem p hr))

lemma signChanges_map_neg :
    ∀ (ws : List (ℝ × ℝ)), (∀ p ∈ ws, p.2 < 0) →
      signChanges (ws.map fun p => p.1 * p.2) = signChanges (ws.map Prod.fst) := by
  intro ws
  induction ws with
  | nil => intro _; rfl
  | cons p rest ih =>
    cases rest with
    | nil => intro _; rfl
    | cons q tail =>
      intro hneg
      have hp : p.2 < 0 := hneg p (List.mem_cons_self ..)
      have hq : q.2 < 0 := hneg q (List.mem_cons_of_mem p (List.mem_cons_self ..))
      have hiff : (p.1 * p.2) * (q.1 * q.2) < 0 ↔ p.1 * q.1 < 0 := by
        have hpos_prod : 0 < p.2 * q.2 := mul_pos_of_neg_of_neg hp hq
        rw [show (p.1 * p.2) * (q.1 * q.2) = (p.1 * q.1) * (p.2 * q.2) by ring]
        constructor <;> intro h <;> nlinarith
      simp only [List.map_cons, signChanges, hiff]
      congr 1
      exact ih (fun r hr => hneg r (List.mem_cons_of_mem p hr))

lemma signChanges_shift {L L₁ L₂ : List (ℝ × ℝ)} {p₁ p₂ : ℝ × ℝ}
    (hV : ValidExpList L) (hsplit : L = L₁ ++ p₁ :: p₂ :: L₂) (hchg : p₁.1 * p₂.1 < 0) :
    let b := (p₁.2 + p₂.2) / 2
    let L' := L.map fun p => (p.1 * (p.2 - b), p.2 - b)
    ValidExpList L' ∧ L' ≠ [] ∧
      signChanges (L'.map Prod.fst) + 1 = signChanges (L.map Prod.fst) := by
  intro b L'
  have hpw := hV.2
  rw [hsplit, List.map_append, List.map_cons, List.map_cons] at hpw
  have hpw_app := List.pairwise_append.mp hpw
  have hp1_lt_p2 : p₁.2 < p₂.2 := (List.pairwise_cons.mp hpw_app.2.1).1 p₂.2 (List.mem_cons_self ..)
  have hleft_lt : ∀ p ∈ L₁ ++ [p₁], p.2 < b := by
    intro p hp
    rcases List.mem_append.mp hp with hp1 | hp1
    · have hlt := hpw_app.2.2 p.2 (List.mem_map_of_mem hp1) p₁.2 (List.mem_cons_self ..)
      dsimp [b]; linarith
    · rw [List.mem_singleton.mp hp1]
      dsimp [b]; linarith
  have hright_gt : ∀ p ∈ p₂ :: L₂, b < p.2 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp2
    · dsimp [b]; linarith
    · have hpw2 := List.pairwise_cons.mp (List.pairwise_cons.mp hpw_app.2.1).2
      have hlt := hpw2.1 p.2 (List.mem_map_of_mem hp2)
      dsimp [b]; linarith
  have hne_b : ∀ p ∈ L, p.2 - b ≠ 0 := by
    intro p hp
    rw [hsplit] at hp
    rcases List.mem_append.mp hp with hp1 | hp2
    · linarith [hleft_lt p (List.mem_append_left [p₁] hp1)]
    · rcases List.mem_cons.mp hp2 with hp1' | hp3
      · rw [hp1']
        linarith [hleft_lt p₁ (List.mem_append_right L₁ (List.mem_singleton_self p₁))]
      · linarith [hright_gt p hp3]
  have hV' : ValidExpList L' := by
    constructor
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact mul_ne_zero (hV.1 p hp) (hne_b p hp)
    · have hmap : L'.map Prod.snd = (L.map Prod.snd).map (fun a => a - b) := by
        simp [L', List.map_map, Function.comp_def]
      rw [hmap]
      exact hV.2.map _ (fun x y hxy => by linarith)
  have hne' : L' ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [L', hsplit] at this
  have hsc : signChanges (L'.map Prod.fst) + 1 = signChanges (L.map Prod.fst) := by
    have hL_fst : L.map Prod.fst = (L₁.map Prod.fst) ++ p₁.1 :: p₂.1 :: (L₂.map Prod.fst) := by
      simp [hsplit]
    have hL'_fst : L'.map Prod.fst =
        ((L₁.map fun p => p.1 * (p.2 - b)) ++
          (p₁.1 * (p₁.2 - b)) :: (p₂.1 * (p₂.2 - b)) :: (L₂.map fun p => p.1 * (p.2 - b))) := by
      simp [L', hsplit, List.map_map, Function.comp_def]
    rw [hL_fst, hL'_fst, signChanges_append, signChanges_append]
    have hleft_eq : signChanges ((L₁.map fun p => p.1 * (p.2 - b)) ++ [p₁.1 * (p₁.2 - b)]) =
        signChanges (L₁.map Prod.fst ++ [p₁.1]) := by
      have h1 : (L₁.map fun p => p.1 * (p.2 - b)) ++ [p₁.1 * (p₁.2 - b)] =
          ((L₁ ++ [p₁]).map fun p => (p.1, p.2 - b)).map fun q => q.1 * q.2 := by
        simp [List.map_map, Function.comp_def]
      have h2 : L₁.map Prod.fst ++ [p₁.1] =
          ((L₁ ++ [p₁]).map fun p => (p.1, p.2 - b)).map Prod.fst := by
        simp [List.map_map, Function.comp_def]
      rw [h1, h2]
      refine signChanges_map_neg _ ?_
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      linarith [hleft_lt p hp]
    have hright_eq : signChanges ((p₂.1 * (p₂.2 - b)) :: (L₂.map fun p => p.1 * (p.2 - b))) =
        signChanges (p₂.1 :: L₂.map Prod.fst) := by
      have h1 : (p₂.1 * (p₂.2 - b)) :: (L₂.map fun p => p.1 * (p.2 - b)) =
          ((p₂ :: L₂).map fun p => (p.1, p.2 - b)).map fun q => q.1 * q.2 := by
        simp [List.map_map, Function.comp_def]
      have h2 : p₂.1 :: L₂.map Prod.fst =
          ((p₂ :: L₂).map fun p => (p.1, p.2 - b)).map Prod.fst := by
        simp [List.map_map, Function.comp_def]
      rw [h1, h2]
      refine signChanges_map_pos _ ?_
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      linarith [hright_gt p hp]
    have hmid_pos : ¬ (p₁.1 * (p₁.2 - b)) * (p₂.1 * (p₂.2 - b)) < 0 := by
      have h1 : p₁.2 - b < 0 := by dsimp [b]; linarith
      have h2 : 0 < p₂.2 - b := by dsimp [b]; linarith
      have hprod : (p₁.1 * (p₁.2 - b)) * (p₂.1 * (p₂.2 - b)) =
          (p₁.1 * p₂.1) * ((p₁.2 - b) * (p₂.2 - b)) := by ring
      rw [hprod]
      exact not_lt.mpr (mul_pos_of_neg_of_neg hchg (mul_neg_of_neg_of_pos h1 h2)).le
    rw [hleft_eq, hright_eq, if_neg hmid_pos, if_pos hchg]
    omega
  exact ⟨hV', hne', hsc⟩

/-- Bound on sign changes by twice the number of negative entries (for nonzero real lists). -/
lemma signChanges_le_two_mul_countNeg_aux :
    ∀ (cs : List ℝ), (∀ c ∈ cs, c ≠ 0) →
      match cs with
      | [] => True
      | c :: _ =>
        (c < 0 → signChanges cs + 1 ≤ 2 * cs.countP (fun x => decide (x < 0))) ∧
        (0 < c → signChanges cs ≤ 2 * cs.countP (fun x => decide (x < 0))) := by
  intro cs
  induction cs with
  | nil => intro _; trivial
  | cons c₁ rest ih =>
    intro hne
    cases rest with
    | nil =>
      constructor
      · intro hlt; simp [signChanges, hlt]
      · intro hgt; simp [signChanges, not_lt.mpr hgt.le]
    | cons c₂ tail =>
      have hne' : ∀ c ∈ c₂ :: tail, c ≠ 0 := fun c hc => hne c (List.mem_cons_of_mem c₁ hc)
      have ih' := ih hne'
      have hc₂ : c₂ ≠ 0 := hne c₂ (List.mem_cons_of_mem c₁ (List.mem_cons_self ..))
      constructor
      · intro hc₁
        rw [signChanges, List.countP_cons]
        simp only [decide_eq_true_eq, hc₁, ↓reduceIte]
        rcases lt_or_gt_of_ne hc₂ with hc₂lt | hc₂gt
        · have hprod : ¬ c₁ * c₂ < 0 := not_lt.mpr (mul_pos_of_neg_of_neg hc₁ hc₂lt).le
          rw [if_neg hprod]
          have := ih'.1 hc₂lt
          omega
        · have hprod : c₁ * c₂ < 0 := mul_neg_of_neg_of_pos hc₁ hc₂gt
          rw [if_pos hprod]
          have := ih'.2 hc₂gt
          omega
      · intro hc₁
        rw [signChanges, List.countP_cons]
        simp only [decide_eq_true_eq, not_lt.mpr hc₁.le, ↓reduceIte, add_zero]
        rcases lt_or_gt_of_ne hc₂ with hc₂lt | hc₂gt
        · have hprod : c₁ * c₂ < 0 := mul_neg_of_pos_of_neg hc₁ hc₂lt
          rw [if_pos hprod]
          have := ih'.1 hc₂lt
          omega
        · have hprod : ¬ c₁ * c₂ < 0 := not_lt.mpr (mul_pos hc₁ hc₂gt).le
          rw [if_neg hprod]
          have := ih'.2 hc₂gt
          omega

lemma signChanges_le_two_mul_countNeg {cs : List ℝ} (hne : ∀ c ∈ cs, c ≠ 0) :
    signChanges cs ≤ 2 * cs.countP (fun x => decide (x < 0)) := by
  cases cs with
  | nil => simp [signChanges]
  | cons c rest =>
    have h := signChanges_le_two_mul_countNeg_aux (c :: rest) hne
    rcases lt_or_gt_of_ne (hne c (List.mem_cons_self ..)) with hlt | hgt
    · have := h.1 hlt; omega
    · exact h.2 hgt

/-! ### Part 2: Rolle's Theorem on Root-Multiplicity Witnesses & Exponential Descartes -/

lemma rolle_rootWitness {G : ℝ → ℝ} (hG : Smooth G) :
    ∀ (rs : List (ℝ × ℕ)) (hne : rs ≠ []), RootWitness G rs →
      ∃ rs' : List (ℝ × ℕ), RootWitness (deriv G) rs' ∧
        (∀ q ∈ rs', (rs.head hne).1 ≤ q.1) ∧
        totalMult rs ≤ totalMult rs' + 1 := by
  intro rs
  induction rs with
  | nil => intro hne; exact absurd rfl hne
  | cons p₁ rest ih =>
    intro _ hW
    cases rest with
    | nil =>
      have hp1 := hW.2 p₁ (List.mem_cons_self ..)
      rcases eq_or_lt_of_le hp1.1 with hm1 | hm2
      · refine ⟨[], ⟨List.Pairwise.nil, fun _ h => by simp at h⟩, fun _ h => by simp at h, ?_⟩
        simp [totalMult, ← hm1]
      · refine ⟨[(p₁.1, p₁.2 - 1)], ⟨?_, ?_⟩, ?_, ?_⟩
        · simp
        · intro q hq
          rw [List.mem_singleton.mp hq]
          refine ⟨by omega, fun k hk => ?_⟩
          rw [← Function.iterate_succ_apply]
          exact hp1.2 (k + 1) (by omega)
        · intro q hq
          rw [List.mem_singleton.mp hq]
          simp
        · simp [totalMult]; omega
    | cons p₂ tail =>
      have hpw_cons := List.pairwise_cons.mp hW.1
      have hr1_lt_r2 : p₁.1 < p₂.1 := hpw_cons.1 p₂.1 (List.mem_cons_self ..)
      have hW_tail : RootWitness G (p₂ :: tail) :=
        ⟨hpw_cons.2, fun q hq => hW.2 q (List.mem_cons_of_mem p₁ hq)⟩
      obtain ⟨tail', hW_tail', hge_r2, hmult_tail⟩ := ih (List.cons_ne_nil _ _) hW_tail
      have hp1 := hW.2 p₁ (List.mem_cons_self ..)
      have hp2 := hW.2 p₂ (List.mem_cons_of_mem p₁ (List.mem_cons_self ..))
      have hG1 : G p₁.1 = 0 := hp1.2 0 (by omega)
      have hG2 : G p₂.1 = 0 := hp2.2 0 (by omega)
      have hcont : ContinuousOn G (Set.Icc p₁.1 p₂.1) := (hG 0).continuous.continuousOn
      obtain ⟨c, hc_mem, hc_deriv⟩ := exists_deriv_eq_zero hr1_lt_r2 hcont (hG1.trans hG2.symm)
      have hc_lt_tail' : ∀ r ∈ tail'.map Prod.fst, c < r := by
        intro r hr
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
        exact lt_of_lt_of_le hc_mem.2 (hge_r2 q hq)
      have hW_c : RootWitness (deriv G) ((c, 1) :: tail') := by
        refine ⟨List.pairwise_cons.mpr ⟨hc_lt_tail', hW_tail'.1⟩, ?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · refine ⟨le_rfl, fun k hk => ?_⟩
          have hk0 : k = 0 := by omega
          subst hk0
          exact hc_deriv
        · exact hW_tail'.2 q hq'
      rcases eq_or_lt_of_le hp1.1 with hm1 | hm2
      · refine ⟨(c, 1) :: tail', hW_c, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hc_mem.1.le
          · exact (hr1_lt_r2.le).trans (hge_r2 q hq')
        · simp only [totalMult, List.map_cons, List.sum_cons] at hmult_tail ⊢
          omega
      · refine ⟨(p₁.1, p₁.2 - 1) :: (c, 1) :: tail', ⟨?_, ?_⟩, ?_, ?_⟩
        · refine List.pairwise_cons.mpr ⟨?_, hW_c.1⟩
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact hc_mem.1
          · exact hc_mem.1.trans (hc_lt_tail' r hr')
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · refine ⟨by omega, fun k hk => ?_⟩
            rw [← Function.iterate_succ_apply]
            exact hp1.2 (k + 1) (by omega)
          · exact hW_c.2 q hq'
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact le_rfl
          · rcases List.mem_cons.mp hq' with rfl | hq''
            · exact hc_mem.1.le
            · exact (hr1_lt_r2.le).trans (hge_r2 q hq'')
        · simp only [totalMult, List.map_cons, List.sum_cons] at hmult_tail ⊢
          omega

/-- **Exponential Descartes Rule of Signs with Multiplicities:**
Every valid root-multiplicity witness of a nonempty exponential sum `expSum L` has total
multiplicity at most `signChanges (L.map Prod.fst)`. -/
theorem exp_descartes :
    ∀ (V : ℕ) (L : List (ℝ × ℝ)) (rs : List (ℝ × ℕ)),
      ValidExpList L → L ≠ [] → signChanges (L.map Prod.fst) = V →
      RootWitness (expSum L) rs → totalMult rs ≤ V := by
  intro V
  induction V with
  | zero =>
    intro L rs hV hne hsc hW
    cases rs with
    | nil => simp [totalMult]
    | cons p tail =>
      have hp := hW.2 p (List.mem_cons_self ..)
      have hzero : expSum L p.1 = 0 := hp.2 0 (by omega)
      exact absurd hzero (expSum_ne_zero_of_signChanges_zero hV hne hsc p.1)
  | succ k ih =>
    intro L rs hV hne hsc hW
    by_cases hrs : rs = []
    · subst hrs; simp [totalMult]
    · obtain ⟨L₁, p₁, p₂, L₂, hsplit, hchg⟩ := exists_signChange_split L (by omega)
      set b : ℝ := (p₁.2 + p₂.2) / 2
      obtain ⟨hV', hne', hsc'⟩ := signChanges_shift hV hsplit hchg
      let G : ℝ → ℝ := fun x => Real.exp (-b * x) * expSum L x
      have hG_eq : G = expSum (L.map fun p => (p.1, p.2 - b)) := by
        funext x
        dsimp [G]
        rw [exp_mul_expSum]
        simp only [sub_eq_add_neg]
      have hG_smooth : Smooth G := by
        rw [hG_eq]; exact smooth_expSum _
      have hW_G : RootWitness G rs := by
        refine ⟨hW.1, fun q hq => ?_⟩
        have hq' := hW.2 q hq
        exact ⟨hq'.1, iterDeriv_exp_mul_eq_zero q.2 (expSum L) (-b) q.1 (smooth_expSum L) hq'.2⟩
      obtain ⟨rs', hW_G', -, hmult⟩ := rolle_rootWitness hG_smooth rs hrs hW_G
      have hderivG : deriv G = expSum (L.map fun p => (p.1 * (p.2 - b), p.2 - b)) := by
        rw [hG_eq, deriv_expSum]
        simp [List.map_map, Function.comp_def]
      rw [hderivG] at hW_G'
      have hbound : totalMult rs' ≤ k := ih _ rs' hV' hne' (by omega) hW_G'
      omega

/-! ### Part 3: Asymptotics of `expSum L` as `x → ±∞` -/

lemma expSum_tendsto_tail_zero (a₀ : ℝ) :
    ∀ (L : List (ℝ × ℝ)), (∀ p ∈ L, p.2 < a₀) →
      Tendsto (fun x => expSum (L.map fun p => (p.1, p.2 - a₀)) x) atTop (𝓝 0) := by
  intro L
  induction L with
  | nil =>
    intro _
    simp [expSum]
  | cons p L ih =>
    intro hlt
    have hp : p.2 - a₀ < 0 := by linarith [hlt p (List.mem_cons_self ..)]
    have h1 : Tendsto (fun x : ℝ => p.1 * Real.exp ((p.2 - a₀) * x)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun x : ℝ => (p.2 - a₀) * x) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg hp tendsto_id
      have hexp : Tendsto (fun x : ℝ => Real.exp ((p.2 - a₀) * x)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hlin
      simpa using hexp.const_mul p.1
    have h2 := ih (fun q hq => hlt q (List.mem_cons_of_mem p hq))
    simpa [expSum_cons] using h1.add h2

/-- If the largest-exponent term of a valid exponential sum has positive coefficient, then
`expSum L x > 0` for arbitrarily large `x`. -/
lemma exists_expSum_pos_large {L : List (ℝ × ℝ)} (hV : ValidExpList L) (hne : L ≠ [])
    (hlast : 0 < (L.getLast hne).1) (M : ℝ) :
    ∃ x : ℝ, M < x ∧ 0 < expSum L x := by
  set init := L.dropLast
  set plast := L.getLast hne
  have hL : L = init ++ [plast] := (List.dropLast_append_getLast hne).symm
  have hlt : ∀ p ∈ init, p.2 < plast.2 := by
    have hpw := hV.2
    rw [hL, List.map_append, List.map_singleton] at hpw
    intro p hp
    exact (List.pairwise_append.mp hpw).2.2 p.2 (List.mem_map_of_mem hp) plast.2 (List.mem_singleton_self _)
  have hfact : ∀ x : ℝ, expSum L x =
      Real.exp (plast.2 * x) * (plast.1 + expSum (init.map fun p => (p.1, p.2 - plast.2)) x) := by
    intro x
    have h1 : expSum L x = expSum init x + plast.1 * Real.exp (plast.2 * x) := by
      conv_lhs => rw [hL]
      simp [expSum, List.map_append, List.sum_append]
    have h2 : expSum init x = Real.exp (plast.2 * x) * expSum (init.map fun p => (p.1, p.2 - plast.2)) x := by
      rw [exp_mul_expSum]
      congr 1
      simp [List.map_map, Function.comp_def]
    rw [h1, h2]
    ring
  have htend : Tendsto (fun x => plast.1 + expSum (init.map fun p => (p.1, p.2 - plast.2)) x)
      atTop (𝓝 plast.1) := by
    simpa using tendsto_const_nhds.add (expSum_tendsto_tail_zero plast.2 init hlt)
  have hev1 : ∀ᶠ x in atTop, 0 < plast.1 + expSum (init.map fun p => (p.1, p.2 - plast.2)) x :=
    htend.eventually (Ioi_mem_nhds hlast)
  have hev2 : ∀ᶠ x in atTop, M < x := eventually_gt_atTop M
  obtain ⟨x, hx1, hx2⟩ := (hev1.and hev2).exists
  exact ⟨x, hx2, by rw [hfact x]; exact mul_pos (Real.exp_pos _) hx1⟩

/-- If the smallest-exponent term of a valid exponential sum has positive coefficient, then
`expSum L x > 0` for arbitrarily negative `x`. -/
lemma exists_expSum_pos_neg_large {L : List (ℝ × ℝ)} (hV : ValidExpList L) (hne : L ≠ [])
    (hhead : 0 < (L.head hne).1) (M : ℝ) :
    ∃ x : ℝ, x < M ∧ 0 < expSum L x := by
  let Lrev : List (ℝ × ℝ) := L.reverse.map fun p => (p.1, -p.2)
  have hVrev : ValidExpList Lrev := by
    constructor
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact hV.1 p (List.mem_reverse.mp hp)
    · have hmap : Lrev.map Prod.snd = (L.map Prod.snd).reverse.map Neg.neg := by
        simp [Lrev, List.map_reverse, List.map_map, Function.comp_def]
      rw [hmap]
      have hrev : (L.map Prod.snd).reverse.Pairwise (· > ·) :=
        List.pairwise_reverse.mpr (hV.2.imp fun h => h)
      exact hrev.map _ (fun x y hxy => neg_lt_neg hxy)
  have hne_rev : Lrev ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [Lrev] at this
    exact hne this
  have hlast_rev : (Lrev.getLast hne_rev).1 = (L.head hne).1 := by
    simp only [Lrev, List.getLast_map, List.getLast_reverse]
  have hsym : ∀ x : ℝ, expSum Lrev x = expSum L (-x) := by
    intro x
    unfold expSum
    have h1 : (Lrev.map fun p => p.1 * Real.exp (p.2 * x)) =
        (L.map fun p => p.1 * Real.exp (p.2 * -x)).reverse := by
      simp [Lrev, List.map_reverse, List.map_map, Function.comp_def, neg_mul, mul_neg]
    rw [h1, List.sum_reverse]
  obtain ⟨y, hyM, hypos⟩ := exists_expSum_pos_large hVrev hne_rev (by rwa [hlast_rev]) (-M)
  exact ⟨-y, by linarith, by rwa [← hsym y]⟩

end Phase1
/-
Port of Part 2 of upstream `YuQ9/Reduction/Descartes.lean` (lines 735-1431 of the
1431-line upstream file: the `delta` definition, its endpoint/derivative lemmas, the
exponential-sum representation, the root-counting helpers, the REDUCED master lemma,
and the two exported theorems `delta_pos_Ico_half_one` / `ck_strict_boolean`).

MINIMAL-DIFF PORT: upstream text is copied verbatim except for (a) imports, (b) the
`namespace Phase1` wrapper, (c) the adaptations listed below. No new mathematics.

ADAPTATIONS (vs upstream):
1. Imports: `import Mathlib` + `import Definitions.Def_SymQStabSpec` replace the upstream
   `YuQ9.Spec` / `YuQ9.SpecSanity` / `YuQ9.Bridge.Defs` imports (the platform spec defs
   `expect`, `IsBalanced`, `IsBoolean`, `IsDictator`, `noiseOp`, `Sq`, `h2` are textually
   identical to upstream `YuQ9.Spec`). The Mathlib modules the upstream file imports are
   listed explicitly as well. `open SymQStab.Spec` (named opens only) replaces
   `open YuQ9.Spec YuQ9.SpecSanity YuQ9.Bridge`; `open Filter Topology` as upstream.
2. Everything lives in `namespace Phase1 ... end Phase1`. External lemmas proved by other
   lib files are referenced by their short (upstream) names, which resolve to `Phase1.*`
   inside this namespace; see "NEEDED IMPORTS" below.
3. REDUCED master lemma `descartes_master_non_dictator`: upstream proves a 5-way
   conjunction; this port proves ONLY conclusions 1-2:
     (1) `∀ q, 1/2 ≤ q → q < 1 → 0 < delta f ρ q`
     (2) `h2 ((1 + ρ)/2) < expect (fun x => h2 ((1 + noiseOp ρ f x)/2))`
   Dropped from the master proof (Case B): the helper `hneg_on_open`, `hneg_one_two`,
   `hneg_one_nine`, `hnonpos_one_nine`, and the 5-way final `exact`. Dropped from the
   master proof (Case A): `hneg_all_gt1` and the 5-way final `refine`. Everything else in
   the master proof is kept verbatim, including `exists_root_gt` and `r2` (needed for
   conclusions 1-2 via `hno_half_one` and `hd1_ne`).
4. The `q = 1/2` strict input is NOT proved here. Upstream's master proof uses
   `sq_half_lt_expect_boolean_of_not_dictator` (a YuHalf-derived Bridge lemma) at the step
   `have hhalf : 0 < delta f ρ (1/2)`; this port takes it as the hypothesis `hsqhalf`
   (exact type as specified in the task brief), used at exactly that one step as
   `linarith [hsqhalf hbal hB hnd hρ0 hρ1]`. At assembly it is discharged by another lib
   file's bridge lemma applied to the imported HalfFullBoundedEq card.
5. The two exported theorems `delta_pos_Ico_half_one` and `ck_strict_boolean` therefore
   ALSO carry the `hsqhalf` hypothesis (upstream statements cannot be kept verbatim: the
   reduced master they call needs it). Their proofs are otherwise as upstream, except
   `ck_strict_boolean` uses projection `.2` (not upstream `.2.1`) because the reduced
   master conclusion is a 2-way conjunction.
6. DROPPED (not ported): `delta_neg_Ioc_one_two`, `delta_neg_Ioc_one_nine_of_nine_neg`,
   `delta_nonpos_Icc_one_nine_of_nine_nonpos` (with their doc comments).

NEEDED IMPORTS (names used verbatim from upstream; NOT in the Part-1 / API-lib name
lists supplied in the brief, so the assembling lib files must provide them under exactly
these names in namespace `Phase1`):
- `Sq_zero_exp`, `Sq_one_exp`, `Sq_two_exp` (upstream `YuQ9.SpecSanity`): used by
  `delta_zero`, `delta_one`, `delta_two_neg`.
- `Sq_abs`, `strictAntiOn_Sq`, `h2_half_abs`, `strictAntiOn_h2_half` (upstream
  `YuQ9.SpecSanity`): used by the master's Case A (`hpos_half_one`, `hck`). NOTE:
  `strictMonoOn_Sq` is NOT needed: its only use in this range was inside the dropped
  `hneg_all_gt1`. `Sq_neg` is NOT needed: its only use was inside the dropped
  `delta_nonpos_Icc_one_nine_of_nine_nonpos`.
- `expect_smul`, `expect_add` (upstream `YuQ9.Bridge.Defs`): used by `delta_two_neg`.
- `expect_noiseOp_sq_lt_sq_of_not_dictator` (upstream `YuQ9.Bridge.Defs`): used by
  `delta_two_neg`.
- `abs_noiseOp_lt_one_of_balanced_boolean` (upstream `YuQ9.Bridge.Defs`): used by
  `hasDerivAt_delta_one` and `delta_eq_expSum`.
- `exists_abs_noiseOp_ne_rho` (upstream `YuQ9.Bridge.Defs`): used by `delta_eq_expSum`
  and the master's Case A.
- `expect_lt_of_le_of_lt` (upstream `YuQ9.Bridge.Defs`): used by the master's Case A
  (`hpos_half_one`, `hck`).
- `signChanges_le_two_mul_countNeg` (upstream Descartes Part 1, line 505): used by
  `delta_eq_expSum`. NOTE: `expSum_pos_of_pos` / `expSum_neg_of_neg` are NOT used anywhere
  in this range (they are only used inside Part 1's own proofs).
- `expect_noiseOp_dictator` is NOT needed: its only use was inside the dropped
  `delta_nonpos_Icc_one_nine_of_nine_nonpos`.

YuHalf DEPENDENCIES: none beyond `hsqhalf`. `delta_two_neg` uses only `Sq_two_exp`,
`expect_smul`, `expect_add`, `expect_noiseOp_sq_lt_sq_of_not_dictator` (all Bridge /
SpecSanity, no YuHalf lemma). `hasDerivAt_delta_one` uses only the local
`hasDerivAt_Sq_one` and `abs_noiseOp_lt_one_of_balanced_boolean` (Bridge, no YuHalf lemma).

NOT COMPILED (per brief: VM oversubscribed, spec olean still building; verification at
assembly). No `sorry` in this file.
-/

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp Sq h2)
open Filter Topology

namespace Phase1

noncomputable def delta {N : ℕ} (f : (Fin N → Bool) → ℝ) (ρ q : ℝ) : ℝ :=
  expect (fun x => Sq q (noiseOp ρ f x)) - Sq q ρ

lemma delta_zero {N : ℕ} (f : (Fin N → Bool) → ℝ) (ρ : ℝ) : delta f ρ 0 = 0 := by
  unfold delta
  simp_rw [Sq_zero_exp]
  rw [expect_const, sub_self]

lemma delta_one {N : ℕ} (f : (Fin N → Bool) → ℝ) (ρ : ℝ) : delta f ρ 1 = 0 := by
  unfold delta
  simp_rw [Sq_one_exp]
  rw [expect_const, sub_self]

lemma delta_two_neg {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) (hnd : ¬ IsDictator f)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    delta f ρ 2 < 0 := by
  -- ASSEMBLY PATCH: upstream proves this from the strict `L^2` contraction
  -- `expect_noiseOp_sq_lt_sq_of_not_dictator` (Parseval over `QStab.fc`, which
  -- has no platform counterpart). The `q = 2` case of the PROVED platform card
  -- `SymQStab.Nine.intervalInterpolationMid` is exactly the same inequality,
  -- via `Sq_two_exp`.
  unfold delta
  simp_rw [Sq_two_exp]
  have hrew : (fun x => (1 + noiseOp ρ f x ^ 2) / 2) =
      fun x => (1 / 2 : ℝ) * (1 + noiseOp ρ f x ^ 2) := by funext x; ring
  have hLHS : expect (fun x => (1 + noiseOp ρ f x ^ 2) / 2)
      = (1 / 2 : ℝ) * (1 + expect (fun x => noiseOp ρ f x ^ 2)) := by
    rw [hrew, expect_smul, expect_add, expect_const]
  rw [hLHS]
  have h2 := SymQStab.Nine.intervalInterpolationMid N f ρ hbal hB hnd hρ0 hρ1 2
    (by norm_num) (by norm_num)
  simp only [Sq_two_exp] at h2
  rw [hLHS] at h2
  linarith

/-- Exact derivative of `q ↦ S_q(t)` at `q = 1` for `|t| < 1`. -/
lemma hasDerivAt_Sq_one {t : ℝ} (ht : |t| < 1) :
    HasDerivAt (fun q => Sq q t) (-h2 ((1 + t) / 2)) 1 := by
  have ht' := abs_lt.mp ht
  have hp1 : 0 < (1 + t) / 2 := by linarith
  have hp2 : 0 < (1 - t) / 2 := by linarith
  have h1 := (hasDerivAt_id (1 : ℝ)).const_rpow hp1
  have h2' := (hasDerivAt_id (1 : ℝ)).const_rpow hp2
  refine (h1.add h2').congr_deriv ?_
  simp only [Real.rpow_one, id_eq, h2, show 1 - (1 + t) / 2 = (1 - t) / 2 by ring]
  ring

/-- Exact derivative of `q ↦ Δ(q)` at `q = 1` for balanced Boolean `f` and `0 < ρ < 1`:
`Δ'(1) = h_2((1 + ρ)/2) - E[h_2((1 + T_ρ f)/2)]`. -/
lemma hasDerivAt_delta_one {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    HasDerivAt (fun q => delta f ρ q)
      (h2 ((1 + ρ) / 2) - expect (fun x => h2 ((1 + noiseOp ρ f x) / 2))) 1 := by
  have hρabs : |ρ| < 1 := by rw [abs_of_pos hρ0]; exact hρ1
  have hTlt : ∀ x, |noiseOp ρ f x| < 1 := abs_noiseOp_lt_one_of_balanced_boolean hbal hB hρabs
  have hsum : HasDerivAt (fun q => ∑ x : Fin N → Bool, Sq q (noiseOp ρ f x))
      (∑ x : Fin N → Bool, -h2 ((1 + noiseOp ρ f x) / 2)) 1 :=
    HasDerivAt.fun_sum fun x _ => hasDerivAt_Sq_one (hTlt x)
  have hexp : HasDerivAt (fun q => expect (fun x => Sq q (noiseOp ρ f x)))
      (-expect (fun x => h2 ((1 + noiseOp ρ f x) / 2))) 1 := by
    refine (hsum.div_const ((2 : ℝ) ^ N)).congr_deriv ?_
    unfold expect
    rw [Finset.sum_neg_distrib, neg_div]
  exact (hexp.sub (hasDerivAt_Sq_one hρabs)).congr_deriv (by ring)

/-- Merged exponential-sum representation of `Δ(q)` with `signChanges ≤ 4`. -/
lemma delta_eq_expSum {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) (hnd : ¬ IsDictator f)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ L : List (ℝ × ℝ), ValidExpList L ∧ ∃ hne : L ≠ [],
      signChanges (L.map Prod.fst) ≤ 4 ∧
      (∀ q : ℝ, expSum L q = delta f ρ q) ∧
      ((∃ x, ρ < |noiseOp ρ f x|) →
        0 < (L.head hne).1 ∧ 0 < (L.getLast hne).1) := by
  classical
  let T : (Fin N → Bool) → ℝ := noiseOp ρ f
  have hρabs : |ρ| < 1 := by rw [abs_of_pos hρ0]; exact hρ1
  have hTlt : ∀ x, |T x| < 1 := abs_noiseOp_lt_one_of_balanced_boolean hbal hB hρabs
  let uP : ℝ := (1 + ρ) / 2
  let uM : ℝ := (1 - ρ) / 2
  have huM_lt_uP : uM < uP := by dsimp [uM, uP]; linarith
  have huM_ne_uP : uM ≠ uP := huM_lt_uP.ne
  let sP : Finset ℝ := Finset.univ.image (fun x => (1 + T x) / 2)
  let sM : Finset ℝ := Finset.univ.image (fun x => (1 - T x) / 2)
  let bases : Finset ℝ := sP ∪ sM ∪ {uP, uM}
  have hbases_pos : ∀ u ∈ bases, 0 < u := by
    intro u hu
    simp only [bases, sP, sM, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with ((⟨x, rfl⟩ | ⟨x, rfl⟩) | (rfl | rfl))
    · linarith [(abs_lt.mp (hTlt x)).1]
    · linarith [(abs_lt.mp (hTlt x)).2]
    · dsimp [uP]; linarith
    · dsimp [uM]; linarith
  let coeff (u : ℝ) : ℝ :=
    ((Finset.univ.filter fun x => (1 + T x) / 2 = u).card : ℝ) / 2 ^ N +
    ((Finset.univ.filter fun x => (1 - T x) / 2 = u).card : ℝ) / 2 ^ N -
    (if u = uP then 1 else 0) -
    (if u = uM then 1 else 0)
  have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  -- Non-dictator bases carry strictly positive coefficients.
  have hcoeff_pos : ∀ u ∈ bases, u ≠ uP → u ≠ uM → 0 < coeff u := by
    intro u hu hneP hneM
    simp only [bases, sP, sM, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hu
    have hmem : (∃ x, (1 + T x) / 2 = u) ∨ (∃ x, (1 - T x) / 2 = u) := by
      rcases hu with (h | (rfl | rfl))
      · exact h
      · exact absurd rfl hneP
      · exact absurd rfl hneM
    simp only [coeff, if_neg hneP, if_neg hneM, sub_zero]
    rcases hmem with ⟨x, hx⟩ | ⟨x, hx⟩
    · have hcpos : 0 < (Finset.univ.filter fun y => (1 + T y) / 2 = u).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
      have h1 : (0 : ℝ) < ((Finset.univ.filter fun y => (1 + T y) / 2 = u).card : ℝ) / 2 ^ N :=
        div_pos (Nat.cast_pos.mpr hcpos) h2N
      have h2 : (0 : ℝ) ≤ ((Finset.univ.filter fun y => (1 - T y) / 2 = u).card : ℝ) / 2 ^ N :=
        div_nonneg (Nat.cast_nonneg _) h2N.le
      linarith
    · have hcpos : 0 < (Finset.univ.filter fun y => (1 - T y) / 2 = u).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
      have h1 : (0 : ℝ) ≤ ((Finset.univ.filter fun y => (1 + T y) / 2 = u).card : ℝ) / 2 ^ N :=
        div_nonneg (Nat.cast_nonneg _) h2N.le
      have h2 : (0 : ℝ) < ((Finset.univ.filter fun y => (1 - T y) / 2 = u).card : ℝ) / 2 ^ N :=
        div_pos (Nat.cast_pos.mpr hcpos) h2N
      linarith
  -- Dictator bases `uP`, `uM` carry strictly negative coefficients (since `P(|T| = ρ) < 1`).
  have hcard_lt : (Finset.univ.filter fun x => T x = ρ).card +
      (Finset.univ.filter fun x => T x = -ρ).card < 2 ^ N := by
    have hdisj : Disjoint (Finset.univ.filter fun x => T x = ρ)
        (Finset.univ.filter fun x => T x = -ρ) := by
      rw [Finset.disjoint_filter]
      intro x _ h1 h2
      linarith
    rw [← Finset.card_union_of_disjoint hdisj]
    obtain ⟨x₀, hx₀⟩ := exists_abs_noiseOp_ne_rho hbal hB hnd hρ0 hρ1
    have hss : (Finset.univ.filter fun x => T x = ρ) ∪
        (Finset.univ.filter fun x => T x = -ρ) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
      refine ⟨x₀, Finset.mem_univ x₀, ?_⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
      constructor
      · intro h; exact hx₀ (by rw [show noiseOp ρ f x₀ = ρ from h, abs_of_pos hρ0])
      · intro h; exact hx₀ (by rw [show noiseOp ρ f x₀ = -ρ from h, abs_neg, abs_of_pos hρ0])
    have hlt := Finset.card_lt_card hss
    simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using hlt
  have hcoeff_uP_neg : coeff uP < 0 := by
    simp only [coeff, ↓reduceIte, if_neg huM_ne_uP.symm, sub_zero]
    have hf1 : (Finset.univ.filter fun x => (1 + T x) / 2 = uP) =
        Finset.univ.filter fun x => T x = ρ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, uP]; constructor <;> intro h <;> linarith
    have hf2 : (Finset.univ.filter fun x => (1 - T x) / 2 = uP) =
        Finset.univ.filter fun x => T x = -ρ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, uP]; constructor <;> intro h <;> linarith
    rw [hf1, hf2, ← add_div]
    have hlt' : (((Finset.univ.filter fun x => T x = ρ).card +
        (Finset.univ.filter fun x => T x = -ρ).card : ℕ) : ℝ) < (2 : ℝ) ^ N := by
      exact_mod_cast hcard_lt
    push_cast at hlt'
    rw [sub_neg, div_lt_one h2N]
    exact hlt'
  have hcoeff_uM_neg : coeff uM < 0 := by
    simp only [coeff, ↓reduceIte, if_neg huM_ne_uP, sub_zero]
    have hf1 : (Finset.univ.filter fun x => (1 + T x) / 2 = uM) =
        Finset.univ.filter fun x => T x = -ρ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, uM]; constructor <;> intro h <;> linarith
    have hf2 : (Finset.univ.filter fun x => (1 - T x) / 2 = uM) =
        Finset.univ.filter fun x => T x = ρ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, uM]; constructor <;> intro h <;> linarith
    rw [hf1, hf2, add_comm, ← add_div]
    have hlt' : (((Finset.univ.filter fun x => T x = ρ).card +
        (Finset.univ.filter fun x => T x = -ρ).card : ℕ) : ℝ) < (2 : ℝ) ^ N := by
      exact_mod_cast hcard_lt
    push_cast at hlt'
    rw [sub_neg, div_lt_one h2N]
    exact hlt'
  -- Build the sorted list `L`.
  let sortedU : List ℝ := bases.sort (· ≤ ·)
  let L : List (ℝ × ℝ) := sortedU.map fun u => (coeff u, Real.log u)
  have hsortedLT : sortedU.Pairwise (· < ·) := (Finset.sortedLT_sort bases).pairwise
  have hV : ValidExpList L := by
    constructor
    · intro p hp
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
      have hub : u ∈ bases := (Finset.mem_sort (· ≤ ·)).mp hu
      by_cases hP : u = uP
      · rw [hP]; exact hcoeff_uP_neg.ne
      · by_cases hM : u = uM
        · rw [hM]; exact hcoeff_uM_neg.ne
        · exact (hcoeff_pos u hub hP hM).ne'
    · have hmap : L.map Prod.snd = sortedU.map Real.log := by
        simp [L, List.map_map, Function.comp_def]
      rw [hmap, List.pairwise_map]
      refine hsortedLT.imp_of_mem ?_
      intro a b ha _hb hab
      have ha' := hbases_pos a ((Finset.mem_sort (· ≤ ·)).mp ha)
      exact Real.log_lt_log ha' hab
  have hbases_ne : bases.Nonempty := ⟨uP, by simp [bases]⟩
  have hsorted_ne : sortedU ≠ [] := by
    intro h
    have hlen := Finset.length_sort (s := bases) (r := (· ≤ ·))
    rw [show bases.sort (· ≤ ·) = [] from h] at hlen
    exact (Finset.card_pos.mpr hbases_ne).ne hlen
  have hne : L ≠ [] := by
    simp [L, hsorted_ne]
  -- Count negative entries in `L.map Prod.fst`: at most `2` (only `uP` and `uM`).
  have hcountNeg : (L.map Prod.fst).countP (fun c => decide (c < 0)) ≤ 2 := by
    have hmap : L.map Prod.fst = sortedU.map coeff := by
      simp [L, List.map_map, Function.comp_def]
    rw [hmap, List.countP_map]
    have hsub : sortedU.countP (fun u => decide (coeff u < 0)) ≤
        sortedU.countP (fun u => decide (u = uP ∨ u = uM)) := by
      refine List.countP_mono_left ?_
      intro u hu hneg
      simp only [decide_eq_true_eq] at hneg ⊢
      by_contra hneither
      push Not at hneither
      have hpos := hcoeff_pos u ((Finset.mem_sort (· ≤ ·)).mp hu) hneither.1 hneither.2
      linarith
    have hcard_le : sortedU.countP (fun u => decide (u = uP ∨ u = uM)) ≤ 2 := by
      have hnodup : sortedU.Nodup := Finset.sort_nodup bases (· ≤ ·)
      have hfilt : (sortedU.filter (fun u => decide (u = uP ∨ u = uM))).toFinset ⊆ {uP, uM} := by
        intro u hu
        rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hu
        simp [hu.2]
      calc sortedU.countP (fun u => decide (u = uP ∨ u = uM))
          = (sortedU.filter (fun u => decide (u = uP ∨ u = uM))).length := by rw [List.countP_eq_length_filter]
        _ = (sortedU.filter (fun u => decide (u = uP ∨ u = uM))).toFinset.card :=
            (List.toFinset_card_of_nodup (hnodup.filter _)).symm
        _ ≤ ({uP, uM} : Finset ℝ).card := Finset.card_le_card hfilt
        _ ≤ 2 := Finset.card_le_two
    exact hsub.trans hcard_le
  have hsc : signChanges (L.map Prod.fst) ≤ 4 := by
    have hne_fst : ∀ c ∈ L.map Prod.fst, c ≠ 0 := by
      intro c hc; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc; exact hV.1 p hp
    have := signChanges_le_two_mul_countNeg hne_fst
    omega
  -- Verify `expSum L q = delta f ρ q`.
  have heval : ∀ q : ℝ, expSum L q = delta f ρ q := by
    intro q
    have hsum_list : expSum L q = ∑ u ∈ bases, coeff u * u ^ q := by
      unfold expSum
      have h1 : (L.map fun p => p.1 * Real.exp (p.2 * q)) =
          sortedU.map (fun u => coeff u * Real.exp (Real.log u * q)) := by
        simp [L, List.map_map, Function.comp_def]
      rw [h1]
      have h2 : (sortedU.map fun u => coeff u * Real.exp (Real.log u * q)).sum =
          ∑ u ∈ bases, coeff u * Real.exp (Real.log u * q) := by
        rw [← Multiset.sum_coe, ← Multiset.map_coe]
        have hsort : (sortedU : Multiset ℝ) = bases.val := Finset.sort_eq bases (· ≤ ·)
        rw [hsort]
        rfl
      rw [h2]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Real.rpow_def_of_pos (hbases_pos u hu)]
    rw [hsum_list]
    -- Split the sum over `bases` into the 4 components of `coeff`.
    have hsplit_term : ∀ u ∈ bases, coeff u * u ^ q =
        (((Finset.univ.filter fun x => (1 + T x) / 2 = u).card : ℝ) / 2 ^ N) * u ^ q +
        (((Finset.univ.filter fun x => (1 - T x) / 2 = u).card : ℝ) / 2 ^ N) * u ^ q -
        (if u = uP then 1 else 0) * u ^ q -
        (if u = uM then 1 else 0) * u ^ q := fun u _ => by dsimp [coeff]; ring
    rw [Finset.sum_congr rfl hsplit_term, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    have hsumP : ∑ u ∈ bases,
        (((Finset.univ.filter fun x => (1 + T x) / 2 = u).card : ℝ) / 2 ^ N) * u ^ q =
        (∑ x : Fin N → Bool, ((1 + T x) / 2) ^ q) / 2 ^ N := by
      have hmaps : ∀ x ∈ (Finset.univ : Finset (Fin N → Bool)), (1 + T x) / 2 ∈ bases := by
        intro x _
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hfib : ∑ x ∈ Finset.univ.filter (fun x => (1 + T x) / 2 = u), ((1 + T x) / 2) ^ q =
          ((Finset.univ.filter fun x => (1 + T x) / 2 = u).card : ℝ) * u ^ q := by
        rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
          Finset.sum_const, nsmul_eq_mul]
      rw [hfib, div_mul_eq_mul_div]
    have hsumM : ∑ u ∈ bases,
        (((Finset.univ.filter fun x => (1 - T x) / 2 = u).card : ℝ) / 2 ^ N) * u ^ q =
        (∑ x : Fin N → Bool, ((1 - T x) / 2) ^ q) / 2 ^ N := by
      have hmaps : ∀ x ∈ (Finset.univ : Finset (Fin N → Bool)), (1 - T x) / 2 ∈ bases := by
        intro x _
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hfib : ∑ x ∈ Finset.univ.filter (fun x => (1 - T x) / 2 = u), ((1 - T x) / 2) ^ q =
          ((Finset.univ.filter fun x => (1 - T x) / 2 = u).card : ℝ) * u ^ q := by
        rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
          Finset.sum_const, nsmul_eq_mul]
      rw [hfib, div_mul_eq_mul_div]
    have huP_mem : uP ∈ bases := by simp [bases]
    have huM_mem : uM ∈ bases := by simp [bases]
    have hsum_uP : ∑ u ∈ bases, (if u = uP then (1 : ℝ) else 0) * u ^ q = uP ^ q := by
      simp [huP_mem]
    have hsum_uM : ∑ u ∈ bases, (if u = uM then (1 : ℝ) else 0) * u ^ q = uM ^ q := by
      simp [huM_mem]
    rw [hsumP, hsumM, hsum_uP, hsum_uM]
    unfold delta expect Sq
    rw [Finset.sum_add_distrib, add_div]
    dsimp [T, uP, uM]
    ring
  -- Check head & last coefficients when `∃ x, ρ < |T x|`.
  have hends : (∃ x, ρ < |T x|) → 0 < (L.head hne).1 ∧ 0 < (L.getLast hne).1 := by
    rintro ⟨x₀, hx₀⟩
    have hmin_mem : (1 - |T x₀|) / 2 ∈ bases := by
      rcases le_or_gt 0 (T x₀) with h | h
      · rw [abs_of_nonneg h]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x₀)))
      · rw [abs_of_neg h, sub_neg_eq_add]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x₀)))
    have hmax_mem : (1 + |T x₀|) / 2 ∈ bases := by
      rcases le_or_gt 0 (T x₀) with h | h
      · rw [abs_of_nonneg h]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x₀)))
      · rw [abs_of_neg h, ← sub_eq_add_neg]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x₀)))
    have hlen_pos : 0 < sortedU.length := List.length_pos_of_ne_nil hsorted_ne
    have hhead_eq : sortedU.head hsorted_ne = bases.min' hbases_ne := by
      rw [List.head_eq_getElem_zero]
      exact Finset.sorted_zero_eq_min'
    have hlast_eq : sortedU.getLast hsorted_ne = bases.max' hbases_ne := by
      rw [List.getLast_eq_getElem]
      exact Finset.sorted_last_eq_max'_aux bases (Nat.sub_lt hlen_pos Nat.one_pos) hbases_ne
    constructor
    · have h1 : (L.head hne).1 = coeff (bases.min' hbases_ne) := by
        simp only [L, List.head_map, hhead_eq]
      rw [h1]
      have hmin_le : bases.min' hbases_ne ≤ (1 - |T x₀|) / 2 := Finset.min'_le bases _ hmin_mem
      have hmin_lt_uM : bases.min' hbases_ne < uM := by dsimp [uM]; linarith
      have hmin_lt_uP : bases.min' hbases_ne < uP := hmin_lt_uM.trans huM_lt_uP
      exact hcoeff_pos _ (Finset.min'_mem bases hbases_ne) hmin_lt_uP.ne hmin_lt_uM.ne
    · have h1 : (L.getLast hne).1 = coeff (bases.max' hbases_ne) := by
        simp only [L, List.getLast_map, hlast_eq]
      rw [h1]
      have hmax_ge : (1 + |T x₀|) / 2 ≤ bases.max' hbases_ne := Finset.le_max' bases _ hmax_mem
      have huP_lt_max : uP < bases.max' hbases_ne := by dsimp [uP]; linarith
      have huM_lt_max : uM < bases.max' hbases_ne := huM_lt_uP.trans huP_lt_max
      exact hcoeff_pos _ (Finset.max'_mem bases hbases_ne) huP_lt_max.ne' huM_lt_max.ne'
  exact ⟨L, hV, hne, hsc, heval, hends⟩

/-! ## Part 5: Root-Counting Consequences (Stage H0 + `q = 9` Endpoint-to-Interval) -/

/-- Helper: appending a strictly larger witness preserves `RootWitness` and adds multiplicities. -/
lemma rootWitness_append {F : ℝ → ℝ} {l₁ l₂ : List (ℝ × ℕ)}
    (h₁ : RootWitness F l₁) (h₂ : RootWitness F l₂)
    (hlt : ∀ p ∈ l₁, ∀ q ∈ l₂, p.1 < q.1) :
    RootWitness F (l₁ ++ l₂) := by
  constructor
  · rw [List.map_append, List.pairwise_append]
    refine ⟨h₁.1, h₂.1, ?_⟩
    intro a ha b hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
    exact hlt p hp q hq
  · intro p hp
    rcases List.mem_append.mp hp with hp1 | hp2
    · exact h₁.2 p hp1
    · exact h₂.2 p hp2

lemma totalMult_append (l₁ l₂ : List (ℝ × ℕ)) :
    totalMult (l₁ ++ l₂) = totalMult l₁ + totalMult l₂ := by
  simp [totalMult, List.map_append, List.sum_append]

/-- Helper: simple zero witness condition. -/
lemma simple_zero_cond {F : ℝ → ℝ} {r : ℝ} (hr : F r = 0) :
    1 ≤ (r, 1).2 ∧ ∀ k < (r, 1).2, deriv^[k] F (r, 1).1 = 0 := by
  refine ⟨le_rfl, fun k hk => ?_⟩
  have hk0 : k = 0 := by omega
  subst hk0
  exact hr

/-- Helper: if `F` is smooth with `F 0 = 0`, `F (1/2) > 0`, and `F L_neg > 0` for some `L_neg < 0`,
then `F` admits a root witness in `(-∞, 1/2)` of total multiplicity at least `2`. -/
lemma exists_left_roots {F : ℝ → ℝ} (hF : Smooth F)
    (h0 : F 0 = 0) (hhalf : 0 < F (1 / 2)) {Lneg : ℝ} (hLneg : Lneg < 0) (hFLneg : 0 < F Lneg) :
    ∃ ls : List (ℝ × ℕ), RootWitness F ls ∧ (∀ p ∈ ls, p.1 < 1 / 2) ∧ 2 ≤ totalMult ls := by
  have hcont : Continuous F := (hF 0).continuous
  have hd0 : HasDerivAt F (deriv F 0) 0 := (hF 0 0).hasDerivAt
  rcases lt_trichotomy (deriv F 0) 0 with hdlt | hdeq | hdgt
  · -- `F'(0) < 0`: `F(t) < 0` for small `t > 0`, so IVT gives a zero in `(0, 1/2)`.
    have hslope := hd0.tendsto_slope_zero_right
    have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * (F (0 + t) - F 0) < 0 := by
      simpa only [smul_eq_mul] using hslope.eventually (Iio_mem_nhds hdlt)
    have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)
    obtain ⟨t, ht1, ht2⟩ := (hev1.and hev2).exists
    rw [zero_add, h0, sub_zero] at ht1
    have hFt_neg : F t < 0 := by
      have htpos : 0 < t⁻¹ := inv_pos.mpr ht2.1
      nlinarith
    have hmem0 : (0 : ℝ) ∈ Set.Icc (F t) (F (1 / 2)) := ⟨hFt_neg.le, hhalf.le⟩
    obtain ⟨r, hr_mem, hFr⟩ := intermediate_value_Icc ht2.2.le hcont.continuousOn hmem0
    have hr_pos : 0 < r := lt_of_lt_of_le ht2.1 hr_mem.1
    have hr_lt : r < 1 / 2 := lt_of_le_of_ne hr_mem.2 (fun h => by rw [h] at hFr; linarith)
    refine ⟨[(0, 1), (r, 1)], ⟨?_, ?_⟩, ?_, by simp [totalMult]⟩
    · simp [hr_pos]
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact simple_zero_cond h0
      · exact simple_zero_cond hFr
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> linarith
  · -- `F'(0) = 0`: `0` has multiplicity `≥ 2`.
    refine ⟨[(0, 2)], ⟨by simp, ?_⟩, ?_, by simp [totalMult]⟩
    · intro p hp
      rw [List.mem_singleton.mp hp]
      refine ⟨by omega, fun k hk => ?_⟩
      interval_cases k
      · exact h0
      · exact hdeq
    · intro p hp
      rw [List.mem_singleton.mp hp]
      norm_num
  · -- `F'(0) > 0`: `F(t) < 0` for small `t < 0`, so IVT gives a zero in `(Lneg, 0)`.
    have hslope := hd0.tendsto_slope_zero_left
    have hev1 : ∀ᶠ t in 𝓝[<] (0 : ℝ), 0 < t⁻¹ * (F (0 + t) - F 0) := by
      simpa only [smul_eq_mul] using hslope.eventually (Ioi_mem_nhds hdgt)
    have hev2 : ∀ᶠ t in 𝓝[<] (0 : ℝ), t ∈ Set.Ioo Lneg 0 := Ioo_mem_nhdsLT hLneg
    obtain ⟨t, ht1, ht2⟩ := (hev1.and hev2).exists
    rw [zero_add, h0, sub_zero] at ht1
    have hFt_neg : F t < 0 := by
      have htneg : t⁻¹ < 0 := inv_lt_zero.mpr ht2.2
      nlinarith
    have hmem0 : (0 : ℝ) ∈ Set.Icc (F t) (F Lneg) := ⟨hFt_neg.le, hFLneg.le⟩
    obtain ⟨r, hr_mem, hFr⟩ := intermediate_value_Icc' ht2.1.le hcont.continuousOn hmem0
    have hr_neg : r < 0 := lt_of_le_of_lt hr_mem.2 ht2.2
    refine ⟨[(r, 1), (0, 1)], ⟨?_, ?_⟩, ?_, by simp [totalMult]⟩
    · simp [hr_neg]
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact simple_zero_cond hFr
      · exact simple_zero_cond h0
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> linarith

/-- Master non-dictator Descartes package (REDUCED: conclusions 1-2 only): for any balanced
Boolean non-dictator `f` and `0 < ρ < 1`, proves simultaneously:
1. `Δ(q) > 0` for all `q ∈ [1/2, 1)`,
2. Strict Balanced Courtade–Kumar: `h_2((1 + ρ)/2) < E[h_2((1 + T_ρ f)/2)]`.
Upstream conclusions 3-5 (`Δ(q) < 0` on `(1, 2]`, and the `Δ(9)` endpoint-to-interval
strict/nonpositive transfers) are DROPPED in this port; see the file header. The `q = 1/2`
strict input is taken as the hypothesis `hsqhalf`, discharged at assembly by the bridge lemma
for `sq_half_lt_expect_boolean_of_not_dictator`. -/
theorem descartes_master_non_dictator {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) (hnd : ¬ IsDictator f)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hsqhalf : ∀ {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ : ℝ},
      IsBalanced g → IsBoolean g → ¬ IsDictator g → 0 < ρ → ρ < 1 →
      Sq (1 / 2) ρ < expect (fun x => Sq (1 / 2) (noiseOp ρ g x))) :
    (∀ q : ℝ, 1 / 2 ≤ q → q < 1 → 0 < delta f ρ q) ∧
    (h2 ((1 + ρ) / 2) < expect (fun x => h2 ((1 + noiseOp ρ f x) / 2))) := by
  -- Split into Case A (`∀ x, |T_ρ f x| ≤ ρ`, handled pointwise) and Case B (`∃ x, ρ < |T_ρ f x|`).
  by_cases hmax : ∃ x, ρ < |noiseOp ρ f x|
  · -- Case B: `max_x |T_ρ f x| > ρ`. Use Exponential Descartes with `V ≤ 4`.
    obtain ⟨L, hV, hne, hsc, heval, hends⟩ := delta_eq_expSum hbal hB hnd hρ0 hρ1
    obtain ⟨hhead_pos, hlast_pos⟩ := hends hmax
    have hF_eq : delta f ρ = expSum L := funext fun q => (heval q).symm
    have hF_smooth : Smooth (delta f ρ) := by rw [hF_eq]; exact smooth_expSum L
    have hF_cont : Continuous (delta f ρ) := (hF_smooth 0).continuous
    have hbound : ∀ rs, RootWitness (delta f ρ) rs → totalMult rs ≤ 4 := fun rs hW => by
      rw [hF_eq] at hW
      exact (exp_descartes _ L rs hV hne rfl hW).trans hsc
    have h0 : delta f ρ 0 = 0 := delta_zero f ρ
    have hhalf : 0 < delta f ρ (1 / 2) := by
      unfold delta
      linarith [hsqhalf hbal hB hnd hρ0 hρ1]
    have h1 : delta f ρ 1 = 0 := delta_one f ρ
    have h2neg : delta f ρ 2 < 0 := delta_two_neg hbal hB hnd hρ0 hρ1
    obtain ⟨Lneg, hLneg_lt, hLneg_pos⟩ := exists_expSum_pos_neg_large hV hne hhead_pos 0
    rw [heval Lneg] at hLneg_pos
    obtain ⟨ls, hW_ls, hls_lt, hls_mult⟩ := exists_left_roots hF_smooth h0 hhalf hLneg_lt hLneg_pos
    -- Helper: whenever `Δ(M) < 0`, there is a root `r > M`.
    have exists_root_gt : ∀ M : ℝ, delta f ρ M < 0 → ∃ r : ℝ, M < r ∧ delta f ρ r = 0 := by
      intro M hM
      obtain ⟨R, hRM, hRpos⟩ := exists_expSum_pos_large hV hne hlast_pos M
      rw [heval R] at hRpos
      obtain ⟨r, hr_mem, hFr⟩ :=
        intermediate_value_Icc hRM.le hF_cont.continuousOn ⟨hM.le, hRpos.le⟩
      have hr_gt : M < r := lt_of_le_of_ne hr_mem.1 (fun h => by rw [← h] at hFr; linarith)
      exact ⟨r, hr_gt, hFr⟩
    obtain ⟨r2, hr2_gt, hFr2⟩ := exists_root_gt 2 h2neg
    -- 1. No root in `[1/2, 1)`, hence `Δ(q) > 0` on `[1/2, 1)`.
    have hno_half_one : ∀ q : ℝ, 1 / 2 ≤ q → q < 1 → delta f ρ q ≠ 0 := by
      intro q hq1 hq2 hFq
      have hW_right : RootWitness (delta f ρ) [(q, 1), (1, 1), (r2, 1)] := by
        refine ⟨?_, ?_⟩
        · simp [hq2, show (1 : ℝ) < r2 by linarith, show q < r2 by linarith]
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl
          · exact simple_zero_cond hFq
          · exact simple_zero_cond h1
          · exact simple_zero_cond hFr2
      have hW_all := rootWitness_append hW_ls hW_right (fun p hp q' hq' => by
        have hlt := hls_lt p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl | rfl <;> linarith)
      have hb := hbound _ hW_all
      rw [totalMult_append] at hb
      have hr_mult : totalMult [(q, 1), (1, 1), (r2, 1)] = 3 := by simp [totalMult]
      omega
    have hpos_half_one : ∀ q : ℝ, 1 / 2 ≤ q → q < 1 → 0 < delta f ρ q := by
      intro q hq1 hq2
      by_contra hle
      push Not at hle
      have hlt : delta f ρ q < 0 := lt_of_le_of_ne hle (hno_half_one q hq1 hq2)
      obtain ⟨r, hr_mem, hFr⟩ :=
        intermediate_value_Icc' hq1 hF_cont.continuousOn ⟨hlt.le, hhalf.le⟩
      exact hno_half_one r hr_mem.1 (lt_of_le_of_lt hr_mem.2 hq2) hFr
    -- 2. Strict Balanced Courtade–Kumar: `deriv Δ 1 < 0`.
    have hd1_eq : deriv (delta f ρ) 1 =
        h2 ((1 + ρ) / 2) - expect (fun x => h2 ((1 + noiseOp ρ f x) / 2)) :=
      (hasDerivAt_delta_one hbal hB hρ0 hρ1).deriv
    have hd1_ne : deriv (delta f ρ) 1 ≠ 0 := by
      intro hd1_zero
      have hW_right : RootWitness (delta f ρ) [(1, 2), (r2, 1)] := by
        refine ⟨by simp [show (1 : ℝ) < r2 by linarith], ?_⟩
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · refine ⟨by omega, fun k hk => ?_⟩
          interval_cases k
          · exact h1
          · exact hd1_zero
        · exact simple_zero_cond hFr2
      have hW_all := rootWitness_append hW_ls hW_right (fun p hp q' hq' => by
        have hlt := hls_lt p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl <;> linarith)
      have hb := hbound _ hW_all
      rw [totalMult_append] at hb
      have hr_mult : totalMult [(1, 2), (r2, 1)] = 3 := by simp [totalMult]
      omega
    have hd1_le : deriv (delta f ρ) 1 ≤ 0 := by
      have hslope := (hasDerivAt_delta_one hbal hB hρ0 hρ1).tendsto_slope_zero_left
      rw [← hd1_eq] at hslope
      have hev : ∀ᶠ t in 𝓝[<] (0 : ℝ), t⁻¹ * (delta f ρ (1 + t) - delta f ρ 1) ≤ 0 := by
        filter_upwards [Ioo_mem_nhdsLT (show (-1 / 2 : ℝ) < 0 by norm_num)] with t ht
        have hpos := hpos_half_one (1 + t) (by linarith [ht.1]) (by linarith [ht.2])
        rw [h1, sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg (inv_lt_zero.mpr ht.2).le hpos.le
      exact le_of_tendsto (by simpa only [smul_eq_mul] using hslope) hev
    have hck : h2 ((1 + ρ) / 2) < expect (fun x => h2 ((1 + noiseOp ρ f x) / 2)) := by
      have hlt : deriv (delta f ρ) 1 < 0 := lt_of_le_of_ne hd1_le hd1_ne
      linarith [hd1_eq]
    exact ⟨hpos_half_one, hck⟩
  · -- Case A: `∀ x, |T_ρ f x| ≤ ρ` (pointwise strict inequalities everywhere!).
    push Not at hmax
    obtain ⟨x₀, hx₀_ne⟩ := exists_abs_noiseOp_ne_rho hbal hB hnd hρ0 hρ1
    have hx₀_lt : |noiseOp ρ f x₀| < ρ := lt_of_le_of_ne (hmax x₀) hx₀_ne
    have hmem_T : ∀ x, |noiseOp ρ f x| ∈ Set.Icc (0 : ℝ) 1 := fun x =>
      ⟨abs_nonneg _, (hmax x).trans hρ1.le⟩
    have hmem_ρ : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ0.le, hρ1.le⟩
    have hpos_half_one : ∀ q : ℝ, 1 / 2 ≤ q → q < 1 → 0 < delta f ρ q := by
      intro q hq1 hq2
      unfold delta
      have hanti := strictAntiOn_Sq (by linarith) hq2
      have hlt : Sq q ρ < expect (fun x => Sq q (noiseOp ρ f x)) := by
        rw [← expect_const (N := N) (Sq q ρ)]
        refine expect_lt_of_le_of_lt (fun x => ?_) x₀ ?_
        · rw [← Sq_abs q (noiseOp ρ f x)]
          exact hanti.antitoneOn (hmem_T x) hmem_ρ (hmax x)
        · rw [← Sq_abs q (noiseOp ρ f x₀)]
          exact hanti (hmem_T x₀) hmem_ρ hx₀_lt
      linarith
    have hck : h2 ((1 + ρ) / 2) < expect (fun x => h2 ((1 + noiseOp ρ f x) / 2)) := by
      rw [← expect_const (N := N) (h2 ((1 + ρ) / 2))]
      refine expect_lt_of_le_of_lt (fun x => ?_) x₀ ?_
      · rw [← h2_half_abs (noiseOp ρ f x)]
        exact strictAntiOn_h2_half.antitoneOn (hmem_T x) hmem_ρ (hmax x)
      · rw [← h2_half_abs (noiseOp ρ f x₀)]
        exact strictAntiOn_h2_half (hmem_T x₀) hmem_ρ hx₀_lt
    exact ⟨hpos_half_one, hck⟩

/-! ## Clean Exported Theorems for Downstream Modules -/

/-- **Strict `q ∈ [1/2, 1)` for balanced Boolean non-dictators at `0 < ρ < 1`.** -/
theorem delta_pos_Ico_half_one {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ q : ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) (hnd : ¬ IsDictator f)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hsqhalf : ∀ {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ : ℝ},
      IsBalanced g → IsBoolean g → ¬ IsDictator g → 0 < ρ → ρ < 1 →
      Sq (1 / 2) ρ < expect (fun x => Sq (1 / 2) (noiseOp ρ g x)))
    (hq1 : 1 / 2 ≤ q) (hq2 : q < 1) :
    Sq q ρ < expect (fun x => Sq q (noiseOp ρ f x)) := by
  have h := (descartes_master_non_dictator hbal hB hnd hρ0 hρ1 hsqhalf).1 q hq1 hq2
  unfold delta at h
  linarith

/-- **Strict Balanced Courtade–Kumar (`q = 1`) for balanced Boolean non-dictators at `0 < ρ < 1`.** -/
theorem ck_strict_boolean {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) (hnd : ¬ IsDictator f)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hsqhalf : ∀ {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ : ℝ},
      IsBalanced g → IsBoolean g → ¬ IsDictator g → 0 < ρ → ρ < 1 →
      Sq (1 / 2) ρ < expect (fun x => Sq (1 / 2) (noiseOp ρ g x))) :
    h2 ((1 + ρ) / 2) < expect (fun x => h2 ((1 + noiseOp ρ f x) / 2)) :=
  (descartes_master_non_dictator hbal hB hnd hρ0 hρ1 hsqhalf).2

end Phase1

open SymQStab.Spec

theorem solution : QHalfToOneBounded := by
  intro N f ρ q hbal hbd hρ hq1 hq2
  have hsqhalf : ∀ {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ : ℝ},
      IsBalanced g → IsBoolean g → ¬ IsDictator g → 0 < ρ → ρ < 1 →
      Sq (1 / 2) ρ < expect (fun x => Sq (1 / 2) (noiseOp ρ g x)) :=
    fun hbal hB hnd hρ0 hρ1 =>
      Phase1.sq_half_strict_of_halfEq
        SymQStab.Half.fullBoundedEq SymQStab.Half.fullBounded
        hbal hB hnd hρ0 hρ1
  rcases eq_or_lt_of_le hq2 with hq1eq | hq1lt
  · subst hq1eq
    simp [Phase1.Sq_one_exp, Phase1.expect_const]
  · have hpos : ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
        IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < ρ → ρ < 1 →
        Sq q ρ < expect (fun x => Sq q (noiseOp ρ f x)) :=
      fun N f ρ hbal hB hnd hρ0 hρ1 =>
        Phase1.delta_pos_Ico_half_one hbal hB hnd hρ0 hρ1 hsqhalf hq1 hq1lt
    exact (Phase1.even_strictConcave_bounded_and_eq
      (Ψ := Sq q) (Phase1.Sq_neg q)
      (Phase1.strictConcaveOn_Sq (by linarith) hq1lt) hpos).1 N f ρ hbal hbd hρ
