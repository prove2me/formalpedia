-- Prove2me | solution 1 for StationaryBipMatching.indep_chain_test_function
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:10:40.079404+00:00
-- url     : https://prove2.me/submissions/2eee15b3-bdf0-4c44-95fd-09a9d7c4120d

import Mathlib

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace SEMI

/-! ### Product summability -/

lemma hasSum_pi_prod (m : ℕ) : ∀ (g : Fin m → ℕ → ℝ) (s : Fin m → ℝ),
    (∀ i n, 0 ≤ g i n) → (∀ i, HasSum (g i) (s i)) →
    HasSum (fun y : Fin m → ℕ => ∏ i, g i (y i)) (∏ i, s i) := by
  induction m with
  | zero =>
    intro g s _ _
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    convert hasSum_fintype (fun _ : Fin 0 → ℕ => (1:ℝ)) using 1
    simp
  | succ m ih =>
    intro g s h0 hs
    have ih' := ih (fun i : Fin m => g i.succ) (fun i : Fin m => s i.succ) (fun (i : Fin m) n => h0 _ n) (fun i : Fin m => hs _)
    have hsum : Summable (fun p : ℕ × (Fin m → ℕ) => g 0 p.1 * ∏ i : Fin m, g i.succ (p.2 i)) :=
      Summable.mul_of_nonneg (f := g 0) (g := fun y : Fin m → ℕ => ∏ i : Fin m, g i.succ (y i))
        (hs 0).summable ih'.summable (fun n => h0 0 n)
        (fun y => Finset.prod_nonneg fun i _ => h0 _ _)
    have hmul : HasSum (fun p : ℕ × (Fin m → ℕ) => g 0 p.1 * ∏ i : Fin m, g i.succ (p.2 i))
        (s 0 * ∏ i : Fin m, s i.succ) :=
      HasSum.mul (f := g 0) (g := fun y : Fin m → ℕ => ∏ i : Fin m, g i.succ (y i)) (hs 0) ih' hsum
    let e := Fin.consEquiv (fun _ : Fin (m+1) => ℕ)
    have key : (fun y : Fin (m+1) → ℕ => ∏ i, g i (y i)) ∘ e =
        fun p : ℕ × (Fin m → ℕ) => g 0 p.1 * ∏ i : Fin m, g i.succ (p.2 i) := by
      funext p; simp [e, Fin.consEquiv, Fin.prod_univ_succ]
    rw [← e.hasSum_iff, key, Fin.prod_univ_succ]
    exact hmul

lemma summable_pi_prod {m : ℕ} (g : Fin m → ℕ → ℝ)
    (h0 : ∀ i n, 0 ≤ g i n) (hs : ∀ i, Summable (g i)) :
    Summable (fun y : Fin m → ℕ => ∏ i, g i (y i)) :=
  (hasSum_pi_prod m g (fun i => ∑' n, g i n) h0 (fun i => (hs i).hasSum)).summable

/-! ### Shift of ℕ-indexed sums of ℤ-indexed functions -/

lemma hasSum_shift (g : ℤ → ℝ) (hg : g (-1) = 0) (s : ℝ) :
    HasSum (fun n : ℕ => g ((n:ℤ) - 1)) s ↔ HasSum (fun n : ℕ => g n) s := by
  have h := hasSum_nat_add_iff (f := fun n : ℕ => g ((n:ℤ) - 1)) 1 (g := s)
  simp only [range_one, sum_singleton, Nat.cast_zero, zero_sub, hg, add_zero, Nat.cast_add,
    Nat.cast_one, add_sub_cancel_right] at h
  exact h.symm

/-! ### The one-dimensional kernel -/

/-- Transition kernel of an immigration–death chain from `x` (binomial(x,a) ⊛ Poisson(c)),
defined by the Pascal recursion; `y : ℤ` with value `0` for `y < 0`. -/
noncomputable def Kb (a c : ℝ) : ℕ → ℤ → ℝ
  | 0, y => if 0 ≤ y then Real.exp (-c) * c ^ y.toNat / (y.toNat.factorial : ℝ) else 0
  | x+1, y => (1 - a) * Kb a c x y + a * Kb a c x (y - 1)

lemma Kb_succ (a c : ℝ) (x : ℕ) (y : ℤ) :
    Kb a c (x+1) y = (1 - a) * Kb a c x y + a * Kb a c x (y - 1) := rfl

lemma Kb_neg (a c : ℝ) (x : ℕ) {y : ℤ} (hy : y < 0) : Kb a c x y = 0 := by
  induction x generalizing y with
  | zero => simp [Kb, not_le.mpr hy]
  | succ x ih => rw [Kb_succ, ih hy, ih (by omega)]; ring

lemma Kb_nonneg {a c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hc : 0 ≤ c) (x : ℕ) (y : ℤ) :
    0 ≤ Kb a c x y := by
  induction x generalizing y with
  | zero => simp only [Kb]; split_ifs <;> positivity
  | succ x ih =>
    rw [Kb_succ]
    exact add_nonneg (mul_nonneg (by linarith) (ih y)) (mul_nonneg ha0 (ih _))

lemma Kb_hasSum (a : ℝ) {c : ℝ} (hc : 0 ≤ c) (x : ℕ) : HasSum (fun n : ℕ => Kb a c x n) 1 := by
  induction x with
  | zero =>
    have := hasSum_one_poissonMeasure c.toNNReal
    rw [Real.coe_toNNReal _ hc] at this
    simpa [Kb] using this
  | succ x ih =>
    have h2 : HasSum (fun n : ℕ => Kb a c x ((n:ℤ) - 1)) 1 :=
      (hasSum_shift _ (Kb_neg a c x (by norm_num)) 1).mpr ih
    have := (ih.mul_left (1 - a)).add (h2.mul_left a)
    simp only [mul_one, sub_add_cancel] at this
    simpa [Kb_succ] using this

lemma Kb_zero_time (x : ℕ) (y : ℤ) : Kb 1 0 x y = if y = x then 1 else 0 := by
  induction x generalizing y with
  | zero =>
    simp only [Kb, Nat.cast_zero]
    by_cases hy : 0 ≤ y
    · rw [if_pos hy]
      by_cases h0 : y = 0
      · subst h0; simp
      · rw [if_neg h0]
        have : y.toNat ≠ 0 := by omega
        simp [zero_pow this]
    · rw [if_neg hy, if_neg (by omega)]
  | succ x ih =>
    rw [Kb_succ, ih, ih]
    simp only [sub_self, zero_mul, zero_add, one_mul, Nat.cast_succ]
    by_cases h : y = x + 1
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]

/-! ### Dominating kernel -/

noncomputable def Ub (ρ : ℝ) : ℕ → ℤ → ℝ
  | 0, y => if 0 ≤ y then ρ ^ y.toNat / (y.toNat.factorial : ℝ) else 0
  | x+1, y => Ub ρ x y + Ub ρ x (y - 1)

lemma Ub_neg (ρ : ℝ) (x : ℕ) {y : ℤ} (hy : y < 0) : Ub ρ x y = 0 := by
  induction x generalizing y with
  | zero => simp [Ub, not_le.mpr hy]
  | succ x ih => simp only [Ub, ih hy, ih (by omega : y - 1 < 0)]; ring

lemma Ub_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (x : ℕ) (y : ℤ) : 0 ≤ Ub ρ x y := by
  induction x generalizing y with
  | zero => simp only [Ub]; split_ifs <;> positivity
  | succ x ih => simp only [Ub]; exact add_nonneg (ih _) (ih _)

lemma Ub_summable {ρ : ℝ} (hρ : 0 ≤ ρ) (x : ℕ) : Summable (fun n : ℕ => Ub ρ x n) := by
  induction x with
  | zero =>
    have h0 := hasSum_one_poissonMeasure ρ.toNNReal
    rw [Real.coe_toNNReal _ hρ] at h0
    have := h0.summable.mul_left (Real.exp ρ)
    refine this.congr fun n => ?_
    simp only [Ub, Nat.cast_nonneg, if_true, Int.toNat_natCast]
    rw [← mul_div_assoc, ← mul_assoc, ← Real.exp_add]; simp
  | succ x ih =>
    have h2 : Summable (fun n : ℕ => Ub ρ x ((n:ℤ) - 1)) :=
      ((hasSum_shift _ (Ub_neg ρ x (by norm_num)) _).mpr ih.hasSum).summable
    simpa [Ub] using ih.add h2

lemma Kb_le_Ub {a c ρ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hc : 0 ≤ c) (hcρ : c ≤ ρ)
    (x : ℕ) (y : ℤ) : |Kb a c x y| ≤ Ub ρ x y := by
  induction x generalizing y with
  | zero =>
    simp only [Kb, Ub]
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
      have h1 : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h2 : c ^ y.toNat ≤ ρ ^ y.toNat := pow_le_pow_left₀ hc hcρ _
      have h3 : (0:ℝ) < (y.toNat.factorial : ℝ) := by positivity
      rw [div_le_div_iff_of_pos_right h3]
      calc Real.exp (-c) * c ^ y.toNat ≤ 1 * c ^ y.toNat :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ ρ ^ y.toNat := by linarith
    · simp
  | succ x ih =>
    rw [Kb_succ]
    simp only [Ub]
    calc |(1 - a) * Kb a c x y + a * Kb a c x (y - 1)|
        ≤ |(1 - a) * Kb a c x y| + |a * Kb a c x (y - 1)| := abs_add_le _ _
      _ = (1 - a) * |Kb a c x y| + a * |Kb a c x (y - 1)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - a), abs_of_nonneg ha0]
      _ ≤ 1 * Ub ρ x y + 1 * Ub ρ x (y - 1) := by
          gcongr
          · linarith
          · exact ih y
          · exact ih _
      _ = _ := by ring

/-! ### Time parametrization and the backward equation -/

noncomputable def aF (κ s : ℝ) : ℝ := Real.exp (-(κ * s))
noncomputable def cF (κ ρ s : ℝ) : ℝ := ρ * (1 - Real.exp (-(κ * s)))
noncomputable def Kf (κ ρ s : ℝ) (x : ℕ) (y : ℤ) : ℝ := Kb (aF κ s) (cF κ ρ s) x y

lemma aF_deriv (κ s : ℝ) : HasDerivAt (aF κ) (-κ * aF κ s) s := by
  have h : HasDerivAt (fun t => Real.exp (-(κ * t))) (Real.exp (-(κ * s)) * (-(κ * 1))) s :=
    ((hasDerivAt_id' s).const_mul κ).neg.exp
  unfold aF
  exact h.congr_deriv (by ring)

lemma cF_deriv (κ ρ s : ℝ) : HasDerivAt (cF κ ρ) (ρ * κ * aF κ s) s := by
  have h := ((aF_deriv κ s).const_sub 1).const_mul ρ
  have e : cF κ ρ = fun t => ρ * (1 - aF κ t) := by funext t; rfl
  rw [e]
  exact h.congr_deriv (by ring)

lemma aF_pos (κ s : ℝ) : 0 < aF κ s := Real.exp_pos _

lemma aF_le_one {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) : aF κ s ≤ 1 :=
  Real.exp_le_one_iff.mpr (by nlinarith)

lemma cF_nonneg {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 ≤ s) : 0 ≤ cF κ ρ s := by
  unfold cF; have := aF_le_one hκ hs; unfold aF at this; nlinarith

lemma cF_le {κ ρ s : ℝ} (hρ : 0 ≤ ρ) : cF κ ρ s ≤ ρ := by
  unfold cF; have := Real.exp_pos (-(κ * s)); nlinarith

/-- The backward equation in the "a-form". -/
lemma Kf_deriv (κ ρ s : ℝ) (x : ℕ) (y : ℤ) : HasDerivAt (fun t => Kf κ ρ t x y)
    (ρ * κ * aF κ s * (Kf κ ρ s x (y-1) - Kf κ ρ s x y)
      - κ * aF κ s * x * (Kf κ ρ s (x-1) (y-1) - Kf κ ρ s (x-1) y)) s := by
  induction x generalizing y with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero]
    by_cases hy : 0 ≤ y
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, y = n := ⟨y.toNat, (Int.toNat_of_nonneg hy).symm⟩
      have hfun : (fun t => Kf κ ρ t 0 (n:ℤ)) =
          fun t => Real.exp (-(cF κ ρ t)) * cF κ ρ t ^ n / (n.factorial : ℝ) := by
        funext t; simp [Kf, Kb]
      rw [hfun]
      have hc := cF_deriv κ ρ s
      have h := (((Real.hasDerivAt_exp _).comp s hc.neg).mul (hc.pow n)).div_const
        (n.factorial : ℝ)
      refine h.congr_deriv ?_
      have hf : (0:ℝ) < n.factorial := by positivity
      simp only [Function.comp, Pi.neg_apply, Pi.pow_apply]
      set c := cF κ ρ s
      cases n with
      | zero =>
        have e1 : Kf κ ρ s 0 ((0:ℕ):ℤ) = Real.exp (-c) := by simp [Kf, Kb, c]
        have e2 : Kf κ ρ s 0 (((0:ℕ):ℤ) - 1) = 0 := Kb_neg _ _ 0 (by norm_num)
        rw [e1, e2]; simp; ring
      | succ k =>
        have e1 : Kf κ ρ s 0 ((k+1:ℕ):ℤ) = Real.exp (-c) * c ^ (k+1) / ((k+1).factorial : ℝ) := by
          simp only [Kf, Kb, Nat.cast_nonneg, if_true, Int.toNat_natCast]; rfl
        have e2 : Kf κ ρ s 0 (((k+1:ℕ):ℤ) - 1) = Real.exp (-c) * c ^ k / (k.factorial : ℝ) := by
          have : ((k+1:ℕ):ℤ) - 1 = (k:ℤ) := by push_cast; ring
          rw [this]; simp only [Kf, Kb, Nat.cast_nonneg, if_true, Int.toNat_natCast]; rfl
        rw [e1, e2]
        have hk : (0:ℝ) < k.factorial := by positivity
        simp only [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel, Nat.cast_succ]
        field_simp
        ring
    · have hfun : (fun t => Kf κ ρ t 0 y) = fun _ => 0 := by
        funext t; exact Kb_neg _ _ 0 (by omega)
      rw [hfun]
      have h1 : Kf κ ρ s 0 y = 0 := Kb_neg _ _ 0 (by omega)
      have h2 : Kf κ ρ s 0 (y-1) = 0 := Kb_neg _ _ 0 (by omega)
      rw [h1, h2]; simpa using hasDerivAt_const s (0:ℝ)
  | succ x ih =>
    have hfun : (fun t => Kf κ ρ t (x+1) y) =
        fun t => (1 - aF κ t) * Kf κ ρ t x y + aF κ t * Kf κ ρ t x (y - 1) := by
      funext t; simp [Kf, Kb_succ]
    rw [hfun]
    have hA := aF_deriv κ s
    have h := ((hA.const_sub 1).mul (ih y)).add (hA.mul (ih (y - 1)))
    refine h.congr_deriv ?_
    cases x with
    | zero => simp only [Kf, Kb_succ, Nat.cast_zero, Nat.zero_add, Nat.sub_self, Nat.cast_one]; ring
    | succ x =>
      simp only [Kf, Kb_succ, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

/-- The backward equation `∂ₛ K = λ (K(x+1) − K(x)) + κ x (K(x−1) − K(x))`. -/
lemma Kf_backward (κ ρ s : ℝ) (x : ℕ) (y : ℤ) : HasDerivAt (fun t => Kf κ ρ t x y)
    (ρ * κ * (Kf κ ρ s (x+1) y - Kf κ ρ s x y)
      + κ * x * (Kf κ ρ s (x-1) y - Kf κ ρ s x y)) s := by
  refine (Kf_deriv κ ρ s x y).congr_deriv ?_
  cases x with
  | zero => simp only [Kf, Kb_succ, Nat.cast_zero]; ring
  | succ x => simp only [Kf, Kb_succ, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring

/-! ### Product kernel -/

section Product

variable {m : ℕ} (lam kap : Fin m → ℝ)

noncomputable def Ki (s : ℝ) (i : Fin m) (x y : ℕ) : ℝ := Kf (kap i) (lam i / kap i) s x (y:ℤ)

noncomputable def Pk (s : ℝ) (q y : Fin m → ℕ) : ℝ := ∏ i, Ki lam kap s i (q i) (y i)

noncomputable def Uk (q y : Fin m → ℕ) : ℝ := ∏ i, Ub (lam i / kap i) (q i) (y i)

variable {lam kap}
variable (hl : ∀ i, 0 < lam i) (hk : ∀ i, 0 < kap i)
include hl hk

lemma rho_nonneg (i : Fin m) : 0 ≤ lam i / kap i := (div_pos (hl i) (hk i)).le

lemma Ki_nonneg {s : ℝ} (hs : 0 ≤ s) (i : Fin m) (x y : ℕ) : 0 ≤ Ki lam kap s i x y :=
  Kb_nonneg (aF_pos _ _).le (aF_le_one (hk i).le hs) (cF_nonneg (hk i).le (rho_nonneg hl hk i) hs) _ _

lemma Ki_le {s : ℝ} (hs : 0 ≤ s) (i : Fin m) (x y : ℕ) :
    |Ki lam kap s i x y| ≤ Ub (lam i / kap i) x y :=
  Kb_le_Ub (aF_pos _ _).le (aF_le_one (hk i).le hs) (cF_nonneg (hk i).le (rho_nonneg hl hk i) hs)
    (cF_le (rho_nonneg hl hk i)) _ _

lemma Ki_hasSum {s : ℝ} (hs : 0 ≤ s) (i : Fin m) (x : ℕ) :
    HasSum (fun n : ℕ => Ki lam kap s i x n) 1 :=
  Kb_hasSum _ (cF_nonneg (hk i).le (rho_nonneg hl hk i) hs) x

lemma Pk_nonneg {s : ℝ} (hs : 0 ≤ s) (q y : Fin m → ℕ) : 0 ≤ Pk lam kap s q y :=
  Finset.prod_nonneg fun i _ => Ki_nonneg hl hk hs i _ _

lemma Pk_hasSum {s : ℝ} (hs : 0 ≤ s) (q : Fin m → ℕ) : HasSum (fun y => Pk lam kap s q y) 1 := by
  have := hasSum_pi_prod m (fun i n => Ki lam kap s i (q i) n) (fun _ => 1)
    (fun i n => Ki_nonneg hl hk hs i _ _) (fun i => Ki_hasSum hl hk hs i (q i))
  simpa [Pk] using this

lemma Uk_summable (q : Fin m → ℕ) : Summable (fun y => Uk lam kap q y) :=
  summable_pi_prod (fun i n => Ub (lam i / kap i) (q i) n)
    (fun i _ => Ub_nonneg (rho_nonneg hl hk i) _ _) (fun i => Ub_summable (rho_nonneg hl hk i) _)

lemma Pk_le {s : ℝ} (hs : 0 ≤ s) (q y : Fin m → ℕ) : |Pk lam kap s q y| ≤ Uk lam kap q y := by
  unfold Pk Uk
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => Ki_le hl hk hs i _ _)

end Product

/-! ### The semigroup applied to `f` -/

section Semigroup

variable {m : ℕ} (lam kap : Fin m → ℝ)

noncomputable def Psum (f : (Fin m → ℕ) → ℝ) (s : ℝ) (q : Fin m → ℕ) : ℝ :=
  ∑' y, Pk lam kap s q y * f y

noncomputable def Gen (W : (Fin m → ℕ) → ℝ) (q : Fin m → ℕ) : ℝ :=
  ∑ i, (lam i * (W (Function.update q i (q i + 1)) - W q) +
    kap i * (q i : ℝ) * (W (Function.update q i (q i - 1)) - W q))

noncomputable def Dk (s : ℝ) (i : Fin m) (x y : ℕ) : ℝ :=
  lam i * (Ki lam kap s i (x+1) y - Ki lam kap s i x y) +
    kap i * x * (Ki lam kap s i (x-1) y - Ki lam kap s i x y)

/-- Expanded derivative of a product-kernel term. -/
noncomputable def Ek (s : ℝ) (q y : Fin m → ℕ) : ℝ :=
  ∑ i, (lam i * (Pk lam kap s (Function.update q i (q i + 1)) y - Pk lam kap s q y) +
    kap i * (q i : ℝ) * (Pk lam kap s (Function.update q i (q i - 1)) y - Pk lam kap s q y))

variable {lam kap}
variable (hl : ∀ i, 0 < lam i) (hk : ∀ i, 0 < kap i)
variable {f : (Fin m → ℕ) → ℝ} {B : ℝ} (hB : ∀ q, |f q| ≤ B)

include hk in
lemma Ki_deriv (s : ℝ) (i : Fin m) (x y : ℕ) :
    HasDerivAt (fun t => Ki lam kap t i x y) (Dk lam kap s i x y) s := by
  have h := Kf_backward (kap i) (lam i / kap i) s x (y:ℤ)
  refine h.congr_deriv ?_
  have : lam i / kap i * kap i = lam i := div_mul_cancel₀ _ (hk i).ne'
  simp only [Dk, Ki, this]

lemma Pk_update (s : ℝ) (q y : Fin m → ℕ) (i : Fin m) (v : ℕ) :
    (∏ j ∈ Finset.univ.erase i, Ki lam kap s j (q j) (y j)) * Ki lam kap s i v (y i) =
      Pk lam kap s (Function.update q i v) y := by
  unfold Pk
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

include hk in
lemma Pk_deriv (s : ℝ) (q y : Fin m → ℕ) :
    HasDerivAt (fun t => Pk lam kap t q y) (Ek lam kap s q y) s := by
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ) (x := s)
    (f := fun i t => Ki lam kap t i (q i) (y i)) (fun i _ => Ki_deriv hk s i (q i) (y i))
  refine h.congr_deriv ?_
  unfold Ek
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_eq_mul]
  unfold Dk
  have e1 := Pk_update (lam := lam) (kap := kap) s q y i (q i + 1)
  have e2 := Pk_update (lam := lam) (kap := kap) s q y i (q i - 1)
  have e0 := Pk_update (lam := lam) (kap := kap) s q y i (q i)
  rw [Function.update_eq_self] at e0
  rw [← e1, ← e2, ← e0]
  ring

include hl hk hB

lemma term_bound {s : ℝ} (hs : 0 ≤ s) (q y : Fin m → ℕ) :
    |Pk lam kap s q y * f y| ≤ Pk lam kap s q y * B := by
  rw [abs_mul, abs_of_nonneg (Pk_nonneg hl hk hs q y)]
  exact mul_le_mul_of_nonneg_left (hB y) (Pk_nonneg hl hk hs q y)

lemma term_summable {s : ℝ} (hs : 0 ≤ s) (q : Fin m → ℕ) :
    Summable (fun y => Pk lam kap s q y * f y) :=
  Summable.of_norm_bounded ((Pk_hasSum hl hk hs q).summable.mul_right B)
    (fun y => by simpa [Real.norm_eq_abs] using term_bound hl hk hB hs q y)

lemma Psum_abs {s : ℝ} (hs : 0 ≤ s) (q : Fin m → ℕ) : |Psum lam kap f s q| ≤ B := by
  have h1 := (term_summable hl hk hB hs q).hasSum
  have h2 := (Pk_hasSum hl hk hs q).mul_right B
  have h3 := ((Pk_hasSum hl hk hs q).mul_right B).neg
  rw [one_mul] at h2 h3
  rw [abs_le]
  constructor
  · exact hasSum_le (fun y => by have := term_bound hl hk hB hs q y; rw [abs_le] at this; linarith) h3 h1
  · exact hasSum_le (fun y => by have := term_bound hl hk hB hs q y; rw [abs_le] at this; linarith) h1 h2

omit hl hk hB in
lemma Pk_zero_time (q y : Fin m → ℕ) : Pk lam kap 0 q y = if y = q then 1 else 0 := by
  unfold Pk Ki Kf
  have ha : ∀ i, aF (kap i) 0 = 1 := fun i => by simp [aF]
  have hc : ∀ i, cF (kap i) (lam i / kap i) 0 = 0 := fun i => by simp [cF]
  simp only [ha, hc, Kb_zero_time, Nat.cast_inj]
  rw [Finset.prod_boole]
  by_cases h : y = q
  · simp [h]
  · rw [if_neg, if_neg h]
    intro hall
    exact h (funext fun i => hall i (Finset.mem_univ i))

omit hl hk hB in
lemma Psum_zero_time (q : Fin m → ℕ) : Psum lam kap f 0 q = f q := by
  unfold Psum
  simp only [Pk_zero_time, ite_mul, one_mul, zero_mul]
  exact tsum_ite_eq q f

/-- The bound for the derivative terms. -/
noncomputable def ubd (q y : Fin m → ℕ) : ℝ :=
  ∑ i, (lam i * (Uk lam kap (Function.update q i (q i + 1)) y + Uk lam kap q y) +
    kap i * (q i : ℝ) * (Uk lam kap (Function.update q i (q i - 1)) y + Uk lam kap q y)) * B

omit hB in
lemma ubd_summable (q : Fin m → ℕ) : Summable (fun y => ubd (lam := lam) (kap := kap) (B := B) q y) := by
  unfold ubd
  apply summable_sum
  intro i _
  refine Summable.mul_right _ ?_
  exact (((Uk_summable hl hk _).add (Uk_summable hl hk _)).mul_left _).add
    (((Uk_summable hl hk _).add (Uk_summable hl hk _)).mul_left _)

lemma Ek_bound {s : ℝ} (hs : 0 ≤ s) (q y : Fin m → ℕ) :
    ‖Ek lam kap s q y * f y‖ ≤ ubd (lam := lam) (kap := kap) (B := B) q y := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB q)
  rw [Real.norm_eq_abs, abs_mul]
  unfold Ek ubd
  rw [← Finset.sum_mul]
  refine le_trans (mul_le_mul (Finset.abs_sum_le_sum_abs _ _) (hB y) (abs_nonneg _)
    (Finset.sum_nonneg fun i _ => abs_nonneg _)) ?_
  simp only [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ hB0
  have hq : (0:ℝ) ≤ kap i * (q i : ℝ) := mul_nonneg (hk i).le (Nat.cast_nonneg _)
  have a1 := Pk_le hl hk hs (Function.update q i (q i + 1)) y
  have a2 := Pk_le hl hk hs (Function.update q i (q i - 1)) y
  have a3 := Pk_le hl hk hs q y
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul, abs_of_pos (hl i), abs_of_nonneg hq]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (le_trans (abs_sub _ _) (add_le_add a1 a3)) (hl i).le)
    (mul_le_mul_of_nonneg_left (le_trans (abs_sub _ _) (add_le_add a2 a3)) hq)

lemma Ek_hasSum {s : ℝ} (hs : 0 ≤ s) (q : Fin m → ℕ) :
    HasSum (fun y => Ek lam kap s q y * f y) (Gen lam kap (Psum lam kap f s) q) := by
  unfold Ek Gen
  simp only [Finset.sum_mul]
  apply hasSum_sum
  intro i _
  have h1 := (term_summable hl hk hB hs (Function.update q i (q i + 1))).hasSum
  have h2 := (term_summable hl hk hB hs (Function.update q i (q i - 1))).hasSum
  have h0 := (term_summable hl hk hB hs q).hasSum
  have := ((h1.sub h0).mul_left (lam i)).add ((h2.sub h0).mul_left (kap i * (q i : ℝ)))
  unfold Psum
  refine this.congr_fun (fun y => ?_)
  ring

lemma Psum_deriv {s : ℝ} (hs : 0 < s) (q : Fin m → ℕ) :
    HasDerivAt (fun t => Psum lam kap f t q) (Gen lam kap (Psum lam kap f s) q) s := by
  have h := hasDerivAt_tsum_of_isPreconnected (ubd_summable hl hk q) isOpen_Ioi isPreconnected_Ioi
    (g := fun y t => Pk lam kap t q y * f y) (g' := fun y t => Ek lam kap t q y * f y)
    (fun y t _ => (Pk_deriv hk t q y).mul_const (f y))
    (fun y t ht => Ek_bound hl hk hB (le_of_lt ht) q y) (Set.mem_Ioi.mpr hs)
    (term_summable hl hk hB hs.le q) (Set.mem_Ioi.mpr hs)
  rw [← (Ek_hasSum hl hk hB hs.le q).tsum_eq]
  exact h

omit hl hB in
lemma Pk_continuous (q y : Fin m → ℕ) : Continuous (fun t => Pk lam kap t q y) :=
  continuous_iff_continuousAt.mpr fun t => (Pk_deriv hk t q y).continuousAt

lemma Psum_continuousOn (q : Fin m → ℕ) : ContinuousOn (fun t => Psum lam kap f t q) (Set.Ici 0) := by
  unfold Psum
  refine continuousOn_tsum (u := fun y => Uk lam kap q y * B)
    (fun y => ((Pk_continuous hk q y).mul continuous_const).continuousOn)
    ((Uk_summable hl hk q).mul_right B) ?_
  intro y t ht
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (Pk_le hl hk ht q y) (hB y) (abs_nonneg _)
    (le_trans (abs_nonneg _) (Pk_le hl hk ht q y))

lemma Gen_Psum_continuousOn (q : Fin m → ℕ) :
    ContinuousOn (fun t => Gen lam kap (Psum lam kap f t) q) (Set.Ici 0) := by
  unfold Gen
  apply continuousOn_finsetSum
  intro i _
  have c1 := Psum_continuousOn hl hk hB (Function.update q i (q i + 1))
  have c2 := Psum_continuousOn hl hk hB (Function.update q i (q i - 1))
  have c0 := Psum_continuousOn hl hk hB q
  exact ((c1.sub c0).const_smul (lam i)).add ((c2.sub c0).const_smul (kap i * (q i : ℝ)))

lemma Psum_ftc {S : ℝ} (hS : 0 ≤ S) (q : Fin m → ℕ) :
    Psum lam kap f S q - f q = ∫ s in (0:ℝ)..S, Gen lam kap (Psum lam kap f s) q := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hS
    ((Psum_continuousOn hl hk hB q).mono Set.Icc_subset_Ici_self)
    (fun s hs => Psum_deriv hl hk hB hs.1 q)
    (((Gen_Psum_continuousOn hl hk hB q).mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hS),
    Psum_zero_time]

end Semigroup

/-! ### Monotonicity of the semigroup -/

section Mono

variable {m : ℕ} {lam kap : Fin m → ℝ}

lemma Pk_update2 (s : ℝ) (q y : Fin m → ℕ) (i : Fin m) (v w : ℕ) :
    (∏ j ∈ Finset.univ.erase i, Ki lam kap s j (q j) (y j)) * Ki lam kap s i v w =
      Pk lam kap s (Function.update q i v) (Function.update y i w) := by
  unfold Pk
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
    Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma Pk_succ (s : ℝ) (q y : Fin m → ℕ) (i : Fin m) :
    Pk lam kap s (Function.update q i (q i + 1)) y =
      (1 - aF (kap i) s) * Pk lam kap s q y +
      aF (kap i) s * (if 1 ≤ y i then Pk lam kap s q (Function.update y i (y i - 1)) else 0) := by
  have e1 := Pk_update2 (lam := lam) (kap := kap) s q y i (q i + 1) (y i)
  have e0 := Pk_update2 (lam := lam) (kap := kap) s q y i (q i) (y i)
  rw [Function.update_eq_self, Function.update_eq_self] at e0
  rw [Function.update_eq_self] at e1
  rw [← e1, ← e0]
  have hK : Ki lam kap s i (q i + 1) (y i) = (1 - aF (kap i) s) * Ki lam kap s i (q i) (y i)
      + aF (kap i) s * Kf (kap i) (lam i / kap i) s (q i) ((y i : ℤ) - 1) := by
    simp only [Ki, Kf, Kb_succ]
  rw [hK]
  split_ifs with h
  · have e2 := Pk_update2 (lam := lam) (kap := kap) s q y i (q i) (y i - 1)
    rw [Function.update_eq_self] at e2
    rw [← e2]
    have : ((y i : ℤ) - 1) = ((y i - 1 : ℕ) : ℤ) := by omega
    rw [this]; simp only [Ki]; ring
  · have : (y i : ℤ) - 1 < 0 := by omega
    simp only [Kf]
    rw [Kb_neg _ _ _ this]; ring

lemma monotone_of_step (g : (Fin m → ℕ) → ℝ)
    (h : ∀ q i, g q ≤ g (Function.update q i (q i + 1))) : Monotone g := by
  suffices H : ∀ n, ∀ q q' : Fin m → ℕ, q ≤ q' → ∑ i, (q' i - q i) = n → g q ≤ g q' by
    intro q q' hqq; exact H _ q q' hqq rfl
  intro n
  induction n with
  | zero =>
    intro q q' hqq hs
    have : q = q' := by
      funext i
      have h1 := (Finset.sum_eq_zero_iff.mp hs) i (Finset.mem_univ i)
      have h2 : q i ≤ q' i := hqq i
      omega
    rw [this]
  | succ n ih =>
    intro q q' hqq hs
    obtain ⟨i, hi⟩ : ∃ i, q i < q' i := by
      by_contra hne
      push Not at hne
      have : ∑ i, (q' i - q i) = 0 := Finset.sum_eq_zero fun i _ => by have := hne i; omega
      omega
    have hle : Function.update q i (q i + 1) ≤ q' := by
      intro j
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; omega
      · rw [Function.update_of_ne hj]; exact hqq j
    refine le_trans (h q i) (ih _ _ hle ?_)
    have e1 : ∑ j, (q' j - q j) = (q' i - q i) + ∑ j ∈ Finset.univ.erase i, (q' j - q j) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have e2 : ∑ j, (q' j - Function.update q i (q i + 1) j) =
        (q' i - (q i + 1)) + ∑ j ∈ Finset.univ.erase i, (q' j - q j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [Function.update_self]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    omega

variable (hl : ∀ i, 0 < lam i) (hk : ∀ i, 0 < kap i)
variable {f : (Fin m → ℕ) → ℝ} {B : ℝ} (hB : ∀ q, |f q| ≤ B) (hf : Monotone f)
include hl hk hB hf

lemma Psum_step {s : ℝ} (hs : 0 ≤ s) (q : Fin m → ℕ) (i : Fin m) :
    Psum lam kap f s q ≤ Psum lam kap f s (Function.update q i (q i + 1)) := by
  let e : (Fin m → ℕ) → (Fin m → ℕ) := fun z => Function.update z i (z i + 1)
  have einj : Function.Injective e := by
    intro z w h
    funext j
    have := congrFun h j
    by_cases hj : j = i
    · subst hj; simpa [e] using this
    · simpa [e, Function.update_of_ne hj] using this
  have hT : Summable (fun z => Pk lam kap s q z * f (e z)) :=
    Summable.of_norm_bounded ((Pk_hasSum hl hk hs q).summable.mul_right B)
      (fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Pk_nonneg hl hk hs q z)]
        exact mul_le_mul_of_nonneg_left (hB _) (Pk_nonneg hl hk hs q z))
  let F : (Fin m → ℕ) → ℝ := fun y =>
    (if 1 ≤ y i then Pk lam kap s q (Function.update y i (y i - 1)) else 0) * f y
  have hFe : F ∘ e = fun z => Pk lam kap s q z * f (e z) := by
    funext z
    simp [F, e]
  have hFz : ∀ y, y ∉ Set.range e → F y = 0 := by
    intro y hy
    simp only [F]
    rw [if_neg, zero_mul]
    intro h1
    apply hy
    refine ⟨Function.update y i (y i - 1), ?_⟩
    simp only [e, Function.update_self, Function.update_idem]
    rw [Nat.sub_add_cancel h1, Function.update_eq_self]
  have hFs : HasSum F (∑' z, Pk lam kap s q z * f (e z)) := by
    rw [← einj.hasSum_iff hFz, hFe]; exact hT.hasSum
  have hP : HasSum (fun y => Pk lam kap s q y * f y) (Psum lam kap f s q) :=
    (term_summable hl hk hB hs q).hasSum
  have hsum : HasSum (fun y => Pk lam kap s (Function.update q i (q i + 1)) y * f y)
      ((1 - aF (kap i) s) * Psum lam kap f s q +
        aF (kap i) s * ∑' z, Pk lam kap s q z * f (e z)) := by
    refine ((hP.mul_left (1 - aF (kap i) s)).add (hFs.mul_left (aF (kap i) s))).congr_fun ?_
    intro y; rw [Pk_succ]; simp only [F]; ring
  have hge : Psum lam kap f s q ≤ ∑' z, Pk lam kap s q z * f (e z) := by
    refine hasSum_le (fun z => mul_le_mul_of_nonneg_left (hf ?_) (Pk_nonneg hl hk hs q z)) hP hT.hasSum
    intro j
    simp only [e, Function.update_apply]
    split_ifs with hj
    · subst hj; omega
    · exact le_rfl
  have hval : Psum lam kap f s (Function.update q i (q i + 1)) =
      (1 - aF (kap i) s) * Psum lam kap f s q +
        aF (kap i) s * ∑' z, Pk lam kap s q z * f (e z) := hsum.tsum_eq
  rw [hval]
  have ha0 := aF_pos (kap i) s
  have := mul_le_mul_of_nonneg_left hge ha0.le
  linarith

lemma Psum_mono {s : ℝ} (hs : 0 ≤ s) : Monotone (Psum lam kap f s) :=
  monotone_of_step _ (fun q i => Psum_step hl hk hB hf hs q i)

end Mono

/-! ### Large-time limit at the origin -/

section Limit

variable {m : ℕ} {lam kap : Fin m → ℝ}
variable (hl : ∀ i, 0 < lam i) (hk : ∀ i, 0 < kap i)
variable {f : (Fin m → ℕ) → ℝ} {B : ℝ} (hB : ∀ q, |f q| ≤ B)
include hl hk hB

lemma Pk_origin (S : ℝ) (y : Fin m → ℕ) :
    Pk lam kap S 0 y = ∏ i, (Real.exp (-(cF (kap i) (lam i / kap i) S)) *
      cF (kap i) (lam i / kap i) S ^ (y i) / ((y i).factorial : ℝ)) := by
  unfold Pk Ki Kf
  apply Finset.prod_congr rfl
  intro i _
  simp [Kb]

lemma cF_tendsto (i : Fin m) :
    Filter.Tendsto (fun S => cF (kap i) (lam i / kap i) S) Filter.atTop (nhds (lam i / kap i)) := by
  have h1 : Filter.Tendsto (fun S : ℝ => kap i * S) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop (hk i)
  have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
  have h3 := (h2.const_sub 1).const_mul (lam i / kap i)
  simp only [sub_zero, mul_one] at h3
  exact h3

lemma Psum_origin_tendsto :
    Filter.Tendsto (fun S => Psum lam kap f S 0) Filter.atTop
      (nhds (∑' y : Fin m → ℕ, (∏ i, (poissonMeasure (lam i / kap i).toNNReal).real {y i}) * f y)) := by
  unfold Psum
  refine tendsto_tsum_of_dominated_convergence (bound := fun y => Uk lam kap 0 y * B)
    ((Uk_summable hl hk 0).mul_right B) ?_ ?_
  · intro y
    refine Filter.Tendsto.mul_const (f y) ?_
    simp only [Pk_origin hl hk hB]
    apply tendsto_finsetProd
    intro i _
    have hρ : 0 ≤ lam i / kap i := rho_nonneg hl hk i
    rw [poissonMeasure_real_singleton, Real.coe_toNNReal _ hρ]
    have hc := cF_tendsto hl hk hB i
    have hcont : Continuous (fun c : ℝ => Real.exp (-c) * c ^ (y i) / ((y i).factorial : ℝ)) := by
      fun_prop
    exact (hcont.tendsto _).comp hc
  · filter_upwards [Filter.eventually_ge_atTop 0] with S hS y
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (Pk_le hl hk hS 0 y) (hB y) (abs_nonneg _)
      (le_trans (abs_nonneg _) (Pk_le hl hk hS 0 y))

lemma exists_time {η : ℝ} (hη : 0 < η) : ∃ S : ℝ, 0 ≤ S ∧
    (∑' y : Fin m → ℕ, (∏ i, (poissonMeasure (lam i / kap i).toNNReal).real {y i}) * f y) - η ≤
      Psum lam kap f S 0 := by
  have h := Psum_origin_tendsto hl hk hB
  have h2 := h.eventually (lt_mem_nhds (sub_lt_self _ hη))
  obtain ⟨S, hS, hS2⟩ := (h2.and (Filter.eventually_ge_atTop 0)).exists.imp fun S h => h.symm
  exact ⟨S, hS, hS2.le⟩

end Limit

/-! ### Assembly -/

theorem main_aux {m : ℕ} (lam kap : Fin m → ℝ) (hl : ∀ i, 0 < lam i)
    (hk : ∀ i, 0 < kap i) (f : (Fin m → ℕ) → ℝ) (B : ℝ) (hB : ∀ q, |f q| ≤ B) (hf : Monotone f)
    (η : ℝ) (hη : 0 < η) :
    ∃ (W : (Fin m → ℕ) → ℝ) (C : ℝ), Monotone W ∧ (∀ q, |W q| ≤ C) ∧
      ∀ q, (∑' y : Fin m → ℕ, (∏ i, (poissonMeasure (lam i / kap i).toNNReal).real {y i}) * f y)
          - η - f q ≤ Gen lam kap W q := by
  obtain ⟨S, hS, hSlt⟩ := exists_time hl hk hB hη
  have I : ∀ q', IntervalIntegrable (fun s => Psum lam kap f s q') MeasureTheory.volume 0 S :=
    fun q' => ((Psum_continuousOn hl hk hB q').mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hS
  refine ⟨fun q => ∫ s in (0:ℝ)..S, Psum lam kap f s q, B * S, ?_, ?_, ?_⟩
  · intro q q' hqq
    exact intervalIntegral.integral_mono_on hS (I q) (I q')
      (fun s hs => Psum_mono hl hk hB hf hs.1 hqq)
  · intro q
    show |∫ s in (0:ℝ)..S, Psum lam kap f s q| ≤ B * S
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := S) (C := B)
      (f := fun s => Psum lam kap f s q) (fun x hx => by
        rw [Set.uIoc_of_le hS] at hx
        rw [Real.norm_eq_abs]; exact Psum_abs hl hk hB hx.1.le q)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hS] at this
    exact this
  · intro q
    have hgen : Gen lam kap (fun q => ∫ s in (0:ℝ)..S, Psum lam kap f s q) q =
        ∫ s in (0:ℝ)..S, Gen lam kap (Psum lam kap f s) q := by
      unfold Gen
      rw [intervalIntegral.integral_finsetSum (fun i _ =>
        (((I _).sub (I _)).const_mul (lam i)).add (((I _).sub (I _)).const_mul (kap i * (q i : ℝ))))]
      apply Finset.sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_add (((I _).sub (I _)).const_mul _) (((I _).sub (I _)).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (I _) (I _), intervalIntegral.integral_sub (I _) (I _)]
    rw [hgen, ← Psum_ftc hl hk hB hS q]
    have := Psum_mono hl hk hB hf hS (show (0 : Fin m → ℕ) ≤ q from fun i => Nat.zero_le _)
    linarith

end SEMI

theorem solution {m : ℕ} (lam kap : Fin m → ℝ) (hl : ∀ i, 0 < lam i)
    (hk : ∀ i, 0 < kap i) (f : (Fin m → ℕ) → ℝ) (B : ℝ) (hB : ∀ q, |f q| ≤ B) (hf : Monotone f)
    (η : ℝ) (hη : 0 < η) :
    ∃ (W : (Fin m → ℕ) → ℝ) (C : ℝ), Monotone W ∧ (∀ q, |W q| ≤ C) ∧
      ∀ q, (∑' y : Fin m → ℕ, (∏ i, (poissonMeasure (lam i / kap i).toNNReal).real {y i}) * f y)
          - η - f q ≤
        ∑ i, (lam i * (W (Function.update q i (q i + 1)) - W q) +
          kap i * (q i : ℝ) * (W (Function.update q i (q i - 1)) - W q)) :=
  SEMI.main_aux lam kap hl hk f B hB hf η hη
