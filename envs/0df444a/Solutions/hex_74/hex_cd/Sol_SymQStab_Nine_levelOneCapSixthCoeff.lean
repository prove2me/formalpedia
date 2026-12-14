-- Prove2me | solution 1 for SymQStab.Nine.levelOneCapSixthCoeff
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T13:14:28.388744+00:00
-- url     : https://prove2.me/submissions/f9aca2c5-111d-4397-98bc-064ffe17d8ca

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (IsBoolean)
open SymQStab.Structure (fc W1)

/-!
# Level-one cap for Boolean functions with level-one coefficients at most `1/6`

If `g` is `±1`-valued and every `|ĝ({i})| ≤ 1/6`, then `W₁(g) ≤ 2/3`.

Proof: with `s = √W₁` and `u_i = ĝ({i})/s`, `s = E[g · Σ u_i x_i] ≤ E|Σ u_i x_i|`. If `W₁ > 2/3`
then `s > 0.8164`, so `|u_i| ≤ 41/200`, and the Peano–Stein–Fejér Khintchine bound
`E|Σ u_i x_i| ≤ √(2/π) (1 + δ²/(2√(1-δ²)))` (`δ = 41/200`, `Σ u_i² = 1`) gives `s ≤ 0.8152`,
a contradiction.

The Khintchine bound (Stein's method with the explicit Stein solution for `|x|`, Fejér-kernel
anti-concentration and reflection folding of the characteristic function) is adapted from the
Apache-2.0 formalization of Javanmard–Mirrokni–Woodruff, arXiv:2612.11578 (Lemma 3.2(1)).
-/

namespace LevelOneCapAux

open Finset MeasureTheory

universe u v

section Cube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `±1` value of a Boolean coordinate. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- Uniform expectation over the cube `ι → Bool`. -/
noncomputable def E (f : (ι → Bool) → ℝ) : ℝ :=
  (∑ x, f x) / 2 ^ Fintype.card ι

/-- The Rademacher sum `Σ_i b_i x_i`. -/
def radSum (b : ι → ℝ) (x : ι → Bool) : ℝ :=
  ∑ i, b i * sgn (x i)

/-- Power sums `Σ_i b_i^p`. -/
def pow_sum (b : ι → ℝ) (p : ℕ) : ℝ :=
  ∑ i, b i ^ p

theorem E_add (f g : (ι → Bool) → ℝ) : E (fun x => f x + g x) = E f + E g := by
  simp only [E, Finset.sum_add_distrib, add_div]

theorem E_smul (c : ℝ) (f : (ι → Bool) → ℝ) : E (fun x => c * f x) = c * E f := by
  simp only [E, ← Finset.mul_sum, mul_div_assoc]

theorem card_cube : Fintype.card (ι → Bool) = 2 ^ Fintype.card ι := by
  rw [Fintype.card_fun, Fintype.card_bool]

theorem E_const (c : ℝ) : E (fun _ : ι → Bool => c) = c := by
  rw [E, Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul]
  push_cast
  exact mul_div_cancel_left₀ c (pow_ne_zero _ two_ne_zero)

theorem E_mono {f g : (ι → Bool) → ℝ} (h : ∀ x, f x ≤ g x) : E f ≤ E g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

theorem E_sum {α : Type*} (s : Finset α) (F : α → (ι → Bool) → ℝ) :
    E (fun x => ∑ a ∈ s, F a x) = ∑ a ∈ s, E (F a) := by
  unfold E
  rw [Finset.sum_comm, Finset.sum_div]

theorem E_sub (f g : (ι → Bool) → ℝ) : E (fun x => f x - g x) = E f - E g := by
  simp only [E, Finset.sum_sub_distrib, sub_div]

theorem E_neg (f : (ι → Bool) → ℝ) : E (fun x => -f x) = -E f := by
  simp only [E, Finset.sum_neg_distrib, neg_div]

end Cube

namespace HC

section Split

variable {α : Type u}

def ocons (c : Bool) (x : α → Bool) : Option α → Bool := fun o => Option.elim o c x

@[simp] lemma ocons_none (c : Bool) (x : α → Bool) : ocons c x none = c := rfl

@[simp] lemma ocons_some (c : Bool) (x : α → Bool) (i : α) : ocons c x (some i) = x i := rfl

def optCube : (Option α → Bool) ≃ Bool × (α → Bool) where
  toFun y := (y none, fun i => y (some i))
  invFun p := ocons p.1 p.2
  left_inv y := by funext o; cases o <;> rfl
  right_inv _ := rfl

variable [Fintype α] [DecidableEq α]

lemma sum_cube_option (F : (Option α → Bool) → ℝ) :
    ∑ y, F y = ∑ x, F (ocons true x) + ∑ x, F (ocons false x) := by
  rw [← Equiv.sum_comp (optCube (α := α)).symm F, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

lemma E_option (F : (Option α → Bool) → ℝ) :
    E F = (E (fun x => F (ocons true x)) + E (fun x => F (ocons false x))) / 2 := by
  unfold E
  rw [sum_cube_option, Fintype.card_option, pow_succ]
  field_simp

variable {β : Type v} [Fintype β] [DecidableEq β]

lemma E_comp_equiv (e : α ≃ β) (g : (β → Bool) → ℝ) :
    E (fun x : α → Bool => g (x ∘ e.symm)) = E g := by
  unfold E
  rw [Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool)) _ _ (fun x => rfl)

lemma E_of_isEmpty [IsEmpty α] (g : (α → Bool) → ℝ) (x : α → Bool) : E g = g x := by
  unfold E
  rw [Fintype.card_eq_zero, pow_zero, div_one, Fintype.sum_unique]
  congr 1
  exact Subsingleton.elim _ _

end Split

theorem cube_induction {P : ∀ (α : Type u) [Fintype α] [DecidableEq α], Prop}
    (of_equiv : ∀ (α β : Type u) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β],
      α ≃ β → P α → P β)
    (h_empty : ∀ (α : Type u) [Fintype α] [DecidableEq α] [IsEmpty α], P α)
    (h_option : ∀ (α : Type u) [Fintype α] [DecidableEq α], P α → P (Option α))
    (α : Type u) [Fintype α] [DecidableEq α] : P α := by
  have key : ∀ (γ : Type u) [Finite γ], ∀ [Fintype γ] [DecidableEq γ], P γ := by
    intro γ _
    refine Finite.induction_empty_option
      (P := fun γ => ∀ [Fintype γ] [DecidableEq γ], P γ) ?_ ?_ ?_ γ
    · intro α β e hα _ _
      let _ : Fintype α := Fintype.ofEquiv β e.symm
      let _ : DecidableEq α := Classical.decEq α
      exact of_equiv α β e hα
    · intro _ _
      exact h_empty PEmpty
    · intro α _ hα _ _
      let _ : DecidableEq α := Classical.decEq α
      convert h_option α hα
  exact key α

section Ineq

variable {α : Type u} [Fintype α] [DecidableEq α]

lemma E_nonneg_of {f : (α → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ E f := by
  have := E_mono (f := fun _ => (0 : ℝ)) (g := f) hf
  rwa [E_const] at this

lemma E_half_add (f g : (α → Bool) → ℝ) : (E f + E g) / 2 = E (fun x => (f x + g x) / 2) := by
  have h1 := E_smul (1 / 2) (fun x => f x + g x)
  rw [E_add] at h1
  rw [show (fun x => (f x + g x) / 2) = (fun x => 1 / 2 * (f x + g x)) from
    funext fun x => by ring, h1]
  ring

end Ineq

section Rad

variable {α : Type u} [Fintype α]

lemma radSum_ocons (b : Option α → ℝ) (c : Bool) (x : α → Bool) :
    radSum b (ocons c x) = radSum (fun i => b (some i)) x + b none * sgn c := by
  simp only [radSum, Fintype.sum_option, ocons_none, ocons_some]
  ring

variable {β : Type*} [Fintype β]

lemma radSum_comp_equiv (e : α ≃ β) (b : β → ℝ) (x : α → Bool) :
    radSum (b ∘ e) x = radSum b (x ∘ e.symm) := by
  unfold radSum
  rw [← Equiv.sum_comp e (fun j => b j * sgn ((x ∘ e.symm) j))]
  simp

end Rad

end HC


/-! ## Part 1: Rational Constant `a₀ = √(2/π) < 399/500 = κ` -/

/-- `a₀ = √(2 / π)`. -/
noncomputable def a0 : ℝ := Real.sqrt (2 / Real.pi)

/-- `κ = 399 / 500`. -/
noncomputable def kappa : ℝ := 399 / 500

lemma a0_pos : 0 < a0 := Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos)

/-- `a₀ = √(2/π) < 399/500 = κ` (since `π > 3.1415` implies `κ² π > 2`). -/
theorem a0_lt_kappa : a0 < kappa := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  unfold a0 kappa
  rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ Real.pi_pos]
  nlinarith

lemma a0_le_kappa : a0 ≤ kappa := a0_lt_kappa.le

lemma a0_mul_sqrt_pi_div_two : a0 * Real.sqrt (Real.pi / 2) = 1 := by
  unfold a0
  rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / Real.pi),
    show (2 / Real.pi) * (Real.pi / 2) = 1 by field_simp [Real.pi_ne_zero], Real.sqrt_one]

/-! ## Part 2: Stein Integral Family `steinI k x` and Stein's `C²` Equation -/

/-- `steinI k x = ∫_0^∞ t^k exp(-x t - t² / 2) dt`. -/
noncomputable def steinI (k : ℕ) (x : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), t ^ k * Real.exp (-x * t - t ^ 2 / 2)

/-- Dominating bound: for `t ≥ 0` and `x ≥ -1/4`,
`t^k exp(-x t - t²/2) ≤ (4^k k! exp 1) exp(-t/2)`. -/
lemma steinI_dom_bound (k : ℕ) {x t : ℝ} (hx : -(1 / 4 : ℝ) ≤ x) (ht : 0 ≤ t) :
    t ^ k * Real.exp (-x * t - t ^ 2 / 2) ≤
      (4 ^ k * (Nat.factorial k : ℝ) * Real.exp 1) * Real.exp (-(1 / 2 : ℝ) * t) := by
  have hpow : (t / 4) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (t / 4) :=
    Real.pow_div_factorial_le_exp (t / 4) (by linarith) k
  have htk : t ^ k ≤ 4 ^ k * (Nat.factorial k : ℝ) * Real.exp (t / 4) := by
    have h1 : (t / 4) ^ k ≤ Real.exp (t / 4) * (Nat.factorial k : ℝ) :=
      (div_le_iff₀ (Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos k))).mp hpow
    rw [div_pow] at h1
    have h2 : t ^ k ≤ Real.exp (t / 4) * (Nat.factorial k : ℝ) * 4 ^ k :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < 4 ^ k)).mp h1
    linarith
  have hexp_le : Real.exp (t / 4) * Real.exp (-x * t - t ^ 2 / 2) ≤
      Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ (t - 1) ^ 2 / 2 := by positivity
    nlinarith
  calc t ^ k * Real.exp (-x * t - t ^ 2 / 2)
      ≤ (4 ^ k * (Nat.factorial k : ℝ) * Real.exp (t / 4)) * Real.exp (-x * t - t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right htk (Real.exp_nonneg _)
    _ = 4 ^ k * (Nat.factorial k : ℝ) * (Real.exp (t / 4) * Real.exp (-x * t - t ^ 2 / 2)) := by ring
    _ ≤ 4 ^ k * (Nat.factorial k : ℝ) * (Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * t)) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = (4 ^ k * (Nat.factorial k : ℝ) * Real.exp 1) * Real.exp (-(1 / 2 : ℝ) * t) := by ring

lemma integrableOn_steinI (k : ℕ) {x : ℝ} (hx : -(1 / 4 : ℝ) ≤ x) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-x * t - t ^ 2 / 2)) (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun t : ℝ => (4 ^ k * (Nat.factorial k : ℝ) * Real.exp 1) *
      Real.exp (-(1 / 2 : ℝ) * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul _
  refine hdom.mono' ?_ ?_
  · exact ((continuous_pow k).mul (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).sub ((continuous_pow 2).div_const 2)))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht0 k) (Real.exp_nonneg _))]
    exact steinI_dom_bound k hx ht0

lemma steinI_nonneg (k : ℕ) (x : ℝ) : 0 ≤ steinI k x :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht =>
    mul_nonneg (pow_nonneg (le_of_lt ht) k) (Real.exp_nonneg _)

/-- `steinI 0 0 = √(π / 2)`. -/
lemma steinI_zero_zero : steinI 0 0 = Real.sqrt (Real.pi / 2) := by
  unfold steinI
  have hrew : (fun t : ℝ => t ^ 0 * Real.exp (-(0 : ℝ) * t - t ^ 2 / 2)) =
      fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    funext t; simp [div_eq_mul_inv]; ring_nf
  rw [hrew, integral_gaussian_Ioi (1 / 2 : ℝ)]
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring,
    show Real.sqrt (2 * Real.pi) / 2 = Real.sqrt (Real.pi / 2) by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_div (by positivity)]
      congr 1; ring]

/-- Tendsto zero at `+∞` for `t^k exp(-x t - t²/2)` when `x ≥ -1/4`. -/
lemma tendsto_steinI_integrand (k : ℕ) {x : ℝ} (hx : -(1 / 4 : ℝ) ≤ x) :
    Filter.Tendsto (fun t : ℝ => t ^ k * Real.exp (-x * t - t ^ 2 / 2)) Filter.atTop (nhds 0) := by
  refine squeeze_zero' (Filter.eventually_atTop.mpr ⟨0, fun t ht =>
      mul_nonneg (pow_nonneg ht k) (Real.exp_nonneg _)⟩)
    (Filter.eventually_atTop.mpr ⟨0, fun t ht => steinI_dom_bound k hx ht⟩) ?_
  have h0 : Filter.Tendsto (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) Filter.tendsto_id)
  simpa using h0.const_mul (4 ^ k * (Nat.factorial k : ℝ) * Real.exp 1)

/-- IBP recurrence: `steinI 1 x = 1 - x * steinI 0 x` for `x ≥ -1/4`. -/
lemma steinI_one_eq {x : ℝ} (hx : -(1 / 4 : ℝ) ≤ x) :
    steinI 1 x = 1 - x * steinI 0 x := by
  let F : ℝ → ℝ := fun t => Real.exp (-x * t - t ^ 2 / 2)
  let F' : ℝ → ℝ := fun t => (-x * (t ^ 0 * Real.exp (-x * t - t ^ 2 / 2))) -
      (t ^ 1 * Real.exp (-x * t - t ^ 2 / 2))
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (F' t) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => -x * u - u ^ 2 / 2) (-x - t) t := by
      have ha : HasDerivAt (fun u : ℝ => -x * u) (-x) t := by
        simpa using (hasDerivAt_id' t).const_mul (-x)
      have hb : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
        refine (((hasDerivAt_pow 2 t).div_const 2)).congr_deriv ?_; ring
      exact ha.sub hb
    refine (h1.exp).congr_deriv ?_
    dsimp [F']; ring
  have hint : IntegrableOn F' (Set.Ioi 0) :=
    ((integrableOn_steinI 0 hx).const_mul (-x)).sub (integrableOn_steinI 1 hx)
  have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    simpa [F] using tendsto_steinI_integrand 0 hx
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (f := F) (f' := F') (a := 0) (m := 0)
    (hderiv 0 (Set.mem_Ici.mpr (le_refl 0))).continuousAt.continuousWithinAt
    (fun t ht => hderiv t (Set.mem_Ici.mpr (le_of_lt ht))) hint htend
  have hF0 : F 0 = 1 := by simp [F]
  rw [hF0, zero_sub] at hftc
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), F' t = -x * steinI 0 x - steinI 1 x := by
    dsimp [F', steinI]
    rw [integral_sub ((integrableOn_steinI 0 hx).const_mul (-x)) (integrableOn_steinI 1 hx),
      integral_const_mul]
  linarith

/-- IBP recurrence: `steinI (k + 2) x = (k + 1) * steinI k x - x * steinI (k + 1) x` for `x ≥ -1/4`. -/
lemma steinI_add_two_eq (k : ℕ) {x : ℝ} (hx : -(1 / 4 : ℝ) ≤ x) :
    steinI (k + 2) x = ((k + 1 : ℕ) : ℝ) * steinI k x - x * steinI (k + 1) x := by
  let F : ℝ → ℝ := fun t => t ^ (k + 1) * Real.exp (-x * t - t ^ 2 / 2)
  let F' : ℝ → ℝ := fun t =>
    (((k + 1 : ℕ) : ℝ) * (t ^ k * Real.exp (-x * t - t ^ 2 / 2)) -
      x * (t ^ (k + 1) * Real.exp (-x * t - t ^ 2 / 2))) -
    t ^ (k + 2) * Real.exp (-x * t - t ^ 2 / 2)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (F' t) t := by
    intro t _
    have hpow : HasDerivAt (fun u : ℝ => u ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * t ^ k) t := by
      simpa using hasDerivAt_pow (k + 1) t
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (-x * u - u ^ 2 / 2))
        (Real.exp (-x * t - t ^ 2 / 2) * (-x - t)) t := by
      have ha : HasDerivAt (fun u : ℝ => -x * u) (-x) t := by
        simpa using (hasDerivAt_id' t).const_mul (-x)
      have hb : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
        refine (((hasDerivAt_pow 2 t).div_const 2)).congr_deriv ?_; ring
      exact (ha.sub hb).exp
    refine (hpow.mul hexp).congr_deriv ?_
    dsimp [F']; rw [pow_succ _ (k + 1)]; ring
  have hint : IntegrableOn F' (Set.Ioi 0) :=
    (((integrableOn_steinI k hx).const_mul ((k + 1 : ℕ) : ℝ)).sub
      ((integrableOn_steinI (k + 1) hx).const_mul x)).sub (integrableOn_steinI (k + 2) hx)
  have htend : Filter.Tendsto F Filter.atTop (nhds 0) := tendsto_steinI_integrand (k + 1) hx
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (f := F) (f' := F') (a := 0) (m := 0)
    (hderiv 0 (Set.mem_Ici.mpr (le_refl 0))).continuousAt.continuousWithinAt
    (fun t ht => hderiv t (Set.mem_Ici.mpr (le_of_lt ht))) hint htend
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero] at hftc
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), F' t =
      ((k + 1 : ℕ) : ℝ) * steinI k x - x * steinI (k + 1) x - steinI (k + 2) x := by
    have h1 : IntegrableOn (fun t : ℝ => ((k + 1 : ℕ) : ℝ) * (t ^ k * Real.exp (-x * t - t ^ 2 / 2))) (Set.Ioi 0) :=
      (integrableOn_steinI k hx).const_mul _
    have h2 : IntegrableOn (fun t : ℝ => x * (t ^ (k + 1) * Real.exp (-x * t - t ^ 2 / 2))) (Set.Ioi 0) :=
      (integrableOn_steinI (k + 1) hx).const_mul _
    have h12 : IntegrableOn (fun t : ℝ => ((k + 1 : ℕ) : ℝ) * (t ^ k * Real.exp (-x * t - t ^ 2 / 2)) -
        x * (t ^ (k + 1) * Real.exp (-x * t - t ^ 2 / 2))) (Set.Ioi 0) := h1.sub h2
    dsimp [F', steinI]
    rw [integral_sub h12 (integrableOn_steinI (k + 2) hx), integral_sub h1 h2,
      integral_const_mul, integral_const_mul]
  linarith

lemma steinI_one_zero : steinI 1 0 = 1 := by
  have := steinI_one_eq (x := 0) (by norm_num); linarith

lemma steinI_two_zero : steinI 2 0 = Real.sqrt (Real.pi / 2) := by
  have h := steinI_add_two_eq 0 (x := 0) (by norm_num)
  rw [steinI_zero_zero] at h
  simp only [zero_add, Nat.cast_one, one_mul, zero_mul, sub_zero] at h
  exact h

/-- Differentiation under the integral sign: `(steinI k)'(x) = -steinI (k + 1) x` for `x > -1/8`. -/
lemma hasDerivAt_steinI (k : ℕ) {x : ℝ} (hx : -(1 / 8 : ℝ) < x) :
    HasDerivAt (steinI k) (-steinI (k + 1) x) x := by
  let F : ℝ → ℝ → ℝ := fun y t => t ^ k * Real.exp (-y * t - t ^ 2 / 2)
  let F' : ℝ → ℝ → ℝ := fun y t => -(t ^ (k + 1) * Real.exp (-y * t - t ^ 2 / 2))
  let bound : ℝ → ℝ := fun t => (4 ^ (k + 1) * (Nat.factorial (k + 1) : ℝ) * Real.exp 1) *
      Real.exp (-(1 / 2 : ℝ) * t)
  have hε : (0 : ℝ) < 1 / 8 := by norm_num
  have hball_ge : ∀ y ∈ Metric.ball x (1 / 8), -(1 / 4 : ℝ) ≤ y := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    linarith
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (F := F) (F' := F') (x₀ := x) (s := Metric.ball x (1 / 8)) (bound := bound)
    (Metric.ball_mem_nhds x hε)
    (Filter.Eventually.of_forall fun y =>
      ((continuous_pow k).mul (Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).sub ((continuous_pow 2).div_const 2)))).aestronglyMeasurable)
    (integrableOn_steinI k (by linarith))
    (((continuous_pow (k + 1)).mul (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).sub ((continuous_pow 2).div_const 2)))).neg.aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y hy
      have ht0 : 0 ≤ t := le_of_lt ht
      dsimp [F', bound]
      rw [abs_neg, abs_of_nonneg (mul_nonneg (pow_nonneg ht0 (k + 1)) (Real.exp_nonneg _))]
      exact steinI_dom_bound (k + 1) (hball_ge y hy) ht0)
    ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul _)
    (Filter.Eventually.of_forall fun t y _ => by
      dsimp [F, F']
      have hlin : HasDerivAt (fun u : ℝ => -u * t - t ^ 2 / 2) (-t) y := by
        refine (((hasDerivAt_id' y).neg.mul_const t).sub_const (t ^ 2 / 2)).congr_deriv ?_; ring
      refine ((hlin.exp).const_mul (t ^ k)).congr_deriv ?_
      rw [pow_succ]; ring)
  have heq : ∫ t in Set.Ioi (0 : ℝ), F' x t = -steinI (k + 1) x := by
    dsimp [F', steinI]; exact integral_neg _
  rw [heq] at h
  exact h.2

/-- Stein solution `s(x)` (odd on `ℝ`), `s'(x)`, `g(x) = s'(x) - |x|` (even, `C²`), `g'(x)`, `g''(x)`. -/
noncomputable def steinS (x : ℝ) : ℝ :=
  if 0 ≤ x then a0 * steinI 0 x - 1 else -(a0 * steinI 0 (-x) - 1)

noncomputable def steinS' (x : ℝ) : ℝ := -a0 * steinI 1 |x|

noncomputable def steinG (x : ℝ) : ℝ := -a0 * steinI 1 |x| - |x|

noncomputable def steinG' (x : ℝ) : ℝ :=
  if 0 ≤ x then a0 * steinI 2 x - 1 else -(a0 * steinI 2 (-x) - 1)

noncomputable def steinG'' (x : ℝ) : ℝ := -a0 * steinI 3 |x|

lemma steinS_zero : steinS 0 = 0 := by
  simp only [steinS, le_refl, ↓reduceIte, steinI_zero_zero, a0_mul_sqrt_pi_div_two, sub_self]

lemma steinG'_zero : steinG' 0 = 0 := by
  simp only [steinG', le_refl, ↓reduceIte, steinI_two_zero, a0_mul_sqrt_pi_div_two, sub_self]

lemma steinS_neg (x : ℝ) : steinS (-x) = -steinS x := by
  unfold steinS
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [if_pos (by linarith), if_neg (by linarith), neg_neg]
  · simp only [neg_zero, le_refl, ↓reduceIte, steinI_zero_zero, a0_mul_sqrt_pi_div_two, sub_self, neg_zero]
  · rw [if_neg (by linarith), if_pos hx.le, neg_neg]

lemma steinG_neg (x : ℝ) : steinG (-x) = steinG x := by simp [steinG]

lemma steinS'_eq (x : ℝ) : steinS' x = |x| + steinG x := by unfold steinS' steinG; ring

/-- Stein's equation everywhere on `ℝ`: `s'(x) - x s(x) = |x| - a₀`. -/
theorem stein_eq (x : ℝ) : steinS' x - x * steinS x = |x| - a0 := by
  unfold steinS' steinS
  split_ifs with hx
  · rw [abs_of_nonneg hx, steinI_one_eq (by linarith)]; ring
  · push Not at hx
    rw [abs_of_neg hx, steinI_one_eq (by linarith)]; ring

/-- Helper: glue left and right derivatives at `0`. -/
lemma hasDerivAt_zero_of_Iic_Ici {f : ℝ → ℝ} {d : ℝ}
    (hL : HasDerivWithinAt f d (Set.Iic 0) 0) (hR : HasDerivWithinAt f d (Set.Ici 0) 0) :
    HasDerivAt f d 0 := by
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
  exact hL.union hR

theorem hasDerivAt_steinS (x : ℝ) : HasDerivAt steinS (steinS' x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : steinS =ᶠ[nhds x] fun y => -(a0 * steinI 0 (-y) - 1) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp [steinS, not_le.mpr (Set.mem_Iio.mp hy)]
    have hd : HasDerivAt (fun y => -(a0 * steinI 0 (-y) - 1)) (-a0 * steinI 1 (-x)) x := by
      have h1 : HasDerivAt (fun y => steinI 0 (-y)) (-steinI 1 (-x) * (-1)) x :=
        (hasDerivAt_steinI 0 (by linarith)).comp x (hasDerivAt_neg x)
      refine (((h1.const_mul a0).sub_const 1).neg).congr_deriv ?_; ring
    rw [steinS', abs_of_neg hx]
    exact hd.congr_of_eventuallyEq hev
  · refine hasDerivAt_zero_of_Iic_Ici ?_ ?_
    · have hev : Set.EqOn steinS (fun y => -(a0 * steinI 0 (-y) - 1)) (Set.Iic 0) := by
        intro y hy
        rcases eq_or_lt_of_le (Set.mem_Iic.mp hy) with rfl | hlt
        · dsimp only; rw [steinS_zero, neg_zero, steinI_zero_zero, a0_mul_sqrt_pi_div_two]; ring
        · simp [steinS, not_le.mpr hlt]
      have hd : HasDerivAt (fun y => -(a0 * steinI 0 (-y) - 1)) (-a0 * steinI 1 0) 0 := by
        have h1 : HasDerivAt (fun y => steinI 0 (-y)) (-steinI 1 (-0) * (-1)) 0 :=
          (hasDerivAt_steinI 0 (by norm_num)).comp 0 (hasDerivAt_neg 0)
        rw [neg_zero] at h1
        refine (((h1.const_mul a0).sub_const 1).neg).congr_deriv ?_; ring
      rw [steinS', abs_zero]
      exact hd.hasDerivWithinAt.congr hev (hev (Set.mem_Iic.mpr (le_refl 0)))
    · have hev : Set.EqOn steinS (fun y => a0 * steinI 0 y - 1) (Set.Ici 0) :=
        fun y hy => by simp [steinS, Set.mem_Ici.mp hy]
      have hd : HasDerivAt (fun y => a0 * steinI 0 y - 1) (-a0 * steinI 1 0) 0 := by
        refine (((hasDerivAt_steinI 0 (by norm_num)).const_mul a0).sub_const 1).congr_deriv ?_; ring
      rw [steinS', abs_zero]
      exact hd.hasDerivWithinAt.congr hev (hev (Set.mem_Ici.mpr (le_refl 0)))
  · have hev : steinS =ᶠ[nhds x] fun y => a0 * steinI 0 y - 1 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp [steinS, le_of_lt (Set.mem_Ioi.mp hy)]
    have hd : HasDerivAt (fun y => a0 * steinI 0 y - 1) (-a0 * steinI 1 x) x := by
      refine (((hasDerivAt_steinI 0 (by linarith)).const_mul a0).sub_const 1).congr_deriv ?_; ring
    rw [steinS', abs_of_pos hx]
    exact hd.congr_of_eventuallyEq hev

theorem hasDerivAt_steinG (x : ℝ) : HasDerivAt steinG (steinG' x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : steinG =ᶠ[nhds x] fun y => -a0 * steinI 1 (-y) + y := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp only [steinG, abs_of_neg (Set.mem_Iio.mp hy)]; ring
    have hd : HasDerivAt (fun y => -a0 * steinI 1 (-y) + y) (-(a0 * steinI 2 (-x) - 1)) x := by
      have h1 : HasDerivAt (fun y => steinI 1 (-y)) (-steinI 2 (-x) * (-1)) x :=
        (hasDerivAt_steinI 1 (by linarith)).comp x (hasDerivAt_neg x)
      refine ((h1.const_mul (-a0)).add (hasDerivAt_id' x)).congr_deriv ?_; ring
    rw [steinG', if_neg (not_le.mpr hx)]
    exact hd.congr_of_eventuallyEq hev
  · refine hasDerivAt_zero_of_Iic_Ici ?_ ?_
    · have hev : Set.EqOn steinG (fun y => -a0 * steinI 1 (-y) + y) (Set.Iic 0) :=
        fun y hy => by simp only [steinG, abs_of_nonpos (Set.mem_Iic.mp hy)]; ring
      have hd : HasDerivAt (fun y => -a0 * steinI 1 (-y) + y) 0 0 := by
        have h1 : HasDerivAt (fun y => steinI 1 (-y)) (-steinI 2 (-0) * (-1)) 0 :=
          (hasDerivAt_steinI 1 (by norm_num)).comp 0 (hasDerivAt_neg 0)
        rw [neg_zero] at h1
        refine ((h1.const_mul (-a0)).add (hasDerivAt_id' 0)).congr_deriv ?_
        rw [steinI_two_zero]; linarith [a0_mul_sqrt_pi_div_two]
      rw [steinG'_zero]
      exact hd.hasDerivWithinAt.congr hev (hev (Set.mem_Iic.mpr (le_refl 0)))
    · have hev : Set.EqOn steinG (fun y => -a0 * steinI 1 y - y) (Set.Ici 0) :=
        fun y hy => by simp only [steinG, abs_of_nonneg (Set.mem_Ici.mp hy)]
      have hd : HasDerivAt (fun y => -a0 * steinI 1 y - y) 0 0 := by
        refine (((hasDerivAt_steinI 1 (by norm_num)).const_mul (-a0)).sub (hasDerivAt_id' 0)).congr_deriv ?_
        rw [steinI_two_zero]; linarith [a0_mul_sqrt_pi_div_two]
      rw [steinG'_zero]
      exact hd.hasDerivWithinAt.congr hev (hev (Set.mem_Ici.mpr (le_refl 0)))
  · have hev : steinG =ᶠ[nhds x] fun y => -a0 * steinI 1 y - y := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp only [steinG, abs_of_pos (Set.mem_Ioi.mp hy)]
    have hd : HasDerivAt (fun y => -a0 * steinI 1 y - y) (a0 * steinI 2 x - 1) x := by
      refine (((hasDerivAt_steinI 1 (by linarith)).const_mul (-a0)).sub (hasDerivAt_id' x)).congr_deriv ?_; ring
    rw [steinG', if_pos hx.le]
    exact hd.congr_of_eventuallyEq hev

theorem hasDerivAt_steinG' (x : ℝ) : HasDerivAt steinG' (steinG'' x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : steinG' =ᶠ[nhds x] fun y => -(a0 * steinI 2 (-y) - 1) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp [steinG', not_le.mpr (Set.mem_Iio.mp hy)]
    have hd : HasDerivAt (fun y => -(a0 * steinI 2 (-y) - 1)) (-a0 * steinI 3 (-x)) x := by
      have h1 : HasDerivAt (fun y => steinI 2 (-y)) (-steinI 3 (-x) * (-1)) x :=
        (hasDerivAt_steinI 2 (by linarith)).comp x (hasDerivAt_neg x)
      refine (((h1.const_mul a0).sub_const 1).neg).congr_deriv ?_; ring
    rw [steinG'', abs_of_neg hx]
    exact hd.congr_of_eventuallyEq hev
  · refine hasDerivAt_zero_of_Iic_Ici ?_ ?_
    · have hev : Set.EqOn steinG' (fun y => -(a0 * steinI 2 (-y) - 1)) (Set.Iic 0) := by
        intro y hy
        rcases eq_or_lt_of_le (Set.mem_Iic.mp hy) with rfl | hlt
        · dsimp only; rw [steinG'_zero, neg_zero, steinI_two_zero, a0_mul_sqrt_pi_div_two]; ring
        · simp [steinG', not_le.mpr hlt]
      have hd : HasDerivAt (fun y => -(a0 * steinI 2 (-y) - 1)) (-a0 * steinI 3 0) 0 := by
        have h1 : HasDerivAt (fun y => steinI 2 (-y)) (-steinI 3 (-0) * (-1)) 0 :=
          (hasDerivAt_steinI 2 (by norm_num)).comp 0 (hasDerivAt_neg 0)
        rw [neg_zero] at h1
        refine (((h1.const_mul a0).sub_const 1).neg).congr_deriv ?_; ring
      rw [steinG'', abs_zero]
      exact hd.hasDerivWithinAt.congr hev (hev (Set.mem_Iic.mpr (le_refl 0)))
    · have hev : Set.EqOn steinG' (fun y => a0 * steinI 2 y - 1) (Set.Ici 0) :=
        fun y hy => by simp [steinG', Set.mem_Ici.mp hy]
      have hd : HasDerivAt (fun y => a0 * steinI 2 y - 1) (-a0 * steinI 3 0) 0 := by
        refine (((hasDerivAt_steinI 2 (by norm_num)).const_mul a0).sub_const 1).congr_deriv ?_; ring
      rw [steinG'', abs_zero]
      exact hd.hasDerivWithinAt.congr hev (hev (Set.mem_Ici.mpr (le_refl 0)))
  · have hev : steinG' =ᶠ[nhds x] fun y => a0 * steinI 2 y - 1 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp [steinG', le_of_lt (Set.mem_Ioi.mp hy)]
    have hd : HasDerivAt (fun y => a0 * steinI 2 y - 1) (-a0 * steinI 3 x) x := by
      refine (((hasDerivAt_steinI 2 (by linarith)).const_mul a0).sub_const 1).congr_deriv ?_; ring
    rw [steinG'', abs_of_pos hx]
    exact hd.congr_of_eventuallyEq hev
/-! ## Part 1: Elementary Trigonometric & Exponential Bounds -/

/-- `sin t ≥ t - t³ / 6` for all `t ≥ 0`. -/
lemma sin_ge_sub_cube {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 6 ≤ Real.sin t := by
  -- Step 1: `t - sin t ≥ 0` on `[0, ∞)` (derivative `1 - cos u ≥ 0`).
  have h1 : ∀ u ≥ 0, Real.sin u ≤ u := fun u hu => Real.sin_le hu
  -- Step 2: `cos u ≥ 1 - u² / 2` on `[0, ∞)` (derivative `-sin u + u ≥ 0`).
  have h2 : ∀ u ≥ 0, 1 - u ^ 2 / 2 ≤ Real.cos u := by
    intro u hu
    let f : ℝ → ℝ := fun x => Real.cos x - (1 - x ^ 2 / 2)
    have hf_deriv : ∀ x : ℝ, HasDerivAt f (x - Real.sin x) x := fun x => by
      have ha : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2) (-x) x := by
        refine (((hasDerivAt_pow 2 x).div_const 2).const_sub 1).congr_deriv ?_; ring
      refine ((Real.hasDerivAt_cos x).sub ha).congr_deriv ?_; ring
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (continuous_iff_continuousAt.mpr fun x => (hf_deriv x).continuousAt).continuousOn
        (fun x _ => (hf_deriv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hf_deriv x).deriv]
          have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
          linarith [h1 x hx0])
    have hle := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hu) hu
    dsimp [f] at hle; norm_num at hle; linarith
  -- Step 3: `sin u - (u - u³ / 6) ≥ 0` on `[0, ∞)` (derivative `cos u - (1 - u² / 2) ≥ 0`).
  let g : ℝ → ℝ := fun x => Real.sin x - (x - x ^ 3 / 6)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (Real.cos x - (1 - x ^ 2 / 2)) x := fun x => by
    have ha : HasDerivAt (fun y : ℝ => y - y ^ 3 / 6) (1 - x ^ 2 / 2) x := by
      refine ((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).congr_deriv ?_; ring
    exact (Real.hasDerivAt_sin x).sub ha
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun x => (hg_deriv x).continuousAt).continuousOn
      (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hg_deriv x).deriv]
        have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
        linarith [h2 x hx0])
  have hle := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr ht) ht
  dsimp [g] at hle; norm_num at hle; linarith

/-- `cos θ ≤ exp(-θ² / 2)` for all `θ ∈ [0, π / 2]`. -/
lemma cos_le_exp_neg_half_sq {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    Real.cos θ ≤ Real.exp (-(θ ^ 2 / 2)) := by
  -- First show `x * cos x ≤ sin x` on `[0, π / 2]` (derivative `-x * sin x ≤ 0`).
  have haux : ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 2), x * Real.cos x - Real.sin x ≤ 0 := by
    intro x hx
    let ψ : ℝ → ℝ := fun u => u * Real.cos u - Real.sin u
    have hψ : ∀ u : ℝ, HasDerivAt ψ (-u * Real.sin u) u := fun u => by
      refine (((hasDerivAt_id' u).mul (Real.hasDerivAt_cos u)).sub (Real.hasDerivAt_sin u)).congr_deriv ?_
      ring
    have hanti : AntitoneOn ψ (Set.Icc 0 (Real.pi / 2)) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
        (continuous_iff_continuousAt.mpr fun u => (hψ u).continuousAt).continuousOn
        (fun u _ => (hψ u).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [(hψ u).deriv]
          rw [interior_Icc] at hu
          have hsin : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu.1.le (by linarith [hu.2, Real.pi_pos])
          nlinarith [hu.1])
    have hle := hanti ⟨le_refl 0, by linarith [Real.pi_pos]⟩ hx hx.1
    dsimp [ψ] at hle; norm_num at hle; linarith
  -- Now `φ(u) = exp(u² / 2) * cos u` has derivative `exp(u² / 2) * (u * cos u - sin u) ≤ 0`.
  let φ : ℝ → ℝ := fun u => Real.exp (u ^ 2 / 2) * Real.cos u
  have hφ : ∀ u : ℝ, HasDerivAt φ (Real.exp (u ^ 2 / 2) * (u * Real.cos u - Real.sin u)) u := fun u => by
    have he : HasDerivAt (fun x : ℝ => Real.exp (x ^ 2 / 2)) (Real.exp (u ^ 2 / 2) * u) u := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u := by
        refine ((hasDerivAt_pow 2 u).div_const 2).congr_deriv ?_; ring
      exact hsq.exp
    refine (he.mul (Real.hasDerivAt_cos u)).congr_deriv ?_; ring
  have hanti : AntitoneOn φ (Set.Icc 0 (Real.pi / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
      (continuous_iff_continuousAt.mpr fun u => (hφ u).continuousAt).continuousOn
      (fun u _ => (hφ u).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [(hφ u).deriv]
        rw [interior_Icc] at hu
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (haux u ⟨hu.1.le, hu.2.le⟩))
  have hle := hanti ⟨le_refl 0, by linarith [Real.pi_pos]⟩ ⟨h0, h1⟩ h0
  dsimp [φ] at hle
  norm_num at hle
  have hpos : 0 < Real.exp (θ ^ 2 / 2) := Real.exp_pos _
  rw [Real.exp_neg, ← one_div, le_div_iff₀ hpos]
  linarith

/-- Reflection comparison for `cos`: for `v ∈ [0, 1]` and `t ∈ [0, π / 2]`,
`|cos (v * (π - t))| ≤ cos (v * t)`. -/
lemma abs_cos_pi_sub_le {v t : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi / 2) :
    |Real.cos (v * (Real.pi - t))| ≤ Real.cos (v * t) := by
  have hvt0 : 0 ≤ v * t := mul_nonneg hv0 ht0
  have hvt1 : v * t ≤ Real.pi / 2 := by nlinarith
  have h1 : v * t ≤ v * (Real.pi - t) := by nlinarith
  have h2 : v * (Real.pi - t) ≤ Real.pi - v * t := by nlinarith [Real.pi_pos]
  have hpi : Real.pi - v * t ≤ Real.pi := by linarith
  have hupper : Real.cos (v * (Real.pi - t)) ≤ Real.cos (v * t) :=
    Real.strictAntiOn_cos.antitoneOn ⟨hvt0, by linarith⟩ ⟨le_trans hvt0 h1, le_trans h2 hpi⟩ h1
  have hlower : -Real.cos (v * t) ≤ Real.cos (v * (Real.pi - t)) := by
    rw [← Real.cos_pi_sub]
    exact Real.strictAntiOn_cos.antitoneOn ⟨le_trans hvt0 h1, le_trans h2 hpi⟩ ⟨by linarith, hpi⟩ h2
  exact abs_le.mpr ⟨hlower, hupper⟩

/-! ## Part 2: Peano Identities for `|·|` and `steinG` -/

/-- Exact Peano identity for `|·|`: for `a > 0` and any `w ∈ ℝ`,
`(|w + a| + |w - a|) / 2 - (1 / (2 a)) * ∫_{-a}^a |w + z| dz = (a / 2) * max 0 (1 - w² / a²)`. -/
lemma abs_peano_identity {a : ℝ} (ha : 0 < a) (w : ℝ) :
    (|w + a| + |w - a|) / 2 - (1 / (2 * a)) * ∫ z in (-a)..a, |w + z| =
      (a / 2) * max 0 (1 - w ^ 2 / a ^ 2) := by
  have hlin : ∀ u v : ℝ, ∫ z in u..v, (w + z) = w * (v - u) + (v ^ 2 - u ^ 2) / 2 := fun u v => by
    have hid : IntervalIntegrable (fun z : ℝ => z) volume u v := continuous_id.intervalIntegrable u v
    rw [intervalIntegral.integral_add intervalIntegrable_const hid,
      intervalIntegral.integral_const, smul_eq_mul, integral_id]
    ring
  have hneg : ∀ u v : ℝ, ∫ z in u..v, -(w + z) = -(w * (v - u) + (v ^ 2 - u ^ 2) / 2) := fun u v => by
    rw [intervalIntegral.integral_neg, hlin]
  rcases le_or_gt a w with haw | hwa
  · -- Case `w ≥ a`: `w + z ≥ 0` on `[-a, a]`.
    have hint : ∫ z in (-a)..a, |w + z| = 2 * a * w := by
      have hcongr : ∫ z in (-a)..a, |w + z| = ∫ z in (-a)..a, (w + z) := by
        apply intervalIntegral.integral_congr
        intro z hz
        rw [Set.uIcc_of_le (by linarith)] at hz
        exact abs_of_nonneg (by linarith [hz.1])
      rw [hcongr, hlin]; ring
    have hmax : max (0 : ℝ) (1 - w ^ 2 / a ^ 2) = 0 := by
      apply max_eq_left
      rw [sub_nonpos, one_le_div (sq_pos_of_pos ha)]
      nlinarith
    rw [hint, hmax, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    field_simp [ha.ne']; ring
  · rcases le_or_gt w (-a) with hwna | hawn
    · -- Case `w ≤ -a`: `w + z ≤ 0` on `[-a, a]`.
      have hint : ∫ z in (-a)..a, |w + z| = -2 * a * w := by
        have hcongr : ∫ z in (-a)..a, |w + z| = ∫ z in (-a)..a, -(w + z) := by
          apply intervalIntegral.integral_congr
          intro z hz
          rw [Set.uIcc_of_le (by linarith)] at hz
          exact abs_of_nonpos (by linarith [hz.2])
        rw [hcongr, hneg]; ring
      have hmax : max (0 : ℝ) (1 - w ^ 2 / a ^ 2) = 0 := by
        apply max_eq_left
        rw [sub_nonpos, one_le_div (sq_pos_of_pos ha)]
        nlinarith
      rw [hint, hmax, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      field_simp [ha.ne']; ring
    · -- Case `-a < w < a`: split at `z = -w ∈ (-a, a)`.
      have hcont : Continuous (fun z : ℝ => |w + z|) :=
        continuous_abs.comp (continuous_const.add continuous_id)
      have hsplit : ∫ z in (-a)..a, |w + z| =
          (∫ z in (-a)..(-w), |w + z|) + ∫ z in (-w)..a, |w + z| :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (-a) (-w)) (hcont.intervalIntegrable (-w) a)).symm
      have hL : ∫ z in (-a)..(-w), |w + z| = (a - w) ^ 2 / 2 := by
        have hcongr : ∫ z in (-a)..(-w), |w + z| = ∫ z in (-a)..(-w), -(w + z) := by
          apply intervalIntegral.integral_congr
          intro z hz
          rw [Set.uIcc_of_le (by linarith)] at hz
          exact abs_of_nonpos (by linarith [hz.2])
        rw [hcongr, hneg]; ring
      have hR : ∫ z in (-w)..a, |w + z| = (a + w) ^ 2 / 2 := by
        have hcongr : ∫ z in (-w)..a, |w + z| = ∫ z in (-w)..a, (w + z) := by
          apply intervalIntegral.integral_congr
          intro z hz
          rw [Set.uIcc_of_le (by linarith)] at hz
          exact abs_of_nonneg (by linarith [hz.1])
        rw [hcongr, hlin]; ring
      have hmax : max (0 : ℝ) (1 - w ^ 2 / a ^ 2) = 1 - w ^ 2 / a ^ 2 := by
        apply max_eq_right
        rw [sub_nonneg, div_le_one (sq_pos_of_pos ha)]
        nlinarith
      rw [hsplit, hL, hR, hmax, abs_of_pos (by linarith), abs_of_neg (by linarith)]
      field_simp [ha.ne']; ring

/-- Second-order Peano integral identity for `steinG`: for `a > 0` and any `w ∈ ℝ`,
`(steinG (w + a) + steinG (w - a)) / 2 - (1 / (2 a)) * ∫_{-a}^a steinG (w + z) dz
  = ∫_{-a}^a ((a² - z²) / (4 a)) * steinG'' (w + z) dz`. -/
lemma steinG_peano_identity {a : ℝ} (ha : 0 < a) (w : ℝ) :
    (steinG (w + a) + steinG (w - a)) / 2 - (1 / (2 * a)) * ∫ z in (-a)..a, steinG (w + z) =
      ∫ z in (-a)..a, ((a ^ 2 - z ^ 2) / (4 * a)) * steinG'' (w + z) := by
  have hcont_g : Continuous (fun z : ℝ => steinG (w + z)) :=
    (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_steinG x).continuousAt).comp
      (continuous_const.add continuous_id)
  have hcont_g' : Continuous (fun z : ℝ => steinG' (w + z)) :=
    (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_steinG' x).continuousAt).comp
      (continuous_const.add continuous_id)
  have hcont_g'' : Continuous (fun z : ℝ => steinG'' (w + z)) := by
    have hI3 : ContinuousOn (steinI 3) (Set.Ici 0) :=
      fun y hy => (hasDerivAt_steinI 3 (by linarith [Set.mem_Ici.mp hy])).continuousAt.continuousWithinAt
    have hcomp : Continuous (fun z : ℝ => steinI 3 |w + z|) :=
      hI3.comp_continuous (continuous_abs.comp (continuous_const.add continuous_id))
        (fun z => Set.mem_Ici.mpr (abs_nonneg _))
    exact continuous_const.mul hcomp
  -- IBP 1: `∫_{-a}^a (z / (2a)) * steinG'(w + z) dz`
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun z : ℝ => z / (2 * a)) (v := fun z : ℝ => steinG (w + z))
    (u' := fun _ : ℝ => 1 / (2 * a)) (v' := fun z : ℝ => steinG' (w + z))
    (a := -a) (b := a)
    (fun z _ => ((hasDerivAt_id' z).div_const (2 * a)).congr_deriv (by ring))
    (fun z _ => ((hasDerivAt_steinG (w + z)).comp z ((hasDerivAt_id' z).const_add w)).congr_deriv (by ring))
    intervalIntegrable_const (hcont_g'.intervalIntegrable (-a) a)
  -- IBP 2: `∫_{-a}^a ((a² - z²) / (4a)) * steinG''(w + z) dz`
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun z : ℝ => (a ^ 2 - z ^ 2) / (4 * a)) (v := fun z : ℝ => steinG' (w + z))
    (u' := fun z : ℝ => -z / (2 * a)) (v' := fun z : ℝ => steinG'' (w + z))
    (a := -a) (b := a)
    (fun z _ => by
      refine ((((hasDerivAt_pow 2 z).const_sub (a ^ 2)).div_const (4 * a))).congr_deriv ?_
      field_simp [ha.ne']; ring)
    (fun z _ => ((hasDerivAt_steinG' (w + z)).comp z ((hasDerivAt_id' z).const_add w)).congr_deriv (by ring))
    ((continuous_id.neg.div_const (2 * a)).intervalIntegrable (-a) a)
    (hcont_g''.intervalIntegrable (-a) a)
  have hbd2 : ((a ^ 2 - a ^ 2) / (4 * a)) * steinG' (w + a) -
      ((a ^ 2 - (-a) ^ 2) / (4 * a)) * steinG' (w + -a) = 0 := by ring
  rw [hbd2, zero_sub] at hibp2
  have hneg_int : ∫ x in (-a)..a, (-x / (2 * a)) * steinG' (w + x) =
      -(∫ x in (-a)..a, (x / (2 * a)) * steinG' (w + x)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun z _ => by ring
  rw [hneg_int, neg_neg] at hibp2
  have hbd1 : (a / (2 * a)) * steinG (w + a) - (-a / (2 * a)) * steinG (w + -a) =
      (steinG (w + a) + steinG (w - a)) / 2 := by
    rw [← sub_eq_add_neg]; field_simp [ha.ne']; ring
  rw [hbd1, intervalIntegral.integral_const_mul] at hibp1
  linarith

/-! ## Part 3: Fejér Kernel Majorization & Reflection Folding -/

/-- Fejér kernel `K_a(y) = (sin(a y) / (a y))²` (with `K_a(0) = 1`). -/
noncomputable def fejerK (a y : ℝ) : ℝ :=
  if a * y = 0 then 1 else (Real.sin (a * y) / (a * y)) ^ 2

lemma fejerK_nonneg (a y : ℝ) : 0 ≤ fejerK a y := by
  unfold fejerK; split_ifs <;> positivity

/-- Majorization: for `0 < |u| ≤ δ` and `a = π / (2 δ)`,
`max 0 (1 - y² / u²) ≤ fejerK a y`. -/
lemma max_zero_one_sub_le_fejerK {u δ : ℝ} (hu : 0 < |u|) (huδ : |u| ≤ δ) (y : ℝ) :
    max 0 (1 - y ^ 2 / u ^ 2) ≤ fejerK (Real.pi / (2 * δ)) y := by
  have hδ : 0 < δ := lt_of_lt_of_le hu huδ
  set a : ℝ := Real.pi / (2 * δ)
  have ha : 0 < a := div_pos Real.pi_pos (by positivity)
  rcases le_or_gt (1 - y ^ 2 / u ^ 2) 0 with hle | hpos
  · rw [max_eq_left hle]; exact fejerK_nonneg a y
  · rw [max_eq_right hpos.le]
    by_cases hy : y = 0
    · subst hy; unfold fejerK; simp
    · have hay_ne : a * y ≠ 0 := mul_ne_zero ha.ne' hy
      unfold fejerK; rw [if_neg hay_ne]
      set t : ℝ := a * |y|
      have ht_pos : 0 < t := mul_pos ha (abs_pos.mpr hy)
      have hsq_eq : (Real.sin (a * y) / (a * y)) ^ 2 = (Real.sin t / t) ^ 2 := by
        rcases lt_or_gt_of_ne hy with hyn | hyp
        · have h1 : t = -(a * y) := by dsimp [t]; rw [abs_of_neg hyn]; ring
          rw [h1, Real.sin_neg]; ring
        · have h1 : t = a * y := by dsimp [t]; rw [abs_of_pos hyp]
          rw [h1]
      rw [hsq_eq]
      -- Since `y² < u² ≤ δ²`, `t = (π/2) * (|y|/δ) < π/2 < √6`, so `1 - t²/6 > 0`.
      have hy_lt_δ : |y| < δ := by
        have h1 : y ^ 2 < u ^ 2 := by
          have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero (abs_ne_zero.mp hu.ne')
          exact (div_lt_one hu2).mp (by linarith)
        have h2 : |y| ^ 2 < δ ^ 2 := by
          rw [sq_abs]; nlinarith [sq_abs u, huδ, hu]
        nlinarith [abs_nonneg y]
      have ht_lt : t < Real.pi / 2 := by
        dsimp [t, a]
        calc Real.pi / (2 * δ) * |y| < Real.pi / (2 * δ) * δ := by gcongr
          _ = Real.pi / 2 := by field_simp [hδ.ne']
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have h1sub : 0 ≤ 1 - t ^ 2 / 6 := by nlinarith [Real.pi_pos]
      have hsin_div : 1 - t ^ 2 / 6 ≤ Real.sin t / t := by
        rw [le_div_iff₀ ht_pos]
        have := sin_ge_sub_cube ht_pos.le
        linarith
      have hsq_le : 1 - t ^ 2 / 3 ≤ (Real.sin t / t) ^ 2 := by
        have h1 : (1 - t ^ 2 / 6) ^ 2 ≤ (Real.sin t / t) ^ 2 :=
          sq_le_sq' (by linarith) hsin_div
        have h2 : 1 - t ^ 2 / 3 ≤ (1 - t ^ 2 / 6) ^ 2 := by nlinarith
        linarith
      have hpi2 : Real.pi ^ 2 < 12 := by nlinarith [Real.pi_pos]
      have ht2_le : t ^ 2 / 3 ≤ y ^ 2 / u ^ 2 := by
        have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero (abs_ne_zero.mp hu.ne')
        have hu2_le : u ^ 2 ≤ δ ^ 2 := by rw [← sq_abs u]; nlinarith [hu, huδ]
        have h1 : t ^ 2 / 3 = (Real.pi ^ 2 / 12) * (y ^ 2 / δ ^ 2) := by
          dsimp [t, a]; rw [mul_pow, sq_abs]; field_simp [hδ.ne']; ring
        rw [h1]
        have h2 : (Real.pi ^ 2 / 12) * (y ^ 2 / δ ^ 2) ≤ 1 * (y ^ 2 / δ ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h3 : y ^ 2 / δ ^ 2 ≤ y ^ 2 / u ^ 2 :=
          div_le_div_of_nonneg_left (sq_nonneg y) hu2 hu2_le
        linarith
      linarith

/-- Fourier representation of the Fejér kernel: for `a > 0` and `T = 2 a`,
`fejerK a y = (2 / T) * ∫ ξ in 0..T, (1 - ξ / T) * cos (ξ * y)`. -/
lemma fejerK_eq_integral {a : ℝ} (ha : 0 < a) (y : ℝ) :
    fejerK a y = (2 / (2 * a)) * ∫ ξ in (0 : ℝ)..(2 * a), (1 - ξ / (2 * a)) * Real.cos (ξ * y) := by
  set T : ℝ := 2 * a
  have hT : 0 < T := by positivity
  by_cases hy : y = 0
  · subst hy
    unfold fejerK
    simp only [mul_zero, ↓reduceIte, Real.cos_zero, mul_one]
    have hid : IntervalIntegrable (fun ξ : ℝ => ξ / T) volume 0 T := (continuous_id.div_const T).intervalIntegrable 0 T
    rw [intervalIntegral.integral_sub intervalIntegrable_const hid,
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_div, integral_id]
    field_simp [hT.ne']; ring
  · have hay : a * y ≠ 0 := mul_ne_zero ha.ne' hy
    unfold fejerK; rw [if_neg hay]
    -- IBP: `u(ξ) = 1 - ξ/T`, `v(ξ) = sin(ξ y) / y`
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun ξ : ℝ => 1 - ξ / T) (v := fun ξ : ℝ => Real.sin (ξ * y) / y)
      (u' := fun _ : ℝ => -(1 / T)) (v' := fun ξ : ℝ => Real.cos (ξ * y))
      (a := 0) (b := T)
      (fun ξ _ => by
        refine (((hasDerivAt_id' ξ).div_const T).const_sub 1).congr_deriv ?_; ring)
      (fun ξ _ => by
        have h1 := ((Real.hasDerivAt_sin (ξ * y)).comp ξ ((hasDerivAt_id' ξ).mul_const y)).congr_deriv
          (show Real.cos (ξ * y) * (1 * y) = Real.cos (ξ * y) * y by ring)
        refine (h1.div_const y).congr_deriv ?_; field_simp [hy])
      intervalIntegrable_const
      ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 T)
    have hbd : (1 - T / T) * (Real.sin (T * y) / y) - (1 - 0 / T) * (Real.sin (0 * y) / y) = 0 := by
      rw [div_self hT.ne']; simp
    rw [hbd, zero_sub] at hibp
    have hint_sin : ∫ ξ in (0 : ℝ)..T, Real.sin (ξ * y) = (1 - Real.cos (T * y)) / y := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun ξ : ℝ => -Real.cos (ξ * y) / y) (f' := fun ξ : ℝ => Real.sin (ξ * y))
        (a := 0) (b := T)
        (fun ξ _ => by
          have h1 := ((Real.hasDerivAt_cos (ξ * y)).comp ξ ((hasDerivAt_id' ξ).mul_const y)).congr_deriv
            (show -Real.sin (ξ * y) * (1 * y) = -Real.sin (ξ * y) * y by ring)
          refine ((h1.neg).div_const y).congr_deriv ?_; field_simp [hy])
        ((Real.continuous_sin.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 T)
      rw [zero_mul, Real.cos_zero] at hftc
      rw [hftc]; ring
    have hpull : ∫ ξ in (0 : ℝ)..T, -(1 / T) * (Real.sin (ξ * y) / y) =
        -(1 / (T * y)) * ∫ ξ in (0 : ℝ)..T, Real.sin (ξ * y) := by
      have hrew : (fun ξ : ℝ => -(1 / T) * (Real.sin (ξ * y) / y)) =
          fun ξ => -(1 / (T * y)) * Real.sin (ξ * y) := funext fun ξ => by ring
      rw [hrew, intervalIntegral.integral_const_mul]
    rw [hpull, hint_sin] at hibp
    -- `1 - cos(2 a y) = 2 sin²(a y)`
    have hcos2 : 1 - Real.cos (T * y) = 2 * Real.sin (a * y) ^ 2 := by
      have h2 : T * y = 2 * (a * y) := by dsimp [T]; ring
      rw [h2, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (a * y)]
    rw [hibp, hcos2]
    dsimp [T]
    field_simp [ha.ne', hy]

/-- Characteristic function of a Rademacher sum: `E[cos (ξ * radSum w x)] = ∏ i, cos (ξ * w i)`. -/
lemma E_cos_radSum {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (ξ : ℝ) :
    E (fun x => Real.cos (ξ * radSum w x)) = ∏ i : ι, Real.cos (ξ * w i) := by
  revert w
  refine HC.cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ w : α → ℝ, E (fun x => Real.cos (ξ * radSum w x)) = ∏ i : α, Real.cos (ξ * w i)) ?_ ?_ ?_ ι
  · intro α β _ _ _ _ e hα w
    have h1 := hα (w ∘ e)
    have hE : E (fun x : α → Bool => Real.cos (ξ * radSum (w ∘ e) x)) =
        E (fun y : β → Bool => Real.cos (ξ * radSum w y)) := by
      have hrew : (fun x : α → Bool => Real.cos (ξ * radSum (w ∘ e) x)) =
          fun x => (fun y : β → Bool => Real.cos (ξ * radSum w y)) (x ∘ e.symm) :=
        funext fun x => by rw [HC.radSum_comp_equiv]
      rw [hrew, HC.E_comp_equiv e (fun y : β → Bool => Real.cos (ξ * radSum w y))]
    have hP : ∏ i : α, Real.cos (ξ * (w ∘ e) i) = ∏ j : β, Real.cos (ξ * w j) :=
      Fintype.prod_equiv e _ _ (fun _ => rfl)
    rw [← hE, ← hP]; exact h1
  · intro α _ _ hEmp w
    rw [HC.E_of_isEmpty (x := fun a => hEmp.elim a)]; simp [radSum]
  · intro α _ _ ih w
    rw [HC.E_option, HC.E_half_add, Fintype.prod_option]
    have hrew : (fun x : α → Bool =>
        (Real.cos (ξ * radSum w (HC.ocons true x)) +
         Real.cos (ξ * radSum w (HC.ocons false x))) / 2) =
        fun x => Real.cos (ξ * w none) * Real.cos (ξ * radSum (fun i => w (some i)) x) := by
      funext x
      rw [HC.radSum_ocons, HC.radSum_ocons]
      simp only [sgn, if_true, Bool.false_eq_true, if_false, mul_one, mul_neg, mul_add, mul_neg]
      rw [Real.cos_add, ← sub_eq_add_neg, Real.cos_sub]; ring
    rw [hrew, E_smul, ih (fun i => w (some i))]

/-- **Reflection-folding Fejér bound**: for any Rademacher vector `v : ι → ℝ` with
`∀ j, |v j| ≤ δ` (`δ > 0`) and `s = ∑ j, v j ^ 2 > 0`,
`E[fejerK (π / (2 δ)) (radSum v)] ≤ a0 * δ / √s`. -/
theorem E_fejerK_radSum_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → ℝ} {δ : ℝ} (hδ : 0 < δ) (hv : ∀ j, |v j| ≤ δ) (hs : 0 < pow_sum v 2) :
    E (fun x => fejerK (Real.pi / (2 * δ)) (radSum v x)) ≤ a0 * δ / Real.sqrt (pow_sum v 2) := by
  set a : ℝ := Real.pi / (2 * δ)
  set T : ℝ := 2 * a
  have ha : 0 < a := div_pos Real.pi_pos (by positivity)
  have hT : 0 < T := by positivity
  have hT_eq : T = Real.pi / δ := by dsimp [T, a]; field_simp [hδ.ne']
  have hT2_eq : T / 2 = Real.pi / (2 * δ) := by dsimp [T, a]; ring
  -- Step 1: express `E[fejerK a (radSum v)]` as `(2 / T) * ∫_0^T (1 - ξ/T) ∏_j cos(ξ v_j) dξ`.
  have hE_int : E (fun x => fejerK a (radSum v x)) =
      (2 / T) * ∫ ξ in (0 : ℝ)..T, (1 - ξ / T) * ∏ j : ι, Real.cos (ξ * v j) := by
    have hstep1 : E (fun x => fejerK a (radSum v x)) =
        (2 / T) * E (fun x => ∫ ξ in (0 : ℝ)..T, (1 - ξ / T) * Real.cos (ξ * radSum v x)) := by
      rw [← E_smul]; congr 1; funext x; exact fejerK_eq_integral ha (radSum v x)
    rw [hstep1]; congr 1
    -- Swap finite expectation `E` with `∫_0^T`.
    unfold E
    rw [← intervalIntegral.integral_finsetSum, ← intervalIntegral.integral_div]
    · refine intervalIntegral.integral_congr fun ξ _ => ?_
      have hcs := E_cos_radSum v ξ
      unfold E at hcs
      rw [← hcs, ← Finset.mul_sum]; ring
    · intro x _
      exact ((continuous_const.sub (continuous_id.div_const T)).mul
        (Real.continuous_cos.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 T
  rw [hE_int]
  -- Step 2: split `[0, T]` into `[0, T/2]` and `[T/2, T]` and fold `ξ ↦ T - ξ`.
  set F : ℝ → ℝ := fun ξ => ∏ j : ι, Real.cos (ξ * v j)
  have hF_cont : Continuous F :=
    continuous_finsetProd _ fun j _ => Real.continuous_cos.comp (continuous_id.mul continuous_const)
  have hG_cont : Continuous (fun ξ : ℝ => (1 - ξ / T) * F ξ) :=
    (continuous_const.sub (continuous_id.div_const T)).mul hF_cont
  have hsplit : ∫ ξ in (0 : ℝ)..T, (1 - ξ / T) * F ξ =
      (∫ ξ in (0 : ℝ)..(T / 2), (1 - ξ / T) * F ξ) + ∫ ξ in (T / 2)..T, (1 - ξ / T) * F ξ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hG_cont.intervalIntegrable 0 (T / 2)) (hG_cont.intervalIntegrable (T / 2) T)).symm
  have hfold : ∫ ξ in (T / 2)..T, (1 - ξ / T) * F ξ =
      ∫ ξ in (0 : ℝ)..(T / 2), (ξ / T) * F (T - ξ) := by
    have hsub := intervalIntegral.integral_comp_sub_left (fun u => (1 - u / T) * F u) T (a := 0) (b := T / 2)
    have h1 : T - T / 2 = T / 2 := by ring
    rw [sub_zero, h1] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun ξ _ => ?_
    have h2 : 1 - (T - ξ) / T = ξ / T := by field_simp [hT.ne']; ring
    rw [h2]
  have hsum_fold : ∫ ξ in (0 : ℝ)..T, (1 - ξ / T) * F ξ =
      ∫ ξ in (0 : ℝ)..(T / 2), ((1 - ξ / T) * F ξ + (ξ / T) * F (T - ξ)) := by
    rw [hsplit, hfold, ← intervalIntegral.integral_add]
    · exact hG_cont.intervalIntegrable 0 (T / 2)
    · exact ((continuous_id.div_const T).mul (hF_cont.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 (T / 2)
  -- Step 3: pointwise bound on `[0, T / 2]`: `(1 - ξ/T) F(ξ) + (ξ/T) F(T - ξ) ≤ exp(-s ξ² / 2)`.
  have hpt : ∀ ξ ∈ Set.Icc (0 : ℝ) (T / 2),
      (1 - ξ / T) * F ξ + (ξ / T) * F (T - ξ) ≤ Real.exp (-(pow_sum v 2 * ξ ^ 2 / 2)) := by
    intro ξ hξ
    have hξ0 : 0 ≤ ξ := hξ.1
    have hξ1 : ξ ≤ T / 2 := hξ.2
    have hF_le : F ξ ≤ Real.exp (-(pow_sum v 2 * ξ ^ 2 / 2)) := by
      have hterm : ∀ j : ι, 0 ≤ Real.cos (ξ * v j) ∧ Real.cos (ξ * v j) ≤ Real.exp (-(v j ^ 2 * ξ ^ 2 / 2)) := by
        intro j
        have habs : ξ * |v j| ≤ Real.pi / 2 := by
          have : ξ * |v j| ≤ (Real.pi / (2 * δ)) * δ := by
            rw [← hT2_eq]; exact mul_le_mul hξ1 (hv j) (abs_nonneg _) (by positivity)
          linarith [show Real.pi / (2 * δ) * δ = Real.pi / 2 by field_simp [hδ.ne']]
        have hcos_eq : Real.cos (ξ * v j) = Real.cos (ξ * |v j|) := by
          rcases le_or_gt 0 (v j) with hvn | hvn
          · rw [abs_of_nonneg hvn]
          · rw [abs_of_neg hvn, mul_neg, Real.cos_neg]
        rw [hcos_eq]
        refine ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [mul_nonneg hξ0 (abs_nonneg (v j)), Real.pi_pos], habs⟩, ?_⟩
        have hcle := cos_le_exp_neg_half_sq (mul_nonneg hξ0 (abs_nonneg (v j))) habs
        have hsq : (ξ * |v j|) ^ 2 = v j ^ 2 * ξ ^ 2 := by rw [mul_pow, sq_abs]; ring
        rwa [hsq] at hcle
      calc F ξ = ∏ j : ι, Real.cos (ξ * v j) := rfl
        _ ≤ ∏ j : ι, Real.exp (-(v j ^ 2 * ξ ^ 2 / 2)) :=
            Finset.prod_le_prod (fun j _ => (hterm j).1) (fun j _ => (hterm j).2)
        _ = Real.exp (∑ j : ι, -(v j ^ 2 * ξ ^ 2 / 2)) := (Real.exp_sum _ _).symm
        _ = Real.exp (-(pow_sum v 2 * ξ ^ 2 / 2)) := by
            congr 1; unfold pow_sum
            rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_mul]
    have hF_refl : F (T - ξ) ≤ F ξ := by
      have hterm : ∀ j : ι, |Real.cos ((T - ξ) * v j)| ≤ Real.cos (ξ * v j) := by
        intro j
        have hcos_eq1 : |Real.cos ((T - ξ) * v j)| = |Real.cos ((|v j| / δ) * (Real.pi - δ * ξ))| := by
          have harg : (|v j| / δ) * (Real.pi - δ * ξ) = (T - ξ) * |v j| := by
            rw [hT_eq]; field_simp [hδ.ne']
          rw [harg]
          rcases le_or_gt 0 (v j) with hvn | hvn
          · rw [abs_of_nonneg hvn]
          · rw [abs_of_neg hvn, mul_neg, Real.cos_neg]
        have hcos_eq2 : Real.cos (ξ * v j) = Real.cos ((|v j| / δ) * (δ * ξ)) := by
          have harg : (|v j| / δ) * (δ * ξ) = ξ * |v j| := by field_simp [hδ.ne']
          rw [harg]
          rcases le_or_gt 0 (v j) with hvn | hvn
          · rw [abs_of_nonneg hvn]
          · rw [abs_of_neg hvn, mul_neg, Real.cos_neg]
        rw [hcos_eq1, hcos_eq2]
        exact abs_cos_pi_sub_le (div_nonneg (abs_nonneg _) hδ.le) ((div_le_one hδ).mpr (hv j))
          (mul_nonneg hδ.le hξ0) (by
            have : δ * ξ ≤ δ * (Real.pi / (2 * δ)) := mul_le_mul_of_nonneg_left (hT2_eq ▸ hξ1) hδ.le
            linarith [show δ * (Real.pi / (2 * δ)) = Real.pi / 2 by field_simp [hδ.ne']])
      calc F (T - ξ) ≤ |F (T - ξ)| := le_abs_self _
        _ = ∏ j : ι, |Real.cos ((T - ξ) * v j)| := by
            dsimp [F]; rw [Finset.abs_prod]
        _ ≤ ∏ j : ι, Real.cos (ξ * v j) :=
            Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => hterm j)
        _ = F ξ := rfl
    have hw1 : 0 ≤ 1 - ξ / T := by
      have : ξ / T ≤ 1 / 2 := by rw [div_le_div_iff₀ hT (by norm_num : (0 : ℝ) < 2)]; linarith
      linarith
    have hw2 : 0 ≤ ξ / T := div_nonneg hξ0 hT.le
    calc (1 - ξ / T) * F ξ + (ξ / T) * F (T - ξ)
        ≤ (1 - ξ / T) * F ξ + (ξ / T) * F ξ := by nlinarith
      _ = F ξ := by ring
      _ ≤ Real.exp (-(pow_sum v 2 * ξ ^ 2 / 2)) := hF_le
  -- Step 4: integrate `exp(-s ξ² / 2)` on `[0, T/2] ⊆ (0, ∞)` and evaluate the Gaussian integral.
  have hgauss_int : ∫ ξ in (0 : ℝ)..(T / 2), Real.exp (-(pow_sum v 2 * ξ ^ 2 / 2)) ≤
      Real.sqrt (Real.pi / (2 * pow_sum v 2)) := by
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ T / 2)]
    have hrew : (fun ξ : ℝ => Real.exp (-(pow_sum v 2 * ξ ^ 2 / 2))) =
        fun ξ => Real.exp (-(pow_sum v 2 / 2) * ξ ^ 2) := funext fun ξ => by ring_nf
    rw [hrew]
    have hdom : IntegrableOn (fun ξ : ℝ => Real.exp (-(pow_sum v 2 / 2) * ξ ^ 2)) (Set.Ioi 0) :=
      (integrable_exp_neg_mul_sq (by positivity : 0 < pow_sum v 2 / 2)).integrableOn
    calc ∫ ξ in Set.Ioc (0 : ℝ) (T / 2), Real.exp (-(pow_sum v 2 / 2) * ξ ^ 2)
        ≤ ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-(pow_sum v 2 / 2) * ξ ^ 2) :=
          setIntegral_mono_set hdom (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)
            (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)
      _ = Real.sqrt (Real.pi / (pow_sum v 2 / 2)) / 2 := integral_gaussian_Ioi (pow_sum v 2 / 2)
      _ = Real.sqrt (Real.pi / (2 * pow_sum v 2)) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_div (by positivity)]
          congr 1; field_simp [hs.ne']; ring
  have hint_le : ∫ ξ in (0 : ℝ)..T, (1 - ξ / T) * F ξ ≤ Real.sqrt (Real.pi / (2 * pow_sum v 2)) := by
    rw [hsum_fold]
    refine le_trans (intervalIntegral.integral_mono_on (by positivity) ?_ ?_ hpt) hgauss_int
    · exact (hG_cont.add ((continuous_id.div_const T).mul
        (hF_cont.comp (continuous_const.sub continuous_id)))).intervalIntegrable 0 (T / 2)
    · exact (Real.continuous_exp.comp
        (((continuous_const.mul (continuous_pow 2)).div_const 2).neg)).intervalIntegrable 0 (T / 2)
  calc (2 / T) * ∫ ξ in (0 : ℝ)..T, (1 - ξ / T) * F ξ
      ≤ (2 / T) * Real.sqrt (Real.pi / (2 * pow_sum v 2)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = a0 * δ / Real.sqrt (pow_sum v 2) := by
        rw [hT_eq, Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        unfold a0
        have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
        have hsqrt_2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have hsqrt_s : 0 < Real.sqrt (pow_sum v 2) := Real.sqrt_pos.mpr hs
        rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
        have hpi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
        have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        field_simp [hδ.ne', Real.pi_ne_zero, hsqrt_pi.ne', hsqrt_2.ne', hsqrt_s.ne']
        nlinarith [hpi_sq, h2_sq]

/-! ## Part 4: Coordinate-Flip Decomposition & Master Peano–Stein–Fejér Theorem -/

/-- Flip coordinate `i` on `ι → Bool`. -/
def flipCoord {ι : Type*} [DecidableEq ι] (i : ι) (x : ι → Bool) : ι → Bool :=
  Function.update x i (!x i)

lemma flipCoord_involutive {ι : Type*} [DecidableEq ι] (i : ι) :
    Function.Involutive (flipCoord i) := by
  intro x; funext j; unfold flipCoord
  by_cases h : j = i
  · subst h; simp
  · simp [h]

lemma E_flipCoord {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (f : (ι → Bool) → ℝ) :
    E (fun x => f (flipCoord i x)) = E f := by
  unfold E
  congr 1
  exact Fintype.sum_equiv (Equiv.ofBijective (flipCoord i) (flipCoord_involutive i).bijective)
    _ _ (fun _ => rfl)

/-- Leave-one-out Rademacher sum `W_{-i}` with weight `u i` zeroed out. -/
def radWithout {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℝ) (i : ι) (x : ι → Bool) : ℝ :=
  radSum (Function.update u i 0) x

lemma radSum_eq_radWithout_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (i : ι) (x : ι → Bool) :
    radSum u x = radWithout u i x + u i * sgn (x i) := by
  unfold radWithout radSum
  have h1 := Finset.add_sum_erase Finset.univ (fun j => u j * sgn (x j)) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ (fun j => Function.update u i 0 j * sgn (x j)) (Finset.mem_univ i)
  have herase : ∑ j ∈ Finset.univ.erase i, Function.update u i 0 j * sgn (x j) =
      ∑ j ∈ Finset.univ.erase i, u j * sgn (x j) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [Function.update_self, zero_mul, zero_add, herase] at h2
  linarith

lemma radWithout_flipCoord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (i : ι) (x : ι → Bool) :
    radWithout u i (flipCoord i x) = radWithout u i x := by
  unfold radWithout radSum flipCoord
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst h; simp
  · simp [h]

lemma pow_sum_update_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℝ) (i : ι) :
    pow_sum (Function.update u i 0) 2 = pow_sum u 2 - u i ^ 2 := by
  unfold pow_sum
  have h1 := Finset.add_sum_erase Finset.univ (fun j => u j ^ 2) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ (fun j => Function.update u i 0 j ^ 2) (Finset.mem_univ i)
  have herase : ∑ j ∈ Finset.univ.erase i, Function.update u i 0 j ^ 2 =
      ∑ j ∈ Finset.univ.erase i, u j ^ 2 :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [Function.update_self, zero_pow (by norm_num), zero_add, herase] at h2
  linarith

/-- Averaging over coordinate `i`: `E[f(W)] = E[(f(W_{-i} + |u_i|) + f(W_{-i} - |u_i|)) / 2]`. -/
lemma E_comp_radSum_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (i : ι) (f : ℝ → ℝ) :
    E (fun x => f (radSum u x)) =
      E (fun x => (f (radWithout u i x + |u i|) + f (radWithout u i x - |u i|)) / 2) := by
  have havg : E (fun x => f (radSum u x)) =
      E (fun x => (f (radSum u x) + f (radSum u (flipCoord i x))) / 2) := by
    rw [← HC.E_half_add, E_flipCoord i (fun x => f (radSum u x))]; ring
  rw [havg]
  congr 1; funext x
  rw [radSum_eq_radWithout_add u i x, radSum_eq_radWithout_add u i (flipCoord i x),
    radWithout_flipCoord]
  have hf : flipCoord i x i = !x i := by simp [flipCoord]
  rw [hf]
  cases x i <;> rcases le_or_gt 0 (u i) with hu | hu <;>
    simp [sgn, abs_of_nonneg, abs_of_neg, hu] <;> ring_nf

/-- Odd averaging over coordinate `i`: for `u i ≠ 0`,
`E[(X_i / u_i) * steinS (W)] = E[(1 / (2 |u_i|)) * ∫_{-|u_i|}^{|u_i|} steinS' (W_{-i} + z) dz]`. -/
lemma E_coord_steinS {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) {i : ι} (hui : u i ≠ 0) :
    E (fun x => (sgn (x i) / u i) * steinS (radSum u x)) =
      E (fun x => (1 / (2 * |u i|)) * ∫ z in (-|u i|)..|u i|, steinS' (radWithout u i x + z)) := by
  have havg : E (fun x => (sgn (x i) / u i) * steinS (radSum u x)) =
      E (fun x => ((sgn (x i) / u i) * steinS (radSum u x) +
        (sgn (flipCoord i x i) / u i) * steinS (radSum u (flipCoord i x))) / 2) := by
    rw [← HC.E_half_add, E_flipCoord i (fun x => (sgn (x i) / u i) * steinS (radSum u x))]; ring
  rw [havg]
  congr 1; funext x
  rw [radSum_eq_radWithout_add u i x, radSum_eq_radWithout_add u i (flipCoord i x),
    radWithout_flipCoord]
  have hf : flipCoord i x i = !x i := by simp [flipCoord]
  rw [hf]
  set w := radWithout u i x
  set a := |u i|
  have ha : 0 < a := abs_pos.mpr hui
  have hftc : ∫ z in (-a)..a, steinS' (w + z) = steinS (w + a) - steinS (w - a) := by
    have hcont : Continuous (fun z : ℝ => steinS' (w + z)) := by
      have hS' : Continuous steinS' := by
        have heq : steinS' = fun y => |y| + steinG y := funext steinS'_eq
        rw [heq]
        exact continuous_abs.add (continuous_iff_continuousAt.mpr fun y => (hasDerivAt_steinG y).continuousAt)
      exact hS'.comp (continuous_const.add continuous_id)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun z : ℝ => steinS (w + z)) (f' := fun z : ℝ => steinS' (w + z))
      (a := -a) (b := a)
      (fun z _ => ((hasDerivAt_steinS (w + z)).comp z ((hasDerivAt_id' z).const_add w)).congr_deriv (by ring))
      (hcont.intervalIntegrable (-a) a)
    rwa [← sub_eq_add_neg] at h
  rw [hftc]
  cases x i <;> rcases lt_or_gt_of_ne hui with hlt | hgt
  · have ha_eq : a = -u i := abs_of_neg hlt
    rw [ha_eq]; simp only [sgn, Bool.false_eq_true, if_false, if_true, mul_neg, mul_one,
      Bool.not_false, ← sub_eq_add_neg, sub_neg_eq_add]; field_simp [hui]; ring
  · have ha_eq : a = u i := abs_of_pos hgt
    rw [ha_eq]; simp only [sgn, Bool.false_eq_true, if_false, if_true, mul_neg, mul_one,
      Bool.not_false, ← sub_eq_add_neg]; field_simp [hui]; ring
  · have ha_eq : a = -u i := abs_of_neg hlt
    rw [ha_eq]; simp only [sgn, Bool.false_eq_true, if_false, if_true, mul_neg, mul_one,
      Bool.not_true, ← sub_eq_add_neg, sub_neg_eq_add]; field_simp [hui]; ring
  · have ha_eq : a = u i := abs_of_pos hgt
    rw [ha_eq]; simp only [sgn, Bool.false_eq_true, if_false, if_true, mul_neg, mul_one,
      Bool.not_true, ← sub_eq_add_neg]; field_simp [hui]; ring

/-- **Master Peano–Stein–Fejér Khintchine Bound**:
for any normalized Rademacher sum `W = ∑ u_i X_i` (`∑ u_i² = 1`, `∀ i, |u_i| ≤ δ`, `0 < δ < 1`)
and any lower bound `I ∈ [0, 3 / 4]` satisfying `I ≤ E[steinI 3 |W_{-i} + z|]` for every `u_i ≠ 0`
and every deterministic `|z| ≤ |u_i|`,
`E|W| ≤ a₀ * (1 + (1 / (2 * √(1 - δ²)) - I / 3) * δ²)`. -/
theorem khintchine_stein_master {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : ι → ℝ} {δ I : ℝ}
    (hnorm : pow_sum u 2 = 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hu : ∀ i, |u i| ≤ δ)
    (hI0 : 0 ≤ I) (hI34 : I ≤ 3 / 4)
    (hI_lb : ∀ (i : ι), u i ≠ 0 → ∀ z : ℝ, |z| ≤ |u i| →
      I ≤ E (fun x => steinI 3 |radWithout u i x + z|)) :
    E (fun x => |radSum u x|) ≤
      a0 * (1 + (1 / (2 * Real.sqrt (1 - δ ^ 2)) - I / 3) * δ ^ 2) := by
  -- Step 1: Stein identity `E|W| - a₀ = ∑_i u_i² * E[s'(W) - (X_i / u_i) s(W)]`.
  have hstein_decomp : E (fun x => |radSum u x|) - a0 =
      ∑ i : ι, if u i = 0 then 0 else
        u i ^ 2 * (E (fun x => steinS' (radSum u x)) -
          E (fun x => (sgn (x i) / u i) * steinS (radSum u x))) := by
    have h1 : E (fun x => |radSum u x|) - a0 =
        E (fun x => steinS' (radSum u x)) - E (fun x => radSum u x * steinS (radSum u x)) := by
      rw [← E_const (ι := ι) a0, ← E_sub, ← E_sub]
      congr 1; funext x; linarith [stein_eq (radSum u x)]
    have h2 : E (fun x => radSum u x * steinS (radSum u x)) =
        ∑ i : ι, u i * E (fun x => sgn (x i) * steinS (radSum u x)) := by
      have hrew : (fun x => radSum u x * steinS (radSum u x)) =
          fun x => ∑ i : ι, u i * (sgn (x i) * steinS (radSum u x)) := by
        funext x; unfold radSum; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hrew, E_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [E_smul]
    have h3 : E (fun x => steinS' (radSum u x)) =
        ∑ i : ι, u i ^ 2 * E (fun x => steinS' (radSum u x)) := by
      rw [← Finset.sum_mul]; unfold pow_sum at hnorm; rw [hnorm, one_mul]
    rw [h1, h2]
    conv_lhs => rw [h3, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hui : u i = 0
    · rw [if_pos hui, hui]; ring
    · rw [if_neg hui]
      have hrew : (fun x => (sgn (x i) / u i) * steinS (radSum u x)) =
          fun x => (1 / u i) * (sgn (x i) * steinS (radSum u x)) := funext fun x => by ring
      rw [hrew, E_smul]; field_simp [hui]
  -- Step 2: bound each nonzero coordinate term `T_i` by
  -- `a₀ * (δ / (2 √(1 - δ²)) * |u_i|³ - (I / 3) * u_i⁴)`.
  have hcoord : ∀ i : ι,
      (if u i = 0 then 0 else
        u i ^ 2 * (E (fun x => steinS' (radSum u x)) -
          E (fun x => (sgn (x i) / u i) * steinS (radSum u x)))) ≤
      a0 * (δ / (2 * Real.sqrt (1 - δ ^ 2)) * |u i| ^ 3 - (I / 3) * u i ^ 4) := by
    intro i
    by_cases hui : u i = 0
    · rw [if_pos hui, hui, abs_zero]; norm_num
    · rw [if_neg hui]
      set a := |u i|
      have ha : 0 < a := abs_pos.mpr hui
      have ha_le : a ≤ δ := hu i
      have h1sub : 0 < 1 - δ ^ 2 := by nlinarith
      have h1sub_i : 0 < 1 - u i ^ 2 := by
        have : u i ^ 2 ≤ δ ^ 2 := by rw [← sq_abs (u i)]; nlinarith
        linarith
      -- Rewrite the coordinate difference using `E_comp_radSum_coord` and `E_coord_steinS`.
      have hdiff_eq : E (fun x => steinS' (radSum u x)) -
          E (fun x => (sgn (x i) / u i) * steinS (radSum u x)) =
          (a / 2) * E (fun x => max 0 (1 - radWithout u i x ^ 2 / u i ^ 2)) +
          E (fun x => ∫ z in (-a)..a, ((a ^ 2 - z ^ 2) / (4 * a)) * steinG'' (radWithout u i x + z)) := by
        rw [E_comp_radSum_coord u i steinS', E_coord_steinS u hui, ← E_sub, ← E_smul, ← E_add]
        congr 1; funext x
        have hs1 := steinS'_eq (radWithout u i x + a)
        have hs2 := steinS'_eq (radWithout u i x - a)
        have hcont_abs : Continuous (fun z : ℝ => |radWithout u i x + z|) :=
          continuous_abs.comp (continuous_const.add continuous_id)
        have hcont_g : Continuous (fun z : ℝ => steinG (radWithout u i x + z)) :=
          (continuous_iff_continuousAt.mpr fun y => (hasDerivAt_steinG y).continuousAt).comp
            (continuous_const.add continuous_id)
        have hint_split : ∫ z in (-a)..a, steinS' (radWithout u i x + z) =
            (∫ z in (-a)..a, |radWithout u i x + z|) + ∫ z in (-a)..a, steinG (radWithout u i x + z) := by
          have hrew : (fun z : ℝ => steinS' (radWithout u i x + z)) =
              fun z => |radWithout u i x + z| + steinG (radWithout u i x + z) :=
            funext fun z => steinS'_eq _
          rw [hrew, intervalIntegral.integral_add (hcont_abs.intervalIntegrable (-a) a)
            (hcont_g.intervalIntegrable (-a) a)]
        rw [hs1, hs2, hint_split]
        have hp1 := abs_peano_identity ha (radWithout u i x)
        have hp2 := steinG_peano_identity ha (radWithout u i x)
        have ha2 : a ^ 2 = u i ^ 2 := sq_abs (u i)
        rw [ha2] at hp1
        linarith
      -- Bound Term I via Fejér majorization + reflection folding.
      have hterm1 : E (fun x => max 0 (1 - radWithout u i x ^ 2 / u i ^ 2)) ≤
          a0 * δ / Real.sqrt (1 - δ ^ 2) := by
        have hmaj : E (fun x => max 0 (1 - radWithout u i x ^ 2 / u i ^ 2)) ≤
            E (fun x => fejerK (Real.pi / (2 * δ)) (radWithout u i x)) :=
          E_mono fun x => max_zero_one_sub_le_fejerK ha ha_le (radWithout u i x)
        have hpow_i : pow_sum (Function.update u i 0) 2 = 1 - u i ^ 2 := by
          rw [pow_sum_update_zero, hnorm]
        have hv_le : ∀ j, |Function.update u i 0 j| ≤ δ := fun j => by
          by_cases h : j = i
          · subst h; simp [hδ0.le]
          · rw [Function.update_of_ne h]; exact hu j
        have hfej := E_fejerK_radSum_le hδ0 hv_le (by rw [hpow_i]; exact h1sub_i)
        rw [hpow_i] at hfej
        have hsqrt_mono : Real.sqrt (1 - δ ^ 2) ≤ Real.sqrt (1 - u i ^ 2) := by
          apply Real.sqrt_le_sqrt
          have : u i ^ 2 ≤ δ ^ 2 := by rw [← sq_abs (u i)]; nlinarith
          linarith
        have hdiv_le : a0 * δ / Real.sqrt (1 - u i ^ 2) ≤ a0 * δ / Real.sqrt (1 - δ ^ 2) :=
          div_le_div_of_nonneg_left (mul_nonneg a0_pos.le hδ0.le) (Real.sqrt_pos.mpr h1sub) hsqrt_mono
        exact le_trans hmaj (le_trans hfej hdiv_le)
      -- Bound Term II using `hI_lb` and `∫_{-a}^a (a² - z²) / (4 a) dz = a² / 3`.
      have hterm2 : E (fun x => ∫ z in (-a)..a, ((a ^ 2 - z ^ 2) / (4 * a)) * steinG'' (radWithout u i x + z)) ≤
          -a0 * (a ^ 2 / 3) * I := by
        -- Swap finite `E` and `∫_{-a}^a`.
        have hswap : E (fun x => ∫ z in (-a)..a, ((a ^ 2 - z ^ 2) / (4 * a)) * steinG'' (radWithout u i x + z)) =
            ∫ z in (-a)..a, (-a0 * ((a ^ 2 - z ^ 2) / (4 * a))) *
              E (fun x => steinI 3 |radWithout u i x + z|) := by
          unfold E
          rw [← intervalIntegral.integral_finsetSum, ← intervalIntegral.integral_div]
          · refine intervalIntegral.integral_congr fun z _ => ?_
            unfold steinG''
            rw [← Finset.mul_sum]
            simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
            ring
          · intro x _
            have hcont_g'' : Continuous (fun z : ℝ => steinG'' (radWithout u i x + z)) := by
              have hI3 : ContinuousOn (steinI 3) (Set.Ici 0) :=
                fun y hy => (hasDerivAt_steinI 3 (by linarith [Set.mem_Ici.mp hy])).continuousAt.continuousWithinAt
              have hcomp : Continuous (fun z : ℝ => steinI 3 |radWithout u i x + z|) :=
                hI3.comp_continuous (continuous_abs.comp (continuous_const.add continuous_id))
                  (fun z => Set.mem_Ici.mpr (abs_nonneg _))
              exact continuous_const.mul hcomp
            exact (((continuous_const.sub (continuous_pow 2)).div_const (4 * a)).mul
              hcont_g'').intervalIntegrable (-a) a
        rw [hswap]
        have hker_int : ∫ z in (-a)..a, ((a ^ 2 - z ^ 2) / (4 * a)) = a ^ 2 / 3 := by
          rw [intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const
            ((continuous_pow 2).intervalIntegrable (-a) a),
            intervalIntegral.integral_const, smul_eq_mul, integral_pow]
          field_simp [ha.ne']; ring
        have hle_int : ∫ z in (-a)..a, (-a0 * ((a ^ 2 - z ^ 2) / (4 * a))) *
            E (fun x => steinI 3 |radWithout u i x + z|) ≤
            ∫ z in (-a)..a, (-a0 * ((a ^ 2 - z ^ 2) / (4 * a))) * I := by
          apply intervalIntegral.integral_mono_on (by linarith)
          · have hI3 : ContinuousOn (steinI 3) (Set.Ici 0) :=
              fun y hy => (hasDerivAt_steinI 3 (by linarith [Set.mem_Ici.mp hy])).continuousAt.continuousWithinAt
            have hE_cont : Continuous (fun z : ℝ => E (fun x => steinI 3 |radWithout u i x + z|)) := by
              unfold E
              exact (continuous_finsetSum _ fun x _ =>
                hI3.comp_continuous (continuous_abs.comp (continuous_const.add continuous_id))
                  (fun z => Set.mem_Ici.mpr (abs_nonneg _))).div_const _
            exact ((continuous_const.mul ((continuous_const.sub (continuous_pow 2)).div_const (4 * a))).mul
              hE_cont).intervalIntegrable (-a) a
          · exact ((continuous_const.mul ((continuous_const.sub (continuous_pow 2)).div_const (4 * a))).mul
              continuous_const).intervalIntegrable (-a) a
          · intro z hz
            have hza : |z| ≤ a := abs_le.mpr hz
            have hker_nn : 0 ≤ (a ^ 2 - z ^ 2) / (4 * a) :=
              div_nonneg (by rw [← sq_abs z]; nlinarith [abs_nonneg z]) (by positivity)
            have hneg_le : -a0 * ((a ^ 2 - z ^ 2) / (4 * a)) ≤ 0 := by
              nlinarith [a0_pos]
            exact mul_le_mul_of_nonpos_left (hI_lb i hui z hza) hneg_le
        have hrhs : ∫ z in (-a)..a, (-a0 * ((a ^ 2 - z ^ 2) / (4 * a))) * I = -a0 * (a ^ 2 / 3) * I := by
          have hrew : (fun z : ℝ => (-a0 * ((a ^ 2 - z ^ 2) / (4 * a))) * I) =
              fun z => (-a0 * I) * ((a ^ 2 - z ^ 2) / (4 * a)) := funext fun z => by ring
          rw [hrew, intervalIntegral.integral_const_mul, hker_int]; ring
        linarith
      rw [hdiff_eq]
      have ha2 : a ^ 2 = u i ^ 2 := sq_abs (u i)
      have ha3 : u i ^ 2 * a = |u i| ^ 3 := by rw [← ha2]; dsimp [a]; ring
      have ha4 : u i ^ 2 * a ^ 2 = u i ^ 4 := by rw [ha2]; ring
      calc u i ^ 2 * ((a / 2) * E (fun x => max 0 (1 - radWithout u i x ^ 2 / u i ^ 2)) +
              E (fun x => ∫ z in (-a)..a, ((a ^ 2 - z ^ 2) / (4 * a)) * steinG'' (radWithout u i x + z)))
          ≤ u i ^ 2 * ((a / 2) * (a0 * δ / Real.sqrt (1 - δ ^ 2)) + (-a0 * (a ^ 2 / 3) * I)) := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
            exact add_le_add (mul_le_mul_of_nonneg_left hterm1 (by positivity)) hterm2
        _ = a0 * (δ / (2 * Real.sqrt (1 - δ ^ 2)) * (u i ^ 2 * a) - (I / 3) * (u i ^ 2 * a ^ 2)) := by ring
        _ = a0 * (δ / (2 * Real.sqrt (1 - δ ^ 2)) * |u i| ^ 3 - (I / 3) * u i ^ 4) := by rw [ha3, ha4]
  -- Step 3: sum over `i`, apply Cauchy–Schwarz `S₄ ≥ S₃²`, and maximize over `S₃ ∈ [0, δ]`.
  set S3 : ℝ := ∑ i : ι, |u i| ^ 3
  set S4 : ℝ := ∑ i : ι, u i ^ 4
  have hsum_le : E (fun x => |radSum u x|) - a0 ≤
      a0 * (δ / (2 * Real.sqrt (1 - δ ^ 2)) * S3 - (I / 3) * S4) := by
    rw [hstein_decomp]
    calc ∑ i : ι, (if u i = 0 then 0 else u i ^ 2 * (E (fun x => steinS' (radSum u x)) -
            E (fun x => (sgn (x i) / u i) * steinS (radSum u x))))
        ≤ ∑ i : ι, a0 * (δ / (2 * Real.sqrt (1 - δ ^ 2)) * |u i| ^ 3 - (I / 3) * u i ^ 4) :=
          Finset.sum_le_sum fun i _ => hcoord i
      _ = a0 * (δ / (2 * Real.sqrt (1 - δ ^ 2)) * S3 - (I / 3) * S4) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hS3_le : S3 ≤ δ := by
    calc S3 = ∑ i : ι, |u i| * u i ^ 2 := Finset.sum_congr rfl fun i _ => by rw [← sq_abs (u i)]; ring
      _ ≤ ∑ i : ι, δ * u i ^ 2 := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (hu i) (sq_nonneg _)
      _ = δ * pow_sum u 2 := by rw [← Finset.mul_sum]; rfl
      _ = δ := by rw [hnorm, mul_one]
  have hS3_nn : 0 ≤ S3 := Finset.sum_nonneg fun i _ => by positivity
  have hS4_ge : S3 ^ 2 ≤ S4 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun i => |u i|) (fun i => u i ^ 2)
    have hL : ∑ i : ι, |u i| * u i ^ 2 = S3 :=
      Finset.sum_congr rfl fun i _ => by rw [← sq_abs (u i)]; ring
    have hR1 : ∑ i : ι, |u i| ^ 2 = 1 := by
      simpa [pow_sum, sq_abs] using hnorm
    have hR2 : ∑ i : ι, (u i ^ 2) ^ 2 = S4 :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hL, hR1, hR2, one_mul] at hcs
    exact hcs
  -- On `S3 ∈ [0, δ]`, `c S3 - (I/3) S3² ≤ c δ - (I/3) δ²` since `c ≥ 1/2 ≥ (2I/3)` (as `I ≤ 3/4`).
  have hsqrt_le : Real.sqrt (1 - δ ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith
  have hsqrt_pos : 0 < Real.sqrt (1 - δ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hinv_ge : 1 ≤ 1 / Real.sqrt (1 - δ ^ 2) := (one_le_div hsqrt_pos).mpr hsqrt_le
  have hquad : δ / (2 * Real.sqrt (1 - δ ^ 2)) * S3 - (I / 3) * S4 ≤
      (1 / (2 * Real.sqrt (1 - δ ^ 2)) - I / 3) * δ ^ 2 := by
    have h1 : δ / (2 * Real.sqrt (1 - δ ^ 2)) * S3 - (I / 3) * S4 ≤
        δ / (2 * Real.sqrt (1 - δ ^ 2)) * S3 - (I / 3) * S3 ^ 2 := by nlinarith
    have hdiff : (1 / (2 * Real.sqrt (1 - δ ^ 2)) - I / 3) * δ ^ 2 -
        (δ / (2 * Real.sqrt (1 - δ ^ 2)) * S3 - (I / 3) * S3 ^ 2) =
        (δ - S3) * (δ / (2 * Real.sqrt (1 - δ ^ 2)) - (I / 3) * (δ + S3)) := by ring
    have hfac2 : 0 ≤ δ / (2 * Real.sqrt (1 - δ ^ 2)) - (I / 3) * (δ + S3) := by
      have ha_ge : δ / 2 ≤ δ / (2 * Real.sqrt (1 - δ ^ 2)) := by
        have : δ / (2 * Real.sqrt (1 - δ ^ 2)) = (δ / 2) * (1 / Real.sqrt (1 - δ ^ 2)) := by ring
        rw [this]; nlinarith
      nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hS3_le) hfac2]
  have hfinal := mul_le_mul_of_nonneg_left hquad a0_pos.le
  linarith

/-- **Lemma 3.2 (1) — Basic Khintchine Cap (Rows 76–82)**:
`E|W| ≤ a₀ (1 + δ² / (2 √(1 - δ²))) ≤ a₀ (1 + δ² / √(1 - δ²))`. -/
theorem khintchine_stein_part1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : ι → ℝ} {δ : ℝ} (hnorm : pow_sum u 2 = 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hu : ∀ i, |u i| ≤ δ) :
    E (fun x => |radSum u x|) ≤ a0 * (1 + δ ^ 2 / (2 * Real.sqrt (1 - δ ^ 2))) := by
  have h := khintchine_stein_master hnorm hδ0 hδ1 hu (le_refl 0) (by norm_num)
    (fun i _ z _ => HC.E_nonneg_of fun x => steinI_nonneg 3 _)
  convert h using 2; ring

/-! ## The level-one cap -/

theorem E_abs_radSum_le {ι : Type*} [Fintype ι] [DecidableEq ι] {u : ι → ℝ}
    (hnorm : pow_sum u 2 = 1) (hu : ∀ i, |u i| ≤ 41 / 200) :
    E (fun x => |radSum u x|) ≤ 8152 / 10000 := by
  have h := khintchine_stein_part1 (δ := 41 / 200) hnorm (by norm_num) (by norm_num) hu
  have hsq : (978 / 1000 : ℝ) ≤ Real.sqrt (1 - (41 / 200) ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have ha0 := a0_lt_kappa
  unfold kappa at ha0
  have hfrac : (41 / 200 : ℝ) ^ 2 / (2 * Real.sqrt (1 - (41 / 200) ^ 2)) ≤
      (41 / 200) ^ 2 / (2 * (978 / 1000)) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hb : a0 * (1 + (41 / 200 : ℝ) ^ 2 / (2 * Real.sqrt (1 - (41 / 200) ^ 2))) ≤
      399 / 500 * (1 + (41 / 200) ^ 2 / (2 * (978 / 1000))) :=
    mul_le_mul ha0.le (by linarith) (by positivity) (by norm_num)
  calc E (fun x => |radSum u x|)
      ≤ a0 * (1 + (41 / 200 : ℝ) ^ 2 / (2 * Real.sqrt (1 - (41 / 200) ^ 2))) := h
    _ ≤ 399 / 500 * (1 + (41 / 200) ^ 2 / (2 * (978 / 1000))) := hb
    _ ≤ 8152 / 10000 := by norm_num

theorem fc_single_eq {N : ℕ} (g : (Fin N → Bool) → ℝ) (i : Fin N) :
    fc g {i} = E (fun x => g x * sgn (x i)) := by
  simp [fc, SymQStab.Spec.expect, E, SymQStab.Structure.chi, sgn, Fintype.card_fin]

theorem main {N : ℕ} (g : (Fin N → Bool) → ℝ) (hB : IsBoolean g)
    (hfc : ∀ i : Fin N, |fc g {i}| ≤ 1 / 6) : W1 g ≤ 2 / 3 := by
  by_contra hW
  push Not at hW
  set W := W1 g with hWdef
  have hWpos : 0 < W := by linarith
  set s := Real.sqrt W with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.mpr hWpos
  have hss : s * s = W := Real.mul_self_sqrt hWpos.le
  have hs92 : 8164 / 10000 < s := by
    have h1 : Real.sqrt ((8164 / 10000) ^ 2) = 8164 / 10000 := Real.sqrt_sq (by norm_num)
    rw [← h1]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  set u : Fin N → ℝ := fun i => fc g {i} / s with hudef
  have hnorm : pow_sum u 2 = 1 := by
    unfold pow_sum
    have h1 : ∑ i, u i ^ 2 = (∑ i, fc g {i} ^ 2) / (s * s) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by simp only [hudef]; rw [div_pow, sq s]
    rw [h1, hss]
    exact div_self hWpos.ne'
  have hu : ∀ i, |u i| ≤ 41 / 200 := by
    intro i
    simp only [hudef]
    rw [abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
    nlinarith [hfc i]
  have hEgL : E (fun x => g x * radSum u x) = s := by
    have h1 : (fun x => g x * radSum u x) = fun x => ∑ i, u i * (g x * sgn (x i)) := by
      funext x
      unfold radSum
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, E_sum]
    simp_rw [E_smul, ← fc_single_eq]
    have h2 : ∑ i, u i * fc g {i} = W / s := by
      rw [hWdef, W1, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by simp only [hudef]; ring
    rw [h2, div_eq_iff hs0.ne', hss]
  have hle : E (fun x => g x * radSum u x) ≤ E (fun x => |radSum u x|) := by
    apply E_mono
    intro x
    rcases hB x with h | h <;> rw [h]
    · rw [one_mul]; exact le_abs_self _
    · rw [neg_one_mul]; exact neg_le_abs _
  have hK := E_abs_radSum_le hnorm hu
  linarith

end LevelOneCapAux

theorem solution :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ),
      IsBoolean g → (∀ i : Fin N, |fc g {i}| ≤ 1 / 6) → W1 g ≤ 2 / 3 := by
  intro N g hB hfc
  exact LevelOneCapAux.main g hB hfc
