-- Prove2me | solution 1 for CaiZhuInfo.Matrix.optimal_prediction_moment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:06:26.79304+00:00
-- url     : https://prove2.me/submissions/9be38cfb-e7d9-42d9-a369-ce9365ba78de

import Mathlib
import Definitions.hex_63.hex_b4.Def_CaiZhuInfo_Matrix_matrixProduct
import Theorems.hex_55.hex_8d.Thm_CaiZhuInfo_Matrix_compound_poisson_bound

open MeasureTheory
open scoped Classical ENNReal

set_option linter.unusedSectionVars false
namespace CZ_MOM
open CaiZhuInfo.Matrix

theorem mass_nonneg {α : Type} (p : PMF α) (a : α) : 0 ≤ mass p a := ENNReal.toReal_nonneg

theorem mass_le_one {α : Type} (p : PMF α) (a : α) : mass p a ≤ 1 := by
  unfold mass
  have := p.coe_le_one a
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)

theorem sum_mass {α : Type} [Fintype α] (p : PMF α) : ∑ a, mass p a = 1 := by
  unfold mass
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a)]
  have := p.tsum_coe
  rw [tsum_fintype] at this
  rw [this]; simp

theorem mass_map {α β : Type} [Fintype α] (p : PMF α) (f : α → β) (b : β) :
    mass (p.map f) b = ∑ a, if b = f a then mass p a else 0 := by
  unfold mass
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  · intro a _; split_ifs
    · exact p.apply_ne_top a
    · simp

theorem mass_bind {α β : Type} [Fintype α] (p : PMF α) (k : α → PMF β) (b : β) :
    mass (p.bind k) b = ∑ a, mass p a * mass (k a) b := by
  unfold mass
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [ENNReal.toReal_mul]
  · intro a _
    exact ENNReal.mul_ne_top (p.apply_ne_top a) ((k a).apply_ne_top b)

theorem sum_map {α β : Type} [Fintype α] [Fintype β] (p : PMF α) (f : α → β) (g : β → ℝ) :
    ∑ b, mass (p.map f) b * g b = ∑ a, mass p a * g (f a) := by
  simp_rw [mass_map, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem sum_bind {α β : Type} [Fintype α] [Fintype β] (p : PMF α) (k : α → PMF β)
    (g : β → ℝ) :
    ∑ b, mass (p.bind k) b * g b = ∑ a, mass p a * ∑ b, mass (k a) b * g b := by
  simp_rw [mass_bind, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- expectation against an ordered convolution on a finite group. -/
theorem sum_convolution {G : Type} [Group G] [Fintype G] (P Q : PMF G) (g : G → ℝ) :
    ∑ x, mass (CaiZhuInfo.Matrix.convolution P Q) x * g x =
      ∑ a, mass P a * ∑ b, mass Q b * g (a * b) := by
  unfold CaiZhuInfo.Matrix.convolution
  rw [sum_bind]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_map]

theorem poisson_hasSum (rate r : ℝ) :
    HasSum (fun k : ℕ => poissonWeight rate k * r ^ k) (Real.exp (rate * (r - 1))) := by
  have h := (show HasSum (fun n : ℕ => (rate * r) ^ n / (n.factorial : ℝ)) (Real.exp (rate * r)) by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _).mul_left (Real.exp (-rate))
  have e : Real.exp (rate * (r - 1)) = Real.exp (-rate) * Real.exp (rate * r) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  have hf : (fun k : ℕ => poissonWeight rate k * r ^ k) =
      (fun i : ℕ => Real.exp (-rate) * ((rate * r) ^ i / ↑i.factorial)) := by
    funext k
    unfold poissonWeight
    rw [mul_pow]; ring
  rw [hf]; exact h

theorem poisson_summable (rate r : ℝ) :
    Summable (fun k : ℕ => poissonWeight rate k * r ^ k) := (poisson_hasSum rate r).summable

theorem poisson_tsum (rate r : ℝ) :
    ∑' k : ℕ, poissonWeight rate k * r ^ k = Real.exp (rate * (r - 1)) :=
  (poisson_hasSum rate r).tsum_eq

theorem poisson_tsum_one (rate : ℝ) : ∑' k : ℕ, poissonWeight rate k = 1 := by
  have := poisson_tsum rate 1
  simpa using this

theorem poissonWeight_nonneg (rate : ℝ) (hr : 0 ≤ rate) (k : ℕ) : 0 ≤ poissonWeight rate k := by
  unfold poissonWeight; positivity

theorem poisson_summable_one (rate : ℝ) : Summable (fun k : ℕ => poissonWeight rate k) := by
  simpa using poisson_summable rate 1


variable {F : Type} [Field F] [Fintype F] {m : ℕ}

abbrev GW (F : Type) (m : ℕ) := Multiplicative (Vec F m × F)

def ell (x : Vec F m) (w : GW F m) : F :=
  innerProduct x (Multiplicative.toAdd w).1 + (Multiplicative.toAdd w).2

theorem ip_add (x u v : Vec F m) : innerProduct x (u + v) = innerProduct x u + innerProduct x v := by
  unfold innerProduct; simp [mul_add, Finset.sum_add_distrib]

theorem ip_smul (x v : Vec F m) (c : F) : innerProduct x (c • v) = c * innerProduct x v := by
  unfold innerProduct; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring

theorem ell_mul (x : Vec F m) (a b : GW F m) : ell x (a * b) = ell x a + ell x b := by
  unfold ell; rw [toAdd_mul, Prod.fst_add, Prod.snd_add, ip_add]; ring

theorem ell_one (x : Vec F m) : ell x (1 : GW F m) = 0 := by
  unfold ell; simp [innerProduct]

theorem card_nz : ((Finset.univ.filter fun t : F => t ≠ 0).card : ℝ) = (Fintype.card F : ℝ) - 1 := by
  rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Nat.cast_sub Fintype.card_pos]
  simp

theorem nz_nonempty : (Finset.univ.filter fun t : F => t ≠ 0).Nonempty := ⟨1, by simp⟩

theorem card_gt_one : (1 : ℝ) < (Fintype.card F : ℝ) := by
  exact_mod_cast Fintype.one_lt_card

/-- law of `Z = T (Y, -φ Y)`, `T` uniform on `F^*`. -/
noncomputable def nu (q : PMF (Vec F m)) (φ : Vec F m → F) : PMF (GW F m) :=
  (PMF.uniformOfFinset (Finset.univ.filter fun t : F => t ≠ 0) nz_nonempty).bind
    (fun t => q.map (fun y => Multiplicative.ofAdd (t • y, -(t * φ y))))

theorem mass_unif_nz (t : F) :
    mass (PMF.uniformOfFinset (Finset.univ.filter fun t : F => t ≠ 0) nz_nonempty) t =
      if t ≠ 0 then 1 / ((Fintype.card F : ℝ) - 1) else 0 := by
  unfold mass
  rw [PMF.uniformOfFinset_apply]
  by_cases ht : t = 0
  · simp [ht]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, ht, not_false_eq_true,
      if_true]
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, card_nz, one_div]

theorem nu_sum (q : PMF (Vec F m)) (φ : Vec F m → F) (g : GW F m → ℝ) :
    ∑ w, mass (nu q φ) w * g w = ∑ t : F, (if t ≠ 0 then 1 / ((Fintype.card F : ℝ) - 1) else 0) *
      ∑ y, mass q y * g (Multiplicative.ofAdd (t • y, -(t * φ y))) := by
  unfold nu
  rw [sum_bind]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mass_unif_nz, sum_map]

theorem count_t (b a : F) :
    (∑ t : F, (if t ≠ 0 then 1 / ((Fintype.card F : ℝ) - 1) else 0) *
        (if t * b = a then (1 : ℝ) else 0)) =
      if a = 0 then (if b = 0 then 1 else 0) else
        (if b = 0 then 0 else 1 / ((Fintype.card F : ℝ) - 1)) := by
  have hQ : (Fintype.card F : ℝ) - 1 ≠ 0 := by linarith [card_gt_one (F := F)]
  by_cases hb : b = 0
  · subst hb
    by_cases ha : a = 0
    · subst ha
      simp only [mul_zero, if_true, mul_one]
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      have := card_nz (F := F)
      simp only [ne_eq] at this ⊢
      rw [this]; field_simp
    · have h0 : ¬ (0:F) = a := fun h => ha h.symm
      simp [h0, ha]
  · have key : ∀ t : F, (if t ≠ 0 then 1 / ((Fintype.card F : ℝ) - 1) else 0) *
        (if t * b = a then (1 : ℝ) else 0) =
        if t = a / b then (if a = 0 then 0 else 1 / ((Fintype.card F : ℝ) - 1)) else 0 := by
      intro t
      by_cases ht : t = a / b
      · subst ht
        by_cases ha : a = 0
        · simp [ha]
        · simp [ha, hb]
      · have : t * b ≠ a := by
          intro h; apply ht; field_simp; exact h
        simp [ht, this]
    simp_rw [key]
    rw [Finset.sum_ite_eq']
    simp [hb]

/-- success probability `z(x) = Pr[x·Y = φ(Y)]`. -/
noncomputable def zsucc (q : PMF (Vec F m)) (φ : Vec F m → F) (x : Vec F m) : ℝ :=
  ∑ y, mass q y * (if innerProduct x y = φ y then 1 else 0)

theorem nu_scalar (q : PMF (Vec F m)) (φ : Vec F m → F) (x : Vec F m) (a : F) :
    ∑ w, mass (nu q φ) w * (if ell x w = a then (1 : ℝ) else 0) =
      if a = 0 then zsucc q φ x else (1 - zsucc q φ x) / ((Fintype.card F : ℝ) - 1) := by
  rw [nu_sum]
  have hell : ∀ (t : F) (y : Vec F m), ell x (Multiplicative.ofAdd (t • y, -(t * φ y))) =
      t * (innerProduct x y - φ y) := by
    intro t y; unfold ell; simp [ip_smul]; ring
  simp_rw [hell, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ y, ∑ t : F, (if t ≠ 0 then 1 / ((Fintype.card F : ℝ) - 1) else 0) *
      (mass q y * (if t * (innerProduct x y - φ y) = a then (1 : ℝ) else 0)) =
      mass q y * ∑ t : F, (if t ≠ 0 then 1 / ((Fintype.card F : ℝ) - 1) else 0) *
        (if t * (innerProduct x y - φ y) = a then (1 : ℝ) else 0) := by
    intro y; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
  simp_rw [this, count_t]
  unfold zsucc
  have hsum := sum_mass q
  by_cases ha : a = 0
  · simp only [ha, if_true]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [sub_eq_zero]
  · simp only [ha, if_false]
    have : ∀ y, mass q y * (if innerProduct x y - φ y = 0 then (0:ℝ) else
        1 / ((Fintype.card F : ℝ) - 1)) =
        (mass q y - mass q y * (if innerProduct x y = φ y then 1 else 0)) /
          ((Fintype.card F : ℝ) - 1) := by
      intro y
      by_cases h : innerProduct x y = φ y
      · simp [h]
      · simp [h, sub_eq_zero]; ring
    simp_rw [this]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hsum]


noncomputable def Ak (q : PMF (Vec F m)) (φ : Vec F m → F) (k : ℕ) (x : Vec F m) : ℝ :=
  ∑ w, mass (CaiZhuInfo.Matrix.convolutionPower (nu q φ) k) w * (if ell x w = 0 then (1:ℝ) else 0)

theorem Ak_zero (q : PMF (Vec F m)) (φ : Vec F m → F) (x : Vec F m) : Ak q φ 0 x = 1 := by
  unfold Ak CaiZhuInfo.Matrix.convolutionPower
  rw [Finset.sum_eq_single (1 : GW F m)]
  · simp [mass, ell_one]
  · intro b _ hb
    simp [mass, PMF.pure_apply, hb]
  · simp

theorem Ak_succ (q : PMF (Vec F m)) (φ : Vec F m → F) (k : ℕ) (x : Vec F m) :
    Ak q φ (k + 1) x = Ak q φ k x * zsucc q φ x +
      (1 - Ak q φ k x) * ((1 - zsucc q φ x) / ((Fintype.card F : ℝ) - 1)) := by
  have hrec : CaiZhuInfo.Matrix.convolutionPower (nu q φ) (k + 1) =
      CaiZhuInfo.Matrix.convolution (CaiZhuInfo.Matrix.convolutionPower (nu q φ) k) (nu q φ) := rfl
  unfold Ak
  rw [hrec, sum_convolution]
  have inner : ∀ a : GW F m, ∑ b, mass (nu q φ) b * (if ell x (a * b) = 0 then (1:ℝ) else 0) =
      (if ell x a = 0 then (1:ℝ) else 0) * zsucc q φ x +
        (1 - (if ell x a = 0 then (1:ℝ) else 0)) *
          ((1 - zsucc q φ x) / ((Fintype.card F : ℝ) - 1)) := by
    intro a
    have : ∀ b, (if ell x (a * b) = 0 then (1:ℝ) else 0) = (if ell x b = -ell x a then 1 else 0) := by
      intro b; rw [ell_mul]
      congr 1; apply propext; constructor <;> intro h <;> linear_combination h
    simp_rw [this, nu_scalar]
    by_cases h : ell x a = 0
    · simp [h]
    · simp [h]
  simp_rw [inner, mul_add, Finset.sum_add_distrib]
  have h1 := sum_mass (CaiZhuInfo.Matrix.convolutionPower (nu q φ) k)
  have e1 : ∑ a, mass (CaiZhuInfo.Matrix.convolutionPower (nu q φ) k) a *
      ((if ell x a = 0 then (1:ℝ) else 0) * zsucc q φ x) =
      (∑ a, mass (CaiZhuInfo.Matrix.convolutionPower (nu q φ) k) a *
        (if ell x a = 0 then (1:ℝ) else 0)) * zsucc q φ x := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
  have e2 : ∑ a, mass (CaiZhuInfo.Matrix.convolutionPower (nu q φ) k) a *
      ((1 - (if ell x a = 0 then (1:ℝ) else 0)) *
        ((1 - zsucc q φ x) / ((Fintype.card F : ℝ) - 1))) =
      (1 - ∑ a, mass (CaiZhuInfo.Matrix.convolutionPower (nu q φ) k) a *
        (if ell x a = 0 then (1:ℝ) else 0)) * ((1 - zsucc q φ x) / ((Fintype.card F : ℝ) - 1)) := by
    set S := ∑ a, mass (CaiZhuInfo.Matrix.convolutionPower (nu q φ) k) a *
        (if ell x a = 0 then (1:ℝ) else 0) with hS
    set c := (1 - zsucc q φ x) / ((Fintype.card F : ℝ) - 1)
    have : (1 - S) * c = (∑ a, mass (CaiZhuInfo.Matrix.convolutionPower (nu q φ) k) a - S) * c := by
      rw [h1]
    rw [this, hS, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [e1, e2]

noncomputable def Rsc (q : PMF (Vec F m)) (φ : Vec F m → F) (x : Vec F m) : ℝ :=
  ((Fintype.card F : ℝ) * zsucc q φ x - 1) / ((Fintype.card F : ℝ) - 1)

theorem Ak_closed (q : PMF (Vec F m)) (φ : Vec F m → F) (k : ℕ) (x : Vec F m) :
    Ak q φ k x = (1 + ((Fintype.card F : ℝ) - 1) * Rsc q φ x ^ k) / (Fintype.card F : ℝ) := by
  have hQ1 : (Fintype.card F : ℝ) - 1 ≠ 0 := by linarith [card_gt_one (F := F)]
  have hQ : (Fintype.card F : ℝ) ≠ 0 := by linarith [card_gt_one (F := F)]
  induction k with
  | zero => rw [Ak_zero]; field_simp; ring
  | succ k ih =>
    rw [Ak_succ, ih, pow_succ]
    unfold Rsc
    field_simp
    ring

theorem summable_pw_mul (rate : ℝ) (hr : 0 ≤ rate) (c : ℕ → ℝ) (B : ℝ) (hc : ∀ k, |c k| ≤ B) :
    Summable (fun k => poissonWeight rate k * c k) := by
  refine Summable.of_norm_bounded ((poisson_summable_one rate).mul_right B) ?_
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonWeight_nonneg rate hr k)]
  exact mul_le_mul_of_nonneg_left (hc k) (poissonWeight_nonneg rate hr k)

theorem PS_sum (Q : PMF (GW F m)) (rate : ℝ) (hr : 0 ≤ rate) (g : GW F m → ℝ) :
    ∑ w, compoundPoissonPoint Q rate w * g w =
      ∑' k, poissonWeight rate k * ∑ w, mass (CaiZhuInfo.Matrix.convolutionPower Q k) w * g w := by
  unfold compoundPoissonPoint
  simp_rw [← tsum_mul_right]
  rw [← Summable.tsum_finsetSum]
  · refine tsum_congr fun k => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by ring
  · intro w _
    have := summable_pw_mul rate hr
      (fun k => mass (CaiZhuInfo.Matrix.convolutionPower Q k) w * g w) |g w| (fun k => by
        rw [abs_mul, abs_of_nonneg (mass_nonneg _ _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (mass_le_one _ _))
    refine this.congr fun k => by ring

theorem PS_nonneg (Q : PMF (GW F m)) (rate : ℝ) (hr : 0 ≤ rate) (w : GW F m) :
    0 ≤ compoundPoissonPoint Q rate w := by
  unfold compoundPoissonPoint
  exact tsum_nonneg fun k => mul_nonneg (poissonWeight_nonneg rate hr k) (mass_nonneg _ _)

theorem PS_total (Q : PMF (GW F m)) (rate : ℝ) (hr : 0 ≤ rate) :
    ∑ w, compoundPoissonPoint Q rate w = 1 := by
  have := PS_sum Q rate hr (fun _ => 1)
  simp only [mul_one] at this
  rw [this]
  simp_rw [sum_mass, mul_one]
  exact poisson_tsum_one rate

theorem AS_formula (q : PMF (Vec F m)) (φ : Vec F m → F) (rate : ℝ) (hr : 0 ≤ rate)
    (x : Vec F m) :
    ∑ w, compoundPoissonPoint (nu q φ) rate w * (if ell x w = 0 then (1:ℝ) else 0) =
      (1 + ((Fintype.card F : ℝ) - 1) * Real.exp (rate * (Rsc q φ x - 1))) /
        (Fintype.card F : ℝ) := by
  rw [PS_sum _ rate hr]
  have : ∀ k, poissonWeight rate k * ∑ w, mass (CaiZhuInfo.Matrix.convolutionPower (nu q φ) k) w *
      (if ell x w = 0 then (1:ℝ) else 0) =
      (poissonWeight rate k + ((Fintype.card F : ℝ) - 1) *
        (poissonWeight rate k * Rsc q φ x ^ k)) / (Fintype.card F : ℝ) := by
    intro k
    rw [show (∑ w, mass (CaiZhuInfo.Matrix.convolutionPower (nu q φ) k) w *
      (if ell x w = 0 then (1:ℝ) else 0)) = Ak q φ k x from rfl, Ak_closed]
    ring
  simp_rw [this]
  rw [tsum_div_const, Summable.tsum_add (poisson_summable_one rate)
    ((poisson_summable rate _).mul_left _), tsum_mul_left, poisson_tsum, poisson_tsum_one]


theorem card_vec : (Fintype.card (Vec F m) : ℝ) = (Fintype.card F : ℝ) ^ m := by
  simp [Vec]

theorem fiber_const (v : Vec F m) (hv : v ≠ 0) (c c' : F) :
    (∑ x : Vec F m, if innerProduct x v = c then (1:ℝ) else 0) =
      ∑ x : Vec F m, if innerProduct x v = c' then (1:ℝ) else 0 := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  set d : F := (c - c') / v i
  have hshift : ∀ x : Vec F m, innerProduct (x + d • Pi.single i 1) v = innerProduct x v + d * v i := by
    intro x
    unfold innerProduct
    simp [add_mul, Finset.sum_add_distrib, Pi.single_apply]
  rw [← Equiv.sum_comp (Equiv.addRight (d • Pi.single i (1:F)))]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Equiv.coe_addRight, hshift]
  have : innerProduct x v + d * v i = c ↔ innerProduct x v = c' := by
    simp only [d, div_mul_cancel₀ _ hi]; constructor <;> intro h <;> linear_combination h
  simp only [this]

theorem fiber_card (v : Vec F m) (hv : v ≠ 0) (c : F) :
    (Fintype.card F : ℝ) * (∑ x : Vec F m, if innerProduct x v = c then (1:ℝ) else 0) =
      (Fintype.card F : ℝ) ^ m := by
  have : (Fintype.card F : ℝ) * (∑ x : Vec F m, if innerProduct x v = c then (1:ℝ) else 0) =
      ∑ c' : F, ∑ x : Vec F m, if innerProduct x v = c' then (1:ℝ) else 0 := by
    rw [Finset.sum_congr rfl fun c' _ => fiber_const v hv c' c]
    simp
  rw [this, Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  exact card_vec

theorem count_ell (w : GW F m) :
    (Fintype.card F : ℝ) * (∑ x : Vec F m, if ell x w = 0 then (1:ℝ) else 0) -
        (Fintype.card F : ℝ) ^ m ≤
      if w = 1 then ((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ m else 0 := by
  have hQ0 : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ m := by positivity
  by_cases h1 : (Multiplicative.toAdd w).1 = 0
  · by_cases h2 : (Multiplicative.toAdd w).2 = 0
    · have hw : w = 1 := by
        have : Multiplicative.toAdd w = 0 := Prod.ext h1 h2
        simpa using congrArg Multiplicative.ofAdd this
      subst hw
      simp only [ell_one, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [card_vec]; ring_nf; exact le_refl _
    · have hw : w ≠ 1 := by
        intro hw; apply h2; subst hw; rfl
      have : ∀ x : Vec F m, ell x w ≠ 0 := by
        intro x; unfold ell; rw [h1]; simpa [innerProduct] using h2
      simp [this, hw, hQ0]
  · have hw : w ≠ 1 := by
      intro hw; apply h1; subst hw; rfl
    have : ∀ x : Vec F m, (ell x w = 0) ↔
        innerProduct x (Multiplicative.toAdd w).1 = -(Multiplicative.toAdd w).2 := by
      intro x; unfold ell; constructor <;> intro h <;> linear_combination h
    simp only [this, hw, if_false]
    rw [fiber_card _ h1]; simp

theorem sum_exp_le (q : PMF (Vec F m)) (φ : Vec F m → F) (rate : ℝ) (hr : 0 ≤ rate) :
    ∑ x : Vec F m, Real.exp (rate * (Rsc q φ x - 1)) ≤
      (Fintype.card F : ℝ) ^ m * compoundPoissonPoint (nu q φ) rate 1 := by
  have hQ1 : 0 < (Fintype.card F : ℝ) - 1 := by linarith [card_gt_one (F := F)]
  have hQ : (Fintype.card F : ℝ) ≠ 0 := by linarith [card_gt_one (F := F)]
  set P := compoundPoissonPoint (nu q φ) rate
  have hx : ∀ x, ((Fintype.card F : ℝ) - 1) * Real.exp (rate * (Rsc q φ x - 1)) =
      ∑ w, P w * ((Fintype.card F : ℝ) * (if ell x w = 0 then (1:ℝ) else 0) - 1) := by
    intro x
    have h := AS_formula q φ rate hr x
    have ht : ∑ w, P w = 1 := PS_total (nu q φ) rate hr
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_one]
    rw [ht]
    have : ∑ w, P w * ((Fintype.card F : ℝ) * (if ell x w = 0 then (1:ℝ) else 0)) =
        (Fintype.card F : ℝ) * ∑ w, P w * (if ell x w = 0 then (1:ℝ) else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by ring
    rw [this, h]; field_simp; ring
  have key : ((Fintype.card F : ℝ) - 1) * ∑ x : Vec F m, Real.exp (rate * (Rsc q φ x - 1)) ≤
      ((Fintype.card F : ℝ) - 1) * ((Fintype.card F : ℝ) ^ m * P 1) := by
    rw [Finset.mul_sum]
    simp_rw [hx]
    rw [Finset.sum_comm]
    have : ∀ w, ∑ x : Vec F m, P w * ((Fintype.card F : ℝ) * (if ell x w = 0 then (1:ℝ) else 0) - 1)
        = P w * ((Fintype.card F : ℝ) * (∑ x : Vec F m, if ell x w = 0 then (1:ℝ) else 0) -
          (Fintype.card F : ℝ) ^ m) := by
      intro w
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [card_vec]
    simp_rw [this]
    calc ∑ w, P w * ((Fintype.card F : ℝ) * (∑ x : Vec F m, if ell x w = 0 then (1:ℝ) else 0) -
          (Fintype.card F : ℝ) ^ m)
        ≤ ∑ w, P w * (if w = 1 then ((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ m else 0) :=
          Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (count_ell w) (PS_nonneg _ rate hr w)
      _ = ((Fintype.card F : ℝ) - 1) * ((Fintype.card F : ℝ) ^ m * P 1) := by
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]; ring
  exact le_of_mul_le_mul_left key hQ1


theorem Rsc_eq_score (q : PMF (Vec F m)) (φ : Vec F m → F) (x : Vec F m) :
    predictionScore q φ x = Rsc q φ x := by
  have hQ1 : (Fintype.card F : ℝ) - 1 ≠ 0 := by linarith [card_gt_one (F := F)]
  unfold predictionScore Rsc mean
  have : ∑ y, mass q y * (if innerProduct x y = φ y then (0:ℝ) else 1) = 1 - zsucc q φ x := by
    unfold zsucc
    have h1 := sum_mass q
    calc ∑ y, mass q y * (if innerProduct x y = φ y then (0:ℝ) else 1)
        = ∑ y, (mass q y - mass q y * (if innerProduct x y = φ y then (1:ℝ) else 0)) :=
          Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      _ = 1 - ∑ y, mass q y * (if innerProduct x y = φ y then (1:ℝ) else 0) := by
          rw [Finset.sum_sub_distrib, h1]
  rw [this]; field_simp; ring

/-! ### homogeneous optimal predictor -/

theorem ivm_eq (p : PMF (Vec F m)) (y : Vec F m) (a : F) :
    innerValueMass p y a = ∑ x, if a = innerProduct x y then mass p x else 0 := by
  unfold innerValueMass; rw [mass_map]

theorem ivm_smul (p : PMF (Vec F m)) (r : Vec F m) (c : F) (hc : c ≠ 0) (a : F) :
    innerValueMass p (c • r) a = innerValueMass p r (c⁻¹ * a) := by
  rw [ivm_eq, ivm_eq]
  refine Finset.sum_congr rfl fun x _ => ?_
  have : innerProduct x (c • r) = c * innerProduct x r := by
    unfold innerProduct; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    simp; ring
  rw [this]
  have : (a = c * innerProduct x r) ↔ (c⁻¹ * a = innerProduct x r) := by
    constructor
    · intro h; rw [h, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    · intro h; rw [← h, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  simp only [this]

theorem ivm_zero (p : PMF (Vec F m)) (a : F) :
    innerValueMass p 0 a = if a = 0 then 1 else 0 := by
  rw [ivm_eq]
  have : ∀ x : Vec F m, innerProduct x 0 = 0 := fun x => by simp [innerProduct]
  simp only [this]
  split_ifs
  · exact sum_mass p
  · simp

noncomputable def best (p : PMF (Vec F m)) (r : Vec F m) : F :=
  Classical.choose (Finset.exists_max_image Finset.univ (innerValueMass p r) Finset.univ_nonempty)

theorem best_spec (p : PMF (Vec F m)) (r : Vec F m) (a : F) :
    innerValueMass p r a ≤ innerValueMass p r (best p r) :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ (innerValueMass p r)
    Finset.univ_nonempty)).2 a (Finset.mem_univ a)

noncomputable def rep (y : Vec F m) : Vec F m :=
  @Quotient.out _ (MulAction.orbitRel Fˣ (Vec F m)) (Quotient.mk (MulAction.orbitRel Fˣ (Vec F m)) y)

theorem rep_rel (y : Vec F m) : ∃ c : F, c ≠ 0 ∧ y = c • rep y := by
  have h := @Quotient.mk_out _ (MulAction.orbitRel Fˣ (Vec F m)) y
  have h2 : rep y ∈ MulAction.orbit Fˣ y := h
  obtain ⟨u, hu⟩ := h2
  have hu : u • y = rep y := hu
  refine ⟨((u⁻¹ : Fˣ) : F), Units.ne_zero _, ?_⟩
  rw [← hu, Units.smul_def, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

theorem rep_smul (y : Vec F m) (t : F) (ht : t ≠ 0) : rep (t • y) = rep y := by
  unfold rep
  congr 1
  apply Quotient.sound
  show t • y ∈ MulAction.orbit Fˣ y
  exact ⟨Units.mk0 t ht, rfl⟩

noncomputable def scale (y : Vec F m) : F := Classical.choose (rep_rel y)

theorem scale_spec (y : Vec F m) : scale y ≠ 0 ∧ y = scale y • rep y :=
  Classical.choose_spec (rep_rel y)

noncomputable def phiH (p : PMF (Vec F m)) (y : Vec F m) : F :=
  if y = 0 then 0 else scale y * best p (rep y)

theorem phiH_homog (p : PMF (Vec F m)) (t : F) (y : Vec F m) :
    phiH p (t • y) = t * phiH p y := by
  by_cases ht : t = 0
  · subst ht; simp [phiH]
  by_cases hy : y = 0
  · subst hy; simp [phiH]
  have hty : t • y ≠ 0 := smul_ne_zero ht hy
  unfold phiH
  rw [if_neg hty, if_neg hy, rep_smul y t ht]
  have hr : rep y ≠ 0 := by
    intro h; apply hy; rw [(scale_spec y).2, h, smul_zero]
  have e : scale (t • y) • rep y = (t * scale y) • rep y := by
    rw [← smul_smul, ← (scale_spec y).2]
    have := (scale_spec (t • y)).2
    rw [rep_smul y t ht] at this
    exact this.symm
  have := smul_left_injective F hr e
  rw [this]; ring

theorem phiH_opt (p : PMF (Vec F m)) : OptimalPredictor p (phiH p) := by
  intro y a
  by_cases hy : y = 0
  · subst hy
    simp only [phiH, if_true, ivm_zero]
    split_ifs <;> norm_num
  · obtain ⟨hc, hyc⟩ := scale_spec y
    have hphi : phiH p y = scale y * best p (rep y) := by simp [phiH, hy]
    have key : ∀ b, innerValueMass p y b = innerValueMass p (rep y) ((scale y)⁻¹ * b) := by
      intro b
      have : innerValueMass p y b = innerValueMass p (scale y • rep y) b := by rw [← hyc]
      rw [this, ivm_smul p _ _ hc]
    rw [hphi, key, key, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    exact best_spec p _ _


/-! ### the law of `Z` for a homogeneous predictor -/

noncomputable def rho (q : PMF (Vec F m)) (v : Vec F m) : ℝ :=
  ∑ t : F, (if t ≠ 0 then 1 / ((Fintype.card F : ℝ) - 1) else 0) * mass q (t⁻¹ • v)

theorem nu_mass (q : PMF (Vec F m)) (φ : Vec F m → F) (hφ : ∀ (t : F) y, φ (t • y) = t * φ y)
    (v : Vec F m) (b : F) :
    mass (nu q φ) (Multiplicative.ofAdd (v, b)) = if b = -φ v then rho q v else 0 := by
  unfold nu
  rw [mass_bind]
  have : ∀ t : F, mass (PMF.uniformOfFinset (Finset.univ.filter fun t : F => t ≠ 0) nz_nonempty) t *
      mass (q.map (fun y => Multiplicative.ofAdd (t • y, -(t * φ y)))) (Multiplicative.ofAdd (v, b)) =
      (if b = -φ v then (if t ≠ 0 then 1 / ((Fintype.card F : ℝ) - 1) else 0) * mass q (t⁻¹ • v)
        else 0) := by
    intro t
    rw [mass_unif_nz, mass_map]
    by_cases ht : t = 0
    · simp [ht]
    · simp only [ne_eq, ht, not_false_eq_true, if_true]
      have hc : ∀ y : Vec F m, (Multiplicative.ofAdd (v, b) =
          Multiplicative.ofAdd (t • y, -(t * φ y))) ↔ (y = t⁻¹ • v ∧ b = -φ v) := by
        intro y
        rw [← hφ t y]
        constructor
        · intro h
          have h' := congrArg Multiplicative.toAdd h
          simp only [toAdd_ofAdd, Prod.mk.injEq] at h'
          obtain ⟨h1, h2⟩ := h'
          refine ⟨?_, ?_⟩
          · rw [h1, smul_smul, inv_mul_cancel₀ ht, one_smul]
          · rw [h2, h1]
        · rintro ⟨h1, h2⟩
          subst h1
          rw [smul_smul, mul_inv_cancel₀ ht, one_smul, h2]
      simp only [hc]
      by_cases hb : b = -φ v
      · simp only [hb, and_true, if_true]
        rw [Finset.sum_ite_eq']; simp
      · simp [hb]
  simp_rw [this]
  unfold rho
  split_ifs <;> simp

theorem entropy_eq {α : Type} [Fintype α] (f : α → ℝ) :
    FuchsVdGraaf.entropy f = (∑ a, Real.negMulLog (f a)) / Real.log 2 := by
  unfold FuchsVdGraaf.entropy
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold Real.negMulLog Real.logb; ring

theorem supportedEntropy_eq {G : Type} [Fintype G] (Q : PMF G) (hQ : Q.support.Finite) :
    supportedEntropy Q hQ = (∑ w, Real.negMulLog (mass Q w)) / Real.log 2 := by
  unfold supportedEntropy
  letI := hQ.fintype
  rw [entropy_eq]
  congr 1
  rw [← @Finset.sum_subtype G ℝ _ (fun w => w ∈ Q.support) hQ.fintype
    (Finset.univ.filter fun w => w ∈ Q.support) (fun w => by simp)
    (fun w => Real.negMulLog (mass Q w))]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs with h
  · rfl
  · have : Q w = 0 := by simpa [PMF.mem_support_iff] using h
    simp [mass, this]

theorem rho_weights_sum : ∑ t : F, (if t ≠ 0 then 1 / ((Fintype.card F : ℝ) - 1) else 0) = 1 := by
  have := sum_mass (PMF.uniformOfFinset (Finset.univ.filter fun t : F => t ≠ 0) nz_nonempty)
  simp_rw [mass_unif_nz] at this
  exact this

theorem entropy_le_nu (q : PMF (Vec F m)) (φ : Vec F m → F) (hφ : ∀ (t : F) y, φ (t • y) = t * φ y) :
    ∑ y, Real.negMulLog (mass q y) ≤ ∑ w, Real.negMulLog (mass (nu q φ) w) := by
  rw [← Equiv.sum_comp Multiplicative.ofAdd, Fintype.sum_prod_type]
  simp_rw [nu_mass q φ hφ, apply_ite Real.negMulLog, Real.negMulLog_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  -- Jensen
  have hJ : ∀ v : Vec F m, ∑ t : F, (if t ≠ 0 then 1 / ((Fintype.card F : ℝ) - 1) else 0) *
      Real.negMulLog (mass q (t⁻¹ • v)) ≤ Real.negMulLog (rho q v) := by
    intro v
    have hQ1 : 0 < (Fintype.card F : ℝ) - 1 := by linarith [card_gt_one (F := F)]
    have := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
      (w := fun t : F => if t ≠ 0 then 1 / ((Fintype.card F : ℝ) - 1) else 0)
      (p := fun t : F => mass q (t⁻¹ • v))
      (fun t _ => by split_ifs <;> positivity) rho_weights_sum
      (fun t _ => Set.mem_Ici.2 (mass_nonneg _ _))
    simpa [smul_eq_mul, rho] using this
  refine le_trans ?_ (Finset.sum_le_sum fun v _ => hJ v)
  rw [Finset.sum_comm]
  have hre : ∀ t : F, ∑ v : Vec F m, (if t ≠ 0 then 1 / ((Fintype.card F : ℝ) - 1) else 0) *
      Real.negMulLog (mass q (t⁻¹ • v)) =
      (if t ≠ 0 then 1 / ((Fintype.card F : ℝ) - 1) else 0) * ∑ y, Real.negMulLog (mass q y) := by
    intro t
    rw [← Finset.mul_sum]
    by_cases ht : t = 0
    · simp [ht]
    · congr 1
      exact Fintype.sum_bijective (fun v : Vec F m => t⁻¹ • v)
        (MulAction.bijective (Units.mk0 t⁻¹ (inv_ne_zero ht)))
        _ _ (fun v => rfl)
  simp_rw [hre]
  rw [← Finset.sum_mul, rho_weights_sum, one_mul]

theorem nu_support_card (q : PMF (Vec F m)) (φ : Vec F m → F)
    (hφ : ∀ (t : F) y, φ (t • y) = t * φ y) (hQ : (nu q φ).support.Finite) :
    hQ.toFinset.card ≤ Fintype.card F ^ m := by
  have hsub : hQ.toFinset ⊆ Finset.univ.image
      (fun v : Vec F m => Multiplicative.ofAdd (v, -φ v)) := by
    intro w hw
    rw [Set.Finite.mem_toFinset, PMF.mem_support_iff] at hw
    rw [Finset.mem_image]
    refine ⟨(Multiplicative.toAdd w).1, Finset.mem_univ _, ?_⟩
    by_contra hne
    apply hw
    have hm := nu_mass q φ hφ (Multiplicative.toAdd w).1 (Multiplicative.toAdd w).2
    have hb : (Multiplicative.toAdd w).2 ≠ -φ (Multiplicative.toAdd w).1 := by
      intro hb; apply hne
      rw [← hb]; rfl
    rw [if_neg hb] at hm
    have hm' : mass (nu q φ) w = 0 := by simpa using hm
    unfold mass at hm'
    rcases (ENNReal.toReal_eq_zero_iff _).1 hm' with h | h
    · exact h
    · exact absurd h (PMF.apply_ne_top _ _)
  calc hQ.toFinset.card ≤ (Finset.univ.image
      (fun v : Vec F m => Multiplicative.ofAdd (v, -φ v))).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Vec F m)).card := Finset.card_image_le
    _ = Fintype.card F ^ m := by simp [Vec]

theorem negMulLog_small_support {G : Type} [Fintype G] (Q : PMF G) (hQ : Q.support.Finite)
    (hs : hQ.toFinset.card ≤ 1) : ∑ w, Real.negMulLog (mass Q w) = 0 := by
  refine Finset.sum_eq_zero fun w _ => ?_
  by_cases hw : Q w = 0
  · simp [mass, hw]
  · have hmem : w ∈ hQ.toFinset := by simpa [PMF.mem_support_iff] using hw
    have hone : mass Q w = 1 := by
      rw [← sum_mass Q, Finset.sum_eq_single w]
      · intro b _ hb
        have : b ∉ hQ.toFinset := by
          intro hb'
          exact hb (Finset.card_le_one.1 hs b hb' w hmem)
        have : Q b = 0 := by simpa [PMF.mem_support_iff] using this
        simp [mass, this]
      · simp
    rw [hone]; simp

end CZ_MOM

open CaiZhuInfo.Matrix CZ_MOM in
theorem solution {F : Type} [Field F] [Fintype F]
    (m : ℕ) (hm : 0 < m) (p q : PMF (Vec F m)) :
    ∃ φ : Vec F m → F, OptimalPredictor p φ ∧
      logTwo (mean (uniformLaw (Vec F m)) (fun u =>
        (2 : ℝ) ^ ((m : ℝ) * logTwo (Fintype.card F) * predictionScore q φ u))) ≤
      uniformDivergence q + c₀ := by
  refine ⟨phiH p, phiH_opt p, ?_⟩
  have hφ := phiH_homog p
  set φ := phiH p
  set Q : ℝ := (Fintype.card F : ℝ) with hQdef
  have hQ1 : 1 < Q := card_gt_one
  have hQ0 : 0 < Q := by linarith
  set lam : ℝ := (m : ℝ) * Real.log Q with hlam
  have hlam0 : 0 ≤ lam := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hQ1.le)
  set H : ℝ := finiteEntropy q with hH
  have hHq : H = (∑ y, Real.negMulLog (mass q y)) / Real.log 2 := by
    rw [hH]; unfold finiteEntropy; rw [entropy_eq]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- step 1: the mean as a sum of exponentials
  have hmean : mean (uniformLaw (Vec F m)) (fun u =>
      (2 : ℝ) ^ ((m : ℝ) * logTwo (Fintype.card F) * predictionScore q φ u)) =
      ∑ u : Vec F m, Real.exp (lam * (Rsc q φ u - 1)) := by
    unfold mean uniformLaw
    refine Finset.sum_congr rfl fun u _ => ?_
    have hmass : mass (PMF.uniformOfFintype (Vec F m)) u = 1 / Q ^ m := by
      unfold mass
      rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, card_vec, one_div]
    rw [hmass]
    beta_reduce
    rw [Rsc_eq_score, Real.rpow_def_of_pos two_pos]
    have hexp : Real.exp (lam * (Rsc q φ u - 1)) =
        Real.exp (Real.log 2 * ((m : ℝ) * logTwo Q * Rsc q φ u)) / Real.exp lam := by
      rw [← Real.exp_sub]; congr 1
      unfold logTwo Real.logb; rw [hlam]; field_simp
    have hel : Real.exp lam = Q ^ m := by
      rw [hlam, mul_comm, Real.exp_mul, Real.exp_log hQ0, Real.rpow_natCast]
    rw [hexp, hel]; ring
  -- step 2: bound on the compound Poisson point mass
  have hfin : (nu q φ).support.Finite := Set.toFinite _
  have hHnu : H ≤ supportedEntropy (nu q φ) hfin := by
    rw [hHq, supportedEntropy_eq]
    exact div_le_div_of_nonneg_right (entropy_le_nu q φ hφ) hlog2.le
  have hC1 : 1 ≤ C₀ := by
    unfold C₀; have := Real.sqrt_nonneg 2; linarith
  have hPS : compoundPoissonPoint (nu q φ) lam 1 ≤ C₀ * (2 : ℝ) ^ (-H) := by
    by_cases hs : 2 ≤ hfin.toFinset.card
    · obtain ⟨h1, h2⟩ := compound_poisson_bound (nu q φ) hfin hs lam hlam0
      have hle : compoundPoissonPoint (nu q φ) lam 1 ≤
          largestPoint (compoundPoissonPoint (nu q φ) lam) :=
        le_csSup (Set.finite_range _).bddAbove ⟨1, rfl⟩
      have hn : (Nat.log2 hfin.toFinset.card : ℝ) * Real.log 2 ≤ lam := by
        have hs0 : hfin.toFinset.card ≠ 0 := by omega
        have hp : 2 ^ Nat.log2 hfin.toFinset.card ≤ Fintype.card F ^ m := by
          rw [Nat.log2_eq_log_two]
          exact (Nat.pow_log_le_self 2 hs0).trans (nu_support_card q φ hφ hfin)
        have hpR : (2 : ℝ) ^ Nat.log2 hfin.toFinset.card ≤ Q ^ m := by
          rw [hQdef]; exact_mod_cast hp
        have := Real.log_le_log (by positivity) hpR
        rw [Real.log_pow, Real.log_pow] at this
        rw [hlam]; exact this
      have hmax : max ((Nat.log2 hfin.toFinset.card : ℝ) * Real.log 2 - lam) 0 = 0 :=
        max_eq_right (by linarith)
      rw [hmax, Real.exp_zero, mul_one] at h2
      have hr : (2 : ℝ) ^ (-supportedEntropy (nu q φ) hfin) ≤ (2 : ℝ) ^ (-H) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      have hC0 : 0 ≤ C₀ := by linarith
      calc compoundPoissonPoint (nu q φ) lam 1 ≤ _ := hle.trans (h1.trans h2)
        _ ≤ C₀ * (2 : ℝ) ^ (-H) := mul_le_mul_of_nonneg_left hr hC0
    · have hs1 : hfin.toFinset.card ≤ 1 := by omega
      have hH0 : H ≤ 0 := by
        have := hHnu
        rw [supportedEntropy_eq, negMulLog_small_support _ hfin hs1, zero_div] at this
        exact this
      have hP1 : compoundPoissonPoint (nu q φ) lam 1 ≤ 1 := by
        rw [← PS_total (nu q φ) lam hlam0]
        exact Finset.single_le_sum (fun w _ => PS_nonneg _ lam hlam0 w) (Finset.mem_univ _)
      have h2H : 1 ≤ (2 : ℝ) ^ (-H) := Real.one_le_rpow one_le_two (by linarith)
      calc compoundPoissonPoint (nu q φ) lam 1 ≤ 1 := hP1
        _ ≤ C₀ * (2 : ℝ) ^ (-H) := one_le_mul_of_one_le_of_one_le hC1 h2H
  have hsum := sum_exp_le q φ lam hlam0
  have hbound : ∑ u : Vec F m, Real.exp (lam * (Rsc q φ u - 1)) ≤ Q ^ m * (C₀ * (2 : ℝ) ^ (-H)) :=
    hsum.trans (mul_le_mul_of_nonneg_left hPS (by positivity))
  -- step 3: logarithms
  have hpos : 0 < ∑ u : Vec F m, Real.exp (lam * (Rsc q φ u - 1)) :=
    Finset.sum_pos (fun u _ => Real.exp_pos _) Finset.univ_nonempty
  rw [hmean]
  have hlb := Real.logb_le_logb_of_le (b := 2) one_lt_two hpos hbound
  have hC0 : 0 < C₀ := by linarith
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul hC0.ne' (by positivity),
    Real.logb_rpow two_pos (by norm_num)] at hlb
  unfold uniformDivergence c₀
  have hcard : logTwo (Fintype.card (Vec F m) : ℝ) = Real.logb 2 (Q ^ m) := by
    unfold logTwo; rw [card_vec]
  rw [hcard]
  unfold logTwo
  rw [← hH]
  linarith
