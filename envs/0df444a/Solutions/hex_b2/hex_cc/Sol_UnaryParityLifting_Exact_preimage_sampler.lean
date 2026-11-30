-- Prove2me | solution 1 for UnaryParityLifting.Exact.preimage_sampler
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:04:17.290082+00:00
-- url     : https://prove2.me/submissions/15d6da77-9fee-4d0e-80a0-fcc980abbdc7

import Mathlib
import Definitions.hex_d0.hex_d2.Def_UnaryParityLifting_Exact_partialAssignments

open UnaryParityLifting.Exact

namespace SMPAux

variable {m : ℕ}

def tau (W : Fin m → Bool → (Fin m → Bool)) (j : Fin m) (b : Bool) : PartialAssignment m :=
  fun k => if k = j then none else some (W j b k)

def full (y : Fin m → Bool) : PartialAssignment m := fun k => some (y k)

lemma cp_full (y x : Fin m → Bool) :
    completionProbability (full y) x = if x = y then 1 else 0 := by
  unfold completionProbability
  by_cases h : x = y
  · subst h
    rw [if_pos (by intro j b hb; simp [full] at hb; exact hb), if_pos rfl]
    simp [full]
  · rw [if_neg, if_neg h]
    intro hh
    apply h
    funext j
    exact hh j (y j) rfl

lemma cp_tau (W : Fin m → Bool → (Fin m → Bool)) (j : Fin m) (b : Bool) (x : Fin m → Bool) :
    completionProbability (tau W j b) x =
      if (∀ k, k ≠ j → x k = W j b k) then 1 / 2 else 0 := by
  unfold completionProbability
  have hfil : (Finset.univ.filter (fun k => tau W j b k = none)) = {j} := by
    ext k; simp [tau]
  by_cases h : ∀ k, k ≠ j → x k = W j b k
  · rw [if_pos, if_pos h, hfil]
    · simp
    · intro k c hk
      by_cases hkj : k = j
      · simp [tau, hkj] at hk
      · simp [tau, hkj] at hk
        rw [← hk]; exact h k hkj
  · rw [if_neg, if_neg h]
    intro hh
    apply h
    intro k hk
    exact hh k (W j b k) (by simp [tau, hk])

noncomputable def cnt (W : Fin m → Bool → (Fin m → Bool)) (b : Bool) (x : Fin m → Bool) : ℝ :=
  ∑ j, if (∀ k, k ≠ j → x k = W j b k) then 1 else 0

noncomputable def rr (g : (Fin m → Bool) → Bool) (W : Fin m → Bool → (Fin m → Bool))
    (b : Bool) (x : Fin m → Bool) : ℝ :=
  fiberProbability g b x - gadgetDelta g / 2 * cnt W b x

noncomputable def DD (g : (Fin m → Bool) → Bool) : ℝ := 1 - (m : ℝ) * gadgetDelta g

noncomputable def pr (g : (Fin m → Bool) → Bool) (W : Fin m → Bool → (Fin m → Bool))
    (σ : SamplerPair m) : ℝ :=
  (∑ j, gadgetDelta g * (if σ = (tau W j false, tau W j true) then 1 else 0)) +
  ∑ x0, ∑ x1, (if σ = (full x0, full x1) then rr g W false x0 * rr g W true x1 / DD g else 0)

lemma integ (g : (Fin m → Bool) → Bool) (W : Fin m → Bool → (Fin m → Bool))
    (F : SamplerPair m → ℝ) :
    ∑ σ, pr g W σ * F σ =
      (∑ j, gadgetDelta g * F (tau W j false, tau W j true)) +
      ∑ x0, ∑ x1, rr g W false x0 * rr g W true x1 / DD g * F (full x0, full x1) := by
  simp only [pr, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [ite_mul, Finset.sum_ite_eq']
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x0 _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x1 _ => ?_)
    simp [ite_mul, Finset.sum_ite_eq']

section facts
variable (g : (Fin m → Bool) → Bool) (W : Fin m → Bool → (Fin m → Bool))
  (hW : ∀ j b c, g (Function.update (W j b) j c) = b)
include hW

lemma comp_g {j : Fin m} {b : Bool} {x : Fin m → Bool} (h : ∀ k, k ≠ j → x k = W j b k) :
    g x = b := by
  have : x = Function.update (W j b) j (x j) := by
    funext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [Function.update, hk, h k hk]
  rw [this]; exact hW j b (x j)

lemma cnt_zero {b : Bool} {x : Fin m → Bool} (hx : g x ≠ b) : cnt W b x = 0 := by
  unfold cnt
  apply Finset.sum_eq_zero
  intro j _
  rw [if_neg]
  intro h; exact hx (comp_g g W hW h)

omit hW in
lemma cnt_le (b : Bool) (x : Fin m → Bool) : cnt W b x ≤ m := by
  unfold cnt
  calc (∑ j : Fin m, if (∀ k, k ≠ j → x k = W j b k) then (1:ℝ) else 0)
      ≤ ∑ _j : Fin m, (1:ℝ) := Finset.sum_le_sum (fun j _ => by split_ifs <;> norm_num)
    _ = m := by simp

omit hW in
lemma cnt_nonneg (b : Bool) (x : Fin m → Bool) : 0 ≤ cnt W b x := by
  unfold cnt
  exact Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num)

omit hW in
lemma fiber_pos (hg : Function.Surjective g) (b : Bool) : 0 < (gadgetFiber g b).card := by
  obtain ⟨x, hx⟩ := hg b
  apply Finset.card_pos.mpr
  exact ⟨x, by simp [gadgetFiber, hx]⟩

omit hW in
lemma fiber_le (b : Bool) : (gadgetFiber g b).card ≤ maxFiber g := by
  unfold maxFiber; cases b
  · exact le_max_left _ _
  · exact le_max_right _ _

omit hW in
lemma delta_half_m (hg : Function.Surjective g) :
    gadgetDelta g / 2 * m ≤ ((maxFiber g : ℕ) : ℝ)⁻¹ := by
  unfold gadgetDelta
  have hM : (0:ℝ) < maxFiber g := by
    have := fiber_pos g hg false
    have := fiber_le g false
    exact_mod_cast (lt_of_lt_of_le ‹0 < _› this)
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  · have hm' : (0:ℝ) < m := by exact_mod_cast hm
    apply le_of_eq
    field_simp

lemma rr_nonneg (hg : Function.Surjective g) (b : Bool) (x : Fin m → Bool) :
    0 ≤ rr g W b x := by
  unfold rr fiberProbability
  by_cases hx : g x = b
  · rw [if_pos hx]
    have h1 := cnt_le W b x
    have h2 := delta_half_m g hg
    have hd : 0 ≤ gadgetDelta g := by unfold gadgetDelta; positivity
    have h3 : ((maxFiber g : ℕ) : ℝ)⁻¹ ≤ ((gadgetFiber g b).card : ℝ)⁻¹ := by
      apply inv_anti₀
      · exact_mod_cast fiber_pos g hg b
      · exact_mod_cast fiber_le g b
    have : gadgetDelta g / 2 * cnt W b x ≤ gadgetDelta g / 2 * m :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  · rw [if_neg hx, cnt_zero g W hW hx]; simp

omit hW in
lemma card_comp (w : Fin m → Bool) (j : Fin m) :
    (∑ x : Fin m → Bool, if (∀ k, k ≠ j → x k = w k) then (1:ℝ) else 0) = 2 := by
  rw [Finset.sum_boole]
  have : (Finset.univ.filter (fun x : Fin m → Bool => ∀ k, k ≠ j → x k = w k)) =
      {Function.update w j false, Function.update w j true} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro h
      cases hxj : x j
      · left; funext k; by_cases hk : k = j
        · subst hk; simp [hxj]
        · simp [Function.update, hk, h k hk]
      · right; funext k; by_cases hk : k = j
        · subst hk; simp [hxj]
        · simp [Function.update, hk, h k hk]
    · rintro (h | h) <;> subst h <;> intro k hk <;> simp [Function.update, hk]
  rw [this, Finset.card_pair]
  · norm_num
  · intro h
    have := congrFun h j
    simp at this

omit hW in
lemma sum_fiberProbability (hg : Function.Surjective g) (b : Bool) :
    ∑ x, fiberProbability g b x = 1 := by
  unfold fiberProbability
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have : (Finset.univ.filter (fun x => g x = b)) = gadgetFiber g b := rfl
  rw [this]
  have := fiber_pos g hg b
  field_simp

omit hW in
lemma sum_rr (hg : Function.Surjective g) (b : Bool) : ∑ x, rr g W b x = DD g := by
  unfold rr DD
  rw [Finset.sum_sub_distrib, sum_fiberProbability g hg b, ← Finset.mul_sum]
  have : ∑ x, cnt W b x = 2 * m := by
    unfold cnt
    rw [Finset.sum_comm]
    simp only [card_comp]
    simp; ring
  rw [this]; ring

lemma DD_nonneg (hg : Function.Surjective g) : 0 ≤ DD g := by
  rw [← sum_rr g W hg false]
  exact Finset.sum_nonneg (fun x _ => rr_nonneg g W hW hg false x)

lemma rr_div (hg : Function.Surjective g) (b : Bool) (x : Fin m → Bool) :
    rr g W b x * DD g / DD g = rr g W b x := by
  by_cases hD : DD g = 0
  · have h0 : rr g W b x = 0 := by
      have hs := sum_rr g W hg b
      rw [hD] at hs
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => rr_nonneg g W hW hg b y)).mp hs x
        (Finset.mem_univ _)
    rw [h0]; simp
  · field_simp

lemma pr_nonneg (hg : Function.Surjective g) (σ : SamplerPair m) : 0 ≤ pr g W σ := by
  unfold pr
  have hd : 0 ≤ gadgetDelta g := by unfold gadgetDelta; positivity
  apply add_nonneg
  · exact Finset.sum_nonneg (fun j _ => mul_nonneg hd (by split_ifs <;> norm_num))
  · refine Finset.sum_nonneg (fun x0 _ => Finset.sum_nonneg (fun x1 _ => ?_))
    split_ifs
    · exact div_nonneg (mul_nonneg (rr_nonneg g W hW hg _ _) (rr_nonneg g W hW hg _ _))
        (DD_nonneg g W hW hg)
    · rfl

end facts

end SMPAux

open SMPAux in
theorem solution (m : ℕ) (g : (Fin m → Bool) → Bool)
    (hg : Function.Surjective g) (hstifling : LiftSAParity.IsOneStifling g) :
    ∃ μ : PairLaw m,
      (∀ σ, μ.probability σ ≠ 0 → ∀ j, σ.1 j = none ↔ σ.2 j = none) ∧
      (∀ b x, completionLaw μ b x = fiberProbability g b x) ∧
      (∀ j, starProbability μ false j = starProbability μ true j ∧
        gadgetDelta g ≤ starProbability μ false j) := by
  choose W hW using hstifling
  have hcoe : ∀ σ, ((pr g W σ).toNNReal : ℝ) = pr g W σ :=
    fun σ => Real.coe_toNNReal _ (pr_nonneg g W hW hg σ)
  have htot : ∑ σ, pr g W σ = 1 := by
    have h := integ g W (fun _ => 1)
    simp only [mul_one] at h
    rw [h]
    have hdd : ∑ x0 : Fin m → Bool, ∑ x1 : Fin m → Bool, rr g W false x0 * rr g W true x1 / DD g
        = DD g * DD g / DD g := by
      have e : ∑ x0 : Fin m → Bool, ∑ x1 : Fin m → Bool, rr g W false x0 * rr g W true x1 / DD g
          = (∑ x0, rr g W false x0) * (∑ x1, rr g W true x1) / DD g := by
        rw [Finset.sum_mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl (fun x0 _ => ?_)
        rw [Finset.sum_div]
      rw [e, sum_rr g W hg false, sum_rr g W hg true]
    rw [hdd]
    have : DD g * DD g / DD g = DD g := by
      by_cases hD : DD g = 0
      · rw [hD]; simp
      · field_simp
    rw [this]
    simp [DD]
  let μ : PairLaw m := ⟨fun σ => (pr g W σ).toNNReal, by
    apply NNReal.coe_injective
    push_cast
    simp only [hcoe]
    exact htot⟩
  have hμ : ∀ σ, (μ.probability σ : ℝ) = pr g W σ := hcoe
  refine ⟨μ, ?_, ?_, ?_⟩
  · intro σ hσ j
    have hne : pr g W σ ≠ 0 := by
      intro h0; apply hσ; show (pr g W σ).toNNReal = 0; rw [h0]; simp
    unfold pr at hne
    by_cases hA : (∑ j, gadgetDelta g * (if σ = (tau W j false, tau W j true) then (1:ℝ) else 0)) = 0
    · rw [hA, zero_add] at hne
      obtain ⟨x0, _, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨x1, _, hx1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx0
      by_cases he : σ = (full x0, full x1)
      · subst he; simp [full]
      · simp [he] at hx1
    · obtain ⟨j', _, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
      by_cases he : σ = (tau W j' false, tau W j' true)
      · subst he; simp [tau]
      · simp [he] at hj'
  · intro b x
    unfold completionLaw
    simp only [hμ]
    rw [integ g W (fun σ => completionProbability (selectPartial σ b) x)]
    have h1 : ∑ j, gadgetDelta g *
        completionProbability (selectPartial (tau W j false, tau W j true) b) x =
        gadgetDelta g / 2 * cnt W b x := by
      unfold cnt
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have : selectPartial (tau W j false, tau W j true) b = tau W j b := by
        cases b <;> rfl
      rw [this, cp_tau]
      split_ifs <;> ring
    rw [h1]
    cases b
    · have h2 : ∑ x0, ∑ x1, rr g W false x0 * rr g W true x1 / DD g *
          completionProbability (selectPartial (full x0, full x1) false) x = rr g W false x := by
        simp only [selectPartial, cp_full, Bool.false_eq_true, if_false]
        simp only [mul_ite, mul_one, mul_zero]
        rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rw [← Finset.sum_div, ← Finset.mul_sum, sum_rr g W hg true]
        exact rr_div g W hW hg false x
      rw [h2]; unfold rr; ring
    · have h2 : ∑ x0, ∑ x1, rr g W false x0 * rr g W true x1 / DD g *
          completionProbability (selectPartial (full x0, full x1) true) x = rr g W true x := by
        simp only [selectPartial, cp_full, if_true]
        simp only [mul_ite, mul_one, mul_zero]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rw [← Finset.sum_div, ← Finset.sum_mul, sum_rr g W hg false, mul_comm]
        exact rr_div g W hW hg true x
      rw [h2]; unfold rr; ring
  · intro j
    have hs : ∀ b, starProbability μ b j = gadgetDelta g := by
      intro b
      unfold starProbability
      simp only [hμ]
      rw [integ g W (fun σ => if selectPartial σ b j = none then 1 else 0)]
      have h2 : ∀ x0 x1 : Fin m → Bool,
          selectPartial (full x0, full x1) b j = none ↔ False := by
        intro x0 x1; cases b <;> simp [selectPartial, full]
      have h3 : ∀ j' : Fin m,
          selectPartial (tau W j' false, tau W j' true) b j = none ↔ j = j' := by
        intro j'; cases b <;> simp [selectPartial, tau]
      simp only [h2, h3, if_false, mul_zero, Finset.sum_const_zero, add_zero]
      simp
    rw [hs false, hs true]
    exact ⟨rfl, le_rfl⟩
