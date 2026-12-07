-- Prove2me | solution 1 for SliceLinearity.Tests.fact_5_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:39:19.45098+00:00
-- url     : https://prove2.me/submissions/8f4fa59b-ca48-4282-9b50-c814a97d802b

import Mathlib
import Definitions.hex_fd.hex_fa.Def_SliceLinearity_Tests_SliceTests

set_option autoImplicit false

open Finset

namespace F53

/-- One coordinate of the fractional-cover Hölder inequality: the sum over one coordinate `x` of a
product of nonnegative factors, at least two of which (`j₁ ≠ j₂ ∈ S`) depend on `x`, is at most the
product of their ℓ²-norms in `x` times the remaining constant factors. -/
lemma step {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι] (c : ι → X → ℝ)
    (hc : ∀ j x, 0 ≤ c j x) (S : Finset ι) (j1 j2 : ι) (h1 : j1 ∈ S) (h2 : j2 ∈ S)
    (h12 : j1 ≠ j2) (x0 : X) (hconst : ∀ j, j ∉ S → ∀ x, c j x = c j x0) :
    ∑ x, ∏ j, c j x ≤ ∏ j, (if j ∈ S then Real.sqrt (∑ x, c j x ^ 2) else c j x0) := by
  set b : ι → ℝ := fun j => if j ∈ S then Real.sqrt (∑ x, c j x ^ 2) else c j x0 with hb
  have hcb : ∀ j x, c j x ≤ b j := by
    intro j x
    simp only [hb]
    split_ifs with h
    · rw [Real.le_sqrt (hc j x) (sum_nonneg fun _ _ => sq_nonneg _)]
      exact single_le_sum (f := fun x => c j x ^ 2) (fun _ _ => sq_nonneg _) (mem_univ x)
    · rw [hconst j h x]
  have hb0 : ∀ j, 0 ≤ b j := fun j => (hc j x0).trans (hcb j x0)
  set R := (univ.erase j1).erase j2 with hR
  have hprod : ∀ f : ι → ℝ, ∏ j, f j = f j1 * (f j2 * ∏ j ∈ R, f j) := by
    intro f
    rw [← mul_prod_erase univ f (mem_univ j1),
      ← mul_prod_erase _ f (mem_erase.2 ⟨h12.symm, mem_univ j2⟩)]
  have hR0 : 0 ≤ ∏ j ∈ R, b j := prod_nonneg fun j _ => hb0 j
  calc ∑ x, ∏ j, c j x ≤ ∑ x, c j1 x * (c j2 x * ∏ j ∈ R, b j) := by
        refine sum_le_sum fun x _ => ?_
        rw [hprod]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hc _ _)) (hc _ _)
        exact prod_le_prod (fun j _ => hc j x) (fun j _ => hcb j x)
    _ = (∑ x, c j1 x * c j2 x) * ∏ j ∈ R, b j := by
        rw [sum_mul]; refine sum_congr rfl fun x _ => ?_; ring
    _ ≤ (b j1 * b j2) * ∏ j ∈ R, b j := by
        refine mul_le_mul_of_nonneg_right ?_ hR0
        simp only [hb, if_pos h1, if_pos h2]
        exact Real.sum_mul_le_sqrt_mul_sqrt univ (c j1) (c j2)
    _ = ∏ j, b j := by rw [hprod b]; ring

/-- `G` depends only on the coordinates in `I`. -/
def DepOn {n : ℕ} (I : Finset (Fin n)) (G : (Fin n → ZMod 2) → ℝ) : Prop :=
  ∀ u u' : Fin n → ZMod 2, (∀ i ∈ I, u i = u' i) → G u = G u'

lemma split {n : ℕ} (F : (Fin (n + 1) → ZMod 2) → ℝ) :
    ∑ u, F u = ∑ u' : Fin n → ZMod 2, ∑ x : ZMod 2, F (Fin.cons x u') := by
  rw [← (Fin.consEquiv (fun _ => ZMod 2)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

lemma card_succ {n : ℕ} (I : Finset (Fin (n + 1))) :
    (I.card : ℕ) = (univ.filter fun i : Fin n => i.succ ∈ I).card + if (0 : Fin (n + 1)) ∈ I then 1 else 0 := by
  have e : ∀ s : Finset (Fin (n + 1)), s.card = ∑ i, if i ∈ s then 1 else 0 := by
    intro s; rw [sum_boole]; simp
  rw [e, Fin.sum_univ_succ, card_filter, add_comm]

theorem main : ∀ (n m : ℕ) (I : Fin m → Finset (Fin n)) (G : Fin m → (Fin n → ZMod 2) → ℝ),
    (∀ j u, 0 ≤ G j u) → (∀ j, DepOn (I j) (G j)) →
    (∀ i : Fin n, 2 ≤ (univ.filter fun j => i ∈ I j).card) →
    ∑ u, ∏ j, G j u ≤ ∏ j, Real.sqrt ((∑ u, G j u ^ 2) * 2 ^ (I j).card / 2 ^ n)
  | 0, m, I, G, hG, _, _ => by
    have hI0 : ∀ j, (I j).card = 0 := fun j => by simp [Finset.eq_empty_of_isEmpty (I j)]
    rw [Fintype.sum_unique]
    refine le_of_eq (prod_congr rfl fun j _ => ?_)
    simp only [hI0, Fintype.sum_unique, pow_zero, div_one, mul_one]
    rw [Real.sqrt_sq (hG _ _)]
  | n + 1, m, I, G, hG, hD, hI => by
    set I' : Fin m → Finset (Fin n) := fun j => univ.filter fun i => i.succ ∈ I j with hI'
    set G' : Fin m → (Fin n → ZMod 2) → ℝ := fun j u' =>
      if (0 : Fin (n + 1)) ∈ I j then Real.sqrt (∑ x : ZMod 2, G j (Fin.cons x u') ^ 2)
      else G j (Fin.cons 0 u') with hG'
    -- `G j (cons x u')` does not depend on `x` when `0 ∉ I j`
    have hconst : ∀ j, (0 : Fin (n + 1)) ∉ I j → ∀ u' x, G j (Fin.cons x u') = G j (Fin.cons 0 u') := by
      intro j hj u' x
      refine hD j _ _ fun i hi => ?_
      cases i using Fin.cases with
      | zero => exact absurd hi hj
      | succ k => simp
    have hcons : ∀ j u'₁ u'₂, (∀ i ∈ I' j, u'₁ i = u'₂ i) → ∀ x,
        G j (Fin.cons x u'₁) = G j (Fin.cons x u'₂) := by
      intro j u'₁ u'₂ h x
      refine hD j _ _ fun i hi => ?_
      cases i using Fin.cases with
      | zero => simp
      | succ k => simpa using h k (by simp [hI', hi])
    have hpt : ∀ u', ∑ x, ∏ j, G j (Fin.cons x u') ≤ ∏ j, G' j u' := by
      intro u'
      obtain ⟨j1, hj1, j2, hj2, h12⟩ := Finset.one_lt_card.1 (hI 0)
      have := step (fun j x => G j (Fin.cons x u')) (fun j x => hG _ _)
        (univ.filter fun j => (0 : Fin (n + 1)) ∈ I j) j1 j2 hj1 hj2 h12 0
        (fun j hj x => hconst j (by simpa using hj) u' x)
      refine this.trans (le_of_eq (prod_congr rfl fun j _ => ?_))
      simp only [mem_filter, mem_univ, true_and, hG']
    have hG'0 : ∀ j u, 0 ≤ G' j u := by
      intro j u; simp only [hG']; split_ifs
      · exact Real.sqrt_nonneg _
      · exact hG _ _
    have hD' : ∀ j, DepOn (I' j) (G' j) := by
      intro j u'₁ u'₂ h
      simp only [hG']
      split_ifs
      · congr 1; exact sum_congr rfl fun x _ => by rw [hcons j u'₁ u'₂ h x]
      · exact hcons j u'₁ u'₂ h 0
    have hI'c : ∀ i : Fin n, 2 ≤ (univ.filter fun j => i ∈ I' j).card := by
      intro i
      have : (univ.filter fun j => i ∈ I' j) = univ.filter fun j => i.succ ∈ I j := by
        ext j; simp [hI']
      rw [this]; exact hI i.succ
    have ih := main n m I' G' hG'0 hD' hI'c
    calc ∑ u, ∏ j, G j u = ∑ u', ∑ x, ∏ j, G j (Fin.cons x u') := split _
      _ ≤ ∑ u', ∏ j, G' j u' := sum_le_sum fun u' _ => hpt u'
      _ ≤ _ := ih
      _ = _ := by
        refine prod_congr rfl fun j _ => congrArg Real.sqrt ?_
        have hc := card_succ (I j)
        rw [split (fun u => G j u ^ 2)]
        by_cases h0 : (0 : Fin (n + 1)) ∈ I j
        · rw [if_pos h0] at hc
          have : ∀ u', G' j u' ^ 2 = ∑ x : ZMod 2, G j (Fin.cons x u') ^ 2 := by
            intro u'
            simp only [hG', if_pos h0]
            exact Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
          simp only [this, hc, hI']
          rw [pow_succ, pow_succ]
          field_simp
        · rw [if_neg h0, add_zero] at hc
          have : ∀ u', ∑ x : ZMod 2, G j (Fin.cons x u') ^ 2 = 2 * G' j u' ^ 2 := by
            intro u'
            simp only [hG', if_neg h0, hconst j h0 u']
            rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
            norm_num
          simp only [this, hc, hI', ← mul_sum]
          rw [pow_succ]
          field_simp

/-- Fibre counting: `∑_{u ∈ F₂ⁿ} F(u|_I) · 2^{|I|} = 2ⁿ · ∑_{v ∈ F₂^I} F(v)`. -/
lemma fiber {n : ℕ} (I : Finset (Fin n)) (F : (↥I → ZMod 2) → ℝ) :
    (∑ u : Fin n → ZMod 2, F (fun i => u i)) * 2 ^ I.card / 2 ^ n = ∑ v, F v := by
  have e := (Equiv.piEquivPiSubtypeProd (fun i : Fin n => i ∈ I) (fun _ => ZMod 2)).symm.sum_comp
    (fun u => F (fun i => u i))
  rw [← e, Fintype.sum_prod_type]
  simp only [Equiv.piEquivPiSubtypeProd_symm_apply]
  have h1 : ∀ (v : ↥I → ZMod 2) (w : {x // x ∉ I} → ZMod 2),
      F (fun i : ↥I => (fun a : Fin n => if h : a ∈ I then v ⟨a, h⟩ else w ⟨a, h⟩) i) = F v := by
    intro v w; congr 1; funext i; simp [i.2]
  simp only [h1, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, ZMod.card,
    Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have hle : I.card ≤ n := by simpa using I.card_le_univ
  rw [← mul_sum]
  have h2 : (((2 ^ (n - I.card) : ℕ) : ℝ)) * 2 ^ I.card = 2 ^ n := by
    push_cast; rw [← pow_add, Nat.sub_add_cancel hle]
  rw [mul_comm (((2 ^ (n - I.card) : ℕ) : ℝ)), mul_assoc, h2, mul_div_assoc,
    div_self (by positivity), mul_one]

end F53

open SliceLinearity.Tests in
theorem solution {n m : ℕ} (I : Fin m → Finset (Fin n))
    (hI : ∀ i : Fin n, 2 ≤ (Finset.univ.filter fun j => i ∈ I j).card)
    (a : (j : Fin m) → (↥(I j) → ZMod 2) → ℂ) :
    ∑ u : Cube n, ∏ j, ‖a j (fun i => u i)‖ ≤ ∏ j, Real.sqrt (∑ v, ‖a j v‖ ^ 2) := by
  have h := F53.main n m I (fun j u => ‖a j (fun i => u i)‖) (fun _ _ => norm_nonneg _)
    (fun j u u' huu' => by
      simp only
      congr 2
      funext i
      exact huu' i i.2) hI
  refine h.trans (le_of_eq (Finset.prod_congr rfl fun j _ => congrArg Real.sqrt ?_))
  exact F53.fiber (I j) (fun v => ‖a j v‖ ^ 2)
