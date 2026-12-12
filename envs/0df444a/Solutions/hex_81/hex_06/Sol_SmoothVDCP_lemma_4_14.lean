-- Prove2me | solution 1 for SmoothVDCP.lemma_4_14
-- status  : ACCEPTED   (prove)
-- author  : @agupte
-- created : 2026-12-12T07:14:09.299222+00:00
-- url     : https://prove2.me/submissions/8ea0cc6d-1044-4f38-a4ad-7bc7b55e1d04

import Mathlib
import Definitions.hex_91.hex_01.Def_SmoothVDCP_Algebra

open SmoothVDCP

open scoped ENNReal

/-- A map between finite types all of whose fibres have the same cardinality pushes the uniform
distribution forward to the uniform distribution. -/
lemma map_uniform_of_fiber_card {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [DecidableEq Y] (φ : X → Y) (k : ℕ)
    (hk : ∀ y, (Finset.univ.filter (fun x => φ x = y)).card = k) :
    PMF.map φ (PMF.uniformOfFintype X) = PMF.uniformOfFintype Y := by
  have hX : Fintype.card X = Fintype.card Y * k := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := φ) (t := Finset.univ)
      (fun x _ => Finset.mem_univ _)]
    simp only [hk, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hk0 : k ≠ 0 := by
    intro h
    have := Fintype.card_pos (α := X)
    rw [hX, h, mul_zero] at this
    exact lt_irrefl _ this
  ext y
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
  have hsum : (∑ x : X, if y = φ x then ((Fintype.card X : ℝ≥0∞))⁻¹ else 0) =
      (k : ℝ≥0∞) * ((Fintype.card X : ℝ≥0∞))⁻¹ := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2
    have : (Finset.univ.filter (fun x => y = φ x)) = Finset.univ.filter (fun x => φ x = y) := by
      ext x; simp [eq_comm]
    rw [this, hk]
  rw [hsum, hX]
  push_cast
  rw [ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp)), mul_comm (_ : ℝ≥0∞)⁻¹, ← mul_assoc,
    ENNReal.mul_inv_cancel (by exact_mod_cast hk0) (by simp), one_mul]

open Classical in
theorem solution (p : ℕ) [Fact p.Prime] (H : Type*) [AddCommGroup H] [Fintype H]
    (s t : H) (A : AddSubgroup (AddChar H ℂ)) (hext : ∀ a ∈ A, a t = a s) :
    s - t ∈ annihilator A ∧
      (∀ (f : ZMod p → AddChar H ℂ) (x : ZMod p),
        fourierAmp f s x * (f x t)⁻¹ = fourierAmp f (s - t) x) ∧
      (∀ a a' : AddChar H ℂ, a - a' ∈ A → a (s - t) = a' (s - t)) ∧
      PMF.map (fun f : Vanishing p (AddChar H ℂ) =>
          fun x => (QuotientAddGroup.mk (f.1 x) : AddChar H ℂ ⧸ A)) (PMF.uniformOfFintype _) =
        PMF.map (fun g : Vanishing p (AddChar H ℂ ⧸ A) => g.1) (PMF.uniformOfFintype _) := by
  -- characters never vanish
  have hne : ∀ (a : AddChar H ℂ) (h : H), a h ≠ 0 := by
    intro a h h0
    have : a h * a (-h) = 1 := by rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have hmem : s - t ∈ annihilator A := by
    intro a ha
    rw [AddChar.map_sub_eq_div, hext a ha, div_self (hne a s)]
  refine ⟨hmem, ?_, ?_, ?_⟩
  · intro f x
    simp only [fourierAmp, AddChar.map_sub_eq_div, div_eq_mul_inv, mul_assoc]
  · intro a a' haa
    have h1 : (a - a') (s - t) = 1 := hmem (a - a') haa
    rw [AddChar.sub_apply', div_eq_one_iff_eq (hne a' _)] at h1
    exact h1
  · -- the pointwise quotient map on label functions
    let φ : Vanishing p (AddChar H ℂ) → Vanishing p (AddChar H ℂ ⧸ A) :=
      fun f => ⟨fun x => (QuotientAddGroup.mk (f.1 x) : AddChar H ℂ ⧸ A), by simp [f.2]⟩
    have hcomp : (fun f : Vanishing p (AddChar H ℂ) =>
        fun x => (QuotientAddGroup.mk (f.1 x) : AddChar H ℂ ⧸ A)) = (fun g => g.1) ∘ φ := rfl
    rw [hcomp, ← PMF.map_comp]
    congr 1
    -- every fibre of φ has the size of the fibre over 0
    set lift : Vanishing p (AddChar H ℂ ⧸ A) → Vanishing p (AddChar H ℂ) := fun y =>
      ⟨fun x => if x = 0 then 0 else Function.surjInv QuotientAddGroup.mk_surjective (y.1 x),
        by simp⟩ with hlift
    have hlift_mk : ∀ y x, (QuotientAddGroup.mk ((lift y).1 x) : AddChar H ℂ ⧸ A) = y.1 x := by
      intro y x
      by_cases hx : x = 0
      · simp [hlift, hx, y.2]
      · simp only [hlift, if_neg hx]
        exact Function.surjInv_eq _ _
    let z0 : Vanishing p (AddChar H ℂ ⧸ A) := ⟨0, rfl⟩
    have hfib : ∀ y, (Finset.univ.filter (fun f => φ f = y)).card =
        (Finset.univ.filter (fun f => φ f = z0)).card := by
      intro y
      symm
      refine Finset.card_nbij' (fun f => ⟨fun x => f.1 x + (lift y).1 x, by simp [f.2, (lift y).2]⟩)
        (fun f => ⟨fun x => f.1 x - (lift y).1 x, by simp [f.2, (lift y).2]⟩) ?_ ?_ ?_ ?_
      · intro f hf
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
        apply Subtype.ext
        funext x
        have hx := congrArg (fun g => g.1 x) hf
        simp only [φ] at hx ⊢
        rw [QuotientAddGroup.mk_add, hx, hlift_mk]
        simp [z0]
      · intro f hf
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
        apply Subtype.ext
        funext x
        have hx := congrArg (fun g => g.1 x) hf
        simp only [φ] at hx ⊢
        rw [QuotientAddGroup.mk_sub, hx, hlift_mk]
        simp [z0]
      · intro f _
        apply Subtype.ext; funext x; simp
      · intro f _
        apply Subtype.ext; funext x; simp
    exact map_uniform_of_fiber_card φ _ hfib
