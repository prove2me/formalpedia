-- Prove2me | solution 1 for BBAbelianDecomp.proposition_4_16
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:48:23.359233+00:00
-- url     : https://prove2.me/submissions/b053e360-0bfc-4b98-9e0a-319281d29b05

import Mathlib
import Definitions.hex_b7.hex_96.Def_BBAbelianDecomp_Character

set_option autoImplicit false

noncomputable section

open BBAbelianDecomp

namespace P416

/-! ### Chernoff bound for i.i.d. uniform tuples (finite sums) -/

section chernoff

variable {G : Type} [Fintype G] [DecidableEq G]

lemma exp_le_cosh_add (l a : ℝ) (ha : |a| ≤ 1) :
    Real.exp (l * a) ≤ Real.cosh l + a * Real.sinh l := by
  have h1 : -1 ≤ a := (abs_le.mp ha).1
  have h2 : a ≤ 1 := (abs_le.mp ha).2
  have hc := convexOn_exp.2 (Set.mem_univ l) (Set.mem_univ (-l))
    (by linarith : (0 : ℝ) ≤ (1 + a) / 2) (by linarith : (0 : ℝ) ≤ (1 - a) / 2)
    (by ring : (1 + a) / 2 + (1 - a) / 2 = 1)
  simp only [smul_eq_mul] at hc
  have e1 : (1 + a) / 2 * l + (1 - a) / 2 * -l = l * a := by ring
  rw [e1] at hc
  have e2 : Real.cosh l + a * Real.sinh l =
      (1 + a) / 2 * Real.exp l + (1 - a) / 2 * Real.exp (-l) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  rw [e2]; exact hc

lemma sum_exp_le (a : G → ℝ) (ha : ∀ y, |a y| ≤ 1) (h0 : ∑ y, a y = 0) (l : ℝ) :
    ∑ y, Real.exp (l * a y) ≤ Fintype.card G * Real.exp (l ^ 2 / 2) := by
  calc ∑ y, Real.exp (l * a y) ≤ ∑ y, (Real.cosh l + a y * Real.sinh l) :=
        Finset.sum_le_sum fun y _ => exp_le_cosh_add l (a y) (ha y)
    _ = Fintype.card G * Real.cosh l := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, h0, zero_mul, add_zero, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
    _ ≤ Fintype.card G * Real.exp (l ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq l) (by positivity)

lemma chernoff (a : G → ℝ) (ha : ∀ y, |a y| ≤ 1) (h0 : ∑ y, a y = 0) (X : ℕ) (l : ℝ) (hl : 0 ≤ l)
    (t : ℝ) :
    ((Finset.univ.filter (fun y : Fin X → G => t ≤ ∑ i, a (y i))).card : ℝ) ≤
      (Fintype.card G : ℝ) ^ X * Real.exp (l ^ 2 * X / 2 - l * t) := by
  set B := Finset.univ.filter (fun y : Fin X → G => t ≤ ∑ i, a (y i)) with hB
  have h1 : (B.card : ℝ) * Real.exp (l * t) ≤ ∑ y : Fin X → G, Real.exp (l * ∑ i, a (y i)) := by
    calc (B.card : ℝ) * Real.exp (l * t) = ∑ _y ∈ B, Real.exp (l * t) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ B, Real.exp (l * ∑ i, a (y i)) := by
          refine Finset.sum_le_sum fun y hy => ?_
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hy).2 hl
      _ ≤ ∑ y : Fin X → G, Real.exp (l * ∑ i, a (y i)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => (Real.exp_pos _).le)
  have h2 : ∑ y : Fin X → G, Real.exp (l * ∑ i, a (y i)) = (∑ x, Real.exp (l * a x)) ^ X := by
    have : ∀ y : Fin X → G, Real.exp (l * ∑ i, a (y i)) = ∏ i, Real.exp (l * a (y i)) := by
      intro y; rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [this]
    rw [← Fintype.prod_sum (fun (_ : Fin X) x => Real.exp (l * a x)), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have h3 : (∑ x, Real.exp (l * a x)) ^ X ≤ ((Fintype.card G : ℝ) * Real.exp (l ^ 2 / 2)) ^ X :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (sum_exp_le a ha h0 l) X
  have h4 : ((Fintype.card G : ℝ) * Real.exp (l ^ 2 / 2)) ^ X =
      (Fintype.card G : ℝ) ^ X * Real.exp (l ^ 2 * X / 2) := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have h5 : (B.card : ℝ) * Real.exp (l * t) ≤ (Fintype.card G : ℝ) ^ X * Real.exp (l ^ 2 * X / 2) := by
    linarith [h1, h2 ▸ h3, h4]
  have h6 : Real.exp (l ^ 2 * X / 2 - l * t) = Real.exp (l ^ 2 * X / 2) / Real.exp (l * t) := by
    rw [Real.exp_sub]
  rw [h6, mul_div_assoc', le_div_iff₀ (Real.exp_pos _)]
  exact h5

end chernoff

end P416

namespace P416

section tail

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

lemma sum_char_eq_zero (ψ : AddChar G ℂ) (hψ : ψ ≠ 1) : ∑ y, ψ y = 0 := by
  rw [AddChar.sum_eq_ite, if_neg]; exact hψ

lemma norm_le_of_re_im (z : ℂ) (t : ℝ) (h1 : |z.re| ≤ t) (h2 : |z.im| ≤ t) :
    ‖z‖ ≤ Real.sqrt 2 * t := by
  have ht : 0 ≤ t := le_trans (abs_nonneg _) h1
  have hsq : ‖z‖ ^ 2 ≤ (Real.sqrt 2 * t) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by norm_num)]
    have a1 : z.re * z.re ≤ t ^ 2 := by
      have := mul_le_mul h1 h1 (abs_nonneg _) ht
      rw [← abs_mul] at this
      nlinarith [abs_nonneg (z.re * z.re), le_abs_self (z.re * z.re)]
    have a2 : z.im * z.im ≤ t ^ 2 := by
      have := mul_le_mul h2 h2 (abs_nonneg _) ht
      rw [← abs_mul] at this
      nlinarith [abs_nonneg (z.im * z.im), le_abs_self (z.im * z.im)]
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- tail bound for a nontrivial character sum over an i.i.d. uniform tuple -/
lemma tail_char (ψ : AddChar G ℂ) (hψ : ψ ≠ 1) (X : ℕ) (hX : 0 < X) (t : ℝ) (ht : 0 < t) :
    ((Finset.univ.filter (fun y : Fin X → G => Real.sqrt 2 * t < ‖∑ i, ψ (y i)‖)).card : ℝ) ≤
      4 * (Fintype.card G : ℝ) ^ X * Real.exp (-(t ^ 2 / (2 * X))) := by
  classical
  have hs := sum_char_eq_zero ψ hψ
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  set l := t / X with hl
  have hl0 : 0 ≤ l := by positivity
  have hexp : Real.exp (l ^ 2 * X / 2 - l * t) = Real.exp (-(t ^ 2 / (2 * X))) := by
    congr 1; rw [hl]; field_simp; ring
  -- the four real-valued functions
  have hb : ∀ (a : G → ℝ), (∀ y, |a y| ≤ 1) → ∑ y, a y = 0 →
      ((Finset.univ.filter (fun y : Fin X → G => t ≤ ∑ i, a (y i))).card : ℝ) ≤
        (Fintype.card G : ℝ) ^ X * Real.exp (-(t ^ 2 / (2 * X))) := by
    intro a ha h0
    rw [← hexp]; exact chernoff a ha h0 X l hl0 t
  have hre : ∑ y, (ψ y).re = 0 := by rw [← Complex.re_sum, hs]; rfl
  have him : ∑ y, (ψ y).im = 0 := by rw [← Complex.im_sum, hs]; rfl
  have hn : ∀ y, ‖ψ y‖ = 1 := fun y => AddChar.norm_apply ψ y
  have b1 := hb (fun y => (ψ y).re) (fun y => le_trans (Complex.abs_re_le_norm _) (hn y).le) hre
  have b2 := hb (fun y => -(ψ y).re) (fun y => by rw [abs_neg]; exact le_trans (Complex.abs_re_le_norm _) (hn y).le)
    (by rw [Finset.sum_neg_distrib, hre, neg_zero])
  have b3 := hb (fun y => (ψ y).im) (fun y => le_trans (Complex.abs_im_le_norm _) (hn y).le) him
  have b4 := hb (fun y => -(ψ y).im) (fun y => by rw [abs_neg]; exact le_trans (Complex.abs_im_le_norm _) (hn y).le)
    (by rw [Finset.sum_neg_distrib, him, neg_zero])
  set A1 := Finset.univ.filter (fun y : Fin X → G => t ≤ ∑ i, (fun y => (ψ y).re) (y i))
  set A2 := Finset.univ.filter (fun y : Fin X → G => t ≤ ∑ i, (fun y => -(ψ y).re) (y i))
  set A3 := Finset.univ.filter (fun y : Fin X → G => t ≤ ∑ i, (fun y => (ψ y).im) (y i))
  set A4 := Finset.univ.filter (fun y : Fin X → G => t ≤ ∑ i, (fun y => -(ψ y).im) (y i))
  have hsub : Finset.univ.filter (fun y : Fin X → G => Real.sqrt 2 * t < ‖∑ i, ψ (y i)‖) ⊆
      A1 ∪ A2 ∪ A3 ∪ A4 := by
    intro y hy
    have hy' := (Finset.mem_filter.mp hy).2
    by_contra hnot
    simp only [Finset.mem_union, not_or, A1, A2, A3, A4, Finset.mem_filter, Finset.mem_univ,
      true_and, not_le] at hnot
    obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := hnot
    rw [Finset.sum_neg_distrib] at n2 n4
    have e1 : (∑ i, ψ (y i)).re = ∑ i, (ψ (y i)).re := Complex.re_sum _ _
    have e2 : (∑ i, ψ (y i)).im = ∑ i, (ψ (y i)).im := Complex.im_sum _ _
    have h1 : |(∑ i, ψ (y i)).re| ≤ t := by rw [e1, abs_le]; constructor <;> linarith
    have h2 : |(∑ i, ψ (y i)).im| ≤ t := by rw [e2, abs_le]; constructor <;> linarith
    have := norm_le_of_re_im _ t h1 h2
    linarith
  have hc := Finset.card_le_card hsub
  have hu1 := Finset.card_union_le (A1 ∪ A2 ∪ A3) A4
  have hu2 := Finset.card_union_le (A1 ∪ A2) A3
  have hu3 := Finset.card_union_le A1 A2
  have : ((Finset.univ.filter (fun y : Fin X → G => Real.sqrt 2 * t < ‖∑ i, ψ (y i)‖)).card : ℝ) ≤
      A1.card + A2.card + A3.card + A4.card := by
    have : (Finset.univ.filter (fun y : Fin X → G => Real.sqrt 2 * t < ‖∑ i, ψ (y i)‖)).card ≤
        A1.card + A2.card + A3.card + A4.card := by omega
    exact_mod_cast this
  linarith

end tail

end P416

namespace P416

section subsets

variable {G : Type} [Fintype G] [DecidableEq G]

/-- the ordered enumerations of a set of size `X` -/
lemma card_fiber (X : ℕ) (𝒳 : Finset G) (h𝒳 : 𝒳.card = X) :
    (Finset.univ.filter (fun y : Fin X → G => Function.Injective y ∧ Finset.univ.image y = 𝒳)).card =
      X.factorial := by
  classical
  have e0 : Fin X ≃ 𝒳 := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, h𝒳])).symm
  have hcard : (Finset.univ : Finset (Fin X ≃ 𝒳)).card = X.factorial := by
    rw [Finset.card_univ, Fintype.card_equiv e0, Fintype.card_fin]
  rw [← hcard]
  symm
  apply Finset.card_bij (fun (σ : Fin X ≃ 𝒳) _ => fun j => ((σ j : 𝒳) : G))
  · intro σ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro j j' h
      exact σ.injective (Subtype.ext h)
    · ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩; exact (σ j).2
      · intro hx; exact ⟨σ.symm ⟨x, hx⟩, by simp⟩
  · intro σ _ σ' _ h
    ext j
    have := congrFun h j
    simpa using this
  · intro y hy
    obtain ⟨hinj, him⟩ := (Finset.mem_filter.mp hy).2
    have hmem : ∀ j, y j ∈ 𝒳 := fun j => by rw [← him]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    let f : Fin X → 𝒳 := fun j => ⟨y j, hmem j⟩
    have hf : Function.Bijective f := by
      refine ⟨fun j j' h => hinj (congrArg Subtype.val h), ?_⟩
      rintro ⟨x, hx⟩
      rw [← him] at hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨j, rfl⟩
    exact ⟨Equiv.ofBijective f hf, Finset.mem_univ _, rfl⟩

open Classical in
lemma subset_count_le (X : ℕ) (B : Finset G → Prop) (B' : (Fin X → G) → Prop)
    (hB : ∀ y : Fin X → G, Function.Injective y → B (Finset.univ.image y) → B' y) :
    ((subsetsOfSize G X).filter B).card * X.factorial ≤ (Finset.univ.filter B').card := by
  set T := Finset.univ.filter (fun y : Fin X → G => Function.Injective y ∧ B (Finset.univ.image y))
    with hT
  have hTB : T ⊆ Finset.univ.filter B' := by
    intro y hy
    have := (Finset.mem_filter.mp hy).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB y this.1 this.2⟩
  have hmaps : ∀ y ∈ T, Finset.univ.image y ∈ (subsetsOfSize G X).filter B := by
    intro y hy
    have := (Finset.mem_filter.mp hy).2
    refine Finset.mem_filter.mpr ⟨?_, this.2⟩
    unfold subsetsOfSize
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ this.1, Finset.card_univ, Fintype.card_fin]
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  have hfib' : ∀ 𝒳 ∈ (subsetsOfSize G X).filter B,
      (T.filter (fun y => Finset.univ.image y = 𝒳)).card = X.factorial := by
    intro 𝒳 h𝒳
    have h𝒳' := Finset.mem_filter.mp h𝒳
    have hc : 𝒳.card = X := by
      have := h𝒳'.1; unfold subsetsOfSize at this; rw [Finset.mem_powersetCard] at this; exact this.2
    rw [← card_fiber X 𝒳 hc]
    congr 1
    ext y
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ h𝒳'.2⟩, h3⟩
  rw [Finset.sum_congr rfl hfib', Finset.sum_const, smul_eq_mul] at hfib
  rw [← hfib]
  exact Finset.card_le_card hTB

open Classical in
/-- the uniform `X`-subset is dominated by twice the i.i.d. tuple law when `2X² ≤ N` -/
lemma probSubset_le [Nonempty G] (X : ℕ) (hXN : 2 * X ^ 2 ≤ Fintype.card G) (B : Finset G → Prop)
    (B' : (Fin X → G) → Prop)
    (hB : ∀ y : Fin X → G, Function.Injective y → B (Finset.univ.image y) → B' y) :
    probSubset X B ≤ 2 * ((Finset.univ.filter B').card : ℝ) / (Fintype.card G : ℝ) ^ X := by
  set N := Fintype.card G with hN
  have hle := subset_count_le X B B' hB
  have hNpos : 0 < N := Fintype.card_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hXle : X ≤ N := by
    rcases Nat.eq_zero_or_pos X with h | h
    · omega
    · nlinarith
  have hsub_card : (subsetsOfSize G X).card = N.choose X := by
    unfold subsetsOfSize; rw [Finset.card_powersetCard, Finset.card_univ]
  have hchoose : 0 < N.choose X := Nat.choose_pos hXle
  have hdesc : (N.descFactorial X : ℝ) = X.factorial * N.choose X := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose N X
  have hdesc_ge : (N : ℝ) ^ X / 2 ≤ N.descFactorial X := by
    have h1 : ((N + 1 - X) ^ X : ℕ) ≤ N.descFactorial X := Nat.pow_sub_le_descFactorial N X
    have h1' : (((N + 1 - X : ℕ) : ℝ)) ^ X ≤ (N.descFactorial X : ℝ) := by exact_mod_cast h1
    have hcast : ((N + 1 - X : ℕ) : ℝ) = (N : ℝ) + 1 - X := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h2 : ((N : ℝ) - X) ^ X ≤ (((N + 1 - X : ℕ) : ℝ)) ^ X := by
      apply pow_le_pow_left₀ (by have : (X : ℝ) ≤ N := by exact_mod_cast hXle
                                 linarith)
      rw [hcast]; linarith
    have hXNr : 2 * (X : ℝ) ^ 2 ≤ N := by exact_mod_cast hXN
    have h3 : (N : ℝ) ^ X / 2 ≤ ((N : ℝ) - X) ^ X := by
      have e : (N : ℝ) - X = N * (1 + (-(X / N))) := by field_simp; ring
      rw [e, mul_pow]
      have hb := one_add_le_pow_of_two_add_nonneg (a := -((X : ℝ) / N)) (by
        have : (X : ℝ) / N ≤ 1 := by
          rw [div_le_one hNr]; exact_mod_cast hXle
        linarith) X
      have h4 : (1 : ℝ) / 2 ≤ 1 + (X : ℝ) * (-((X : ℝ) / N)) := by
        have : (X : ℝ) * (X / N) ≤ 1 / 2 := by
          rw [mul_div_assoc', div_le_iff₀ hNr]; nlinarith
        linarith
      have hp : (0 : ℝ) ≤ (N : ℝ) ^ X := by positivity
      nlinarith
    linarith
  unfold probSubset
  rw [hsub_card]
  have hfB : (((subsetsOfSize G X).filter B).card : ℝ) * X.factorial ≤
      ((Finset.univ.filter B').card : ℝ) := by exact_mod_cast hle
  have hfac : (0 : ℝ) < X.factorial := by exact_mod_cast Nat.factorial_pos X
  have hcr : (0 : ℝ) < N.choose X := by exact_mod_cast hchoose
  rw [div_le_div_iff₀ hcr (by positivity)]
  have hdesc_pos : (0 : ℝ) < N.descFactorial X := by rw [hdesc]; positivity
  -- `#B · N^X ≤ 2 #B · desc / X! ... `
  have key : (((subsetsOfSize G X).filter B).card : ℝ) * (N : ℝ) ^ X ≤
      2 * ((Finset.univ.filter B').card : ℝ) * N.choose X := by
    have h5 : (((subsetsOfSize G X).filter B).card : ℝ) * (N : ℝ) ^ X ≤
        (((subsetsOfSize G X).filter B).card : ℝ) * (2 * N.descFactorial X) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    rw [hdesc] at h5
    nlinarith
  linarith

end subsets

end P416

namespace P416

section bad

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

open Classical in
/-- the probability that some nontrivial character has a large sum over `𝒳` -/
lemma prob_bad_le (X : ℕ) (hX : 0 < X) (hXN : 2 * X ^ 2 ≤ Fintype.card G) (t : ℝ) (ht : 0 < t) :
    probSubset X (fun 𝒳 : Finset G => ∃ ψ : AddChar G ℂ, ψ ≠ 1 ∧
        Real.sqrt 2 * t < ‖∑ x ∈ 𝒳, ψ x‖) ≤
      8 * Fintype.card G * Real.exp (-(t ^ 2 / (2 * X))) := by
  set B' : (Fin X → G) → Prop := fun y => ∃ ψ : AddChar G ℂ, ψ ≠ 1 ∧
    Real.sqrt 2 * t < ‖∑ i, ψ (y i)‖ with hB'
  have hle := probSubset_le X hXN (fun 𝒳 : Finset G => ∃ ψ : AddChar G ℂ, ψ ≠ 1 ∧
      Real.sqrt 2 * t < ‖∑ x ∈ 𝒳, ψ x‖) B' (by
    intro y hy ⟨ψ, hψ, hlt⟩
    refine ⟨ψ, hψ, ?_⟩
    rwa [Finset.sum_image (fun i _ j _ h => hy h)] at hlt)
  refine le_trans hle ?_
  have hNr : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hpow : (0 : ℝ) < (Fintype.card G : ℝ) ^ X := by positivity
  haveI : Fintype (AddChar G ℂ) := Fintype.ofFinite _
  have hsub : Finset.univ.filter B' ⊆ (Finset.univ.filter (fun ψ : AddChar G ℂ => ψ ≠ 1)).biUnion
      (fun ψ => Finset.univ.filter (fun y : Fin X → G => Real.sqrt 2 * t < ‖∑ i, ψ (y i)‖)) := by
    intro y hy
    obtain ⟨ψ, hψ, hlt⟩ := (Finset.mem_filter.mp hy).2
    exact Finset.mem_biUnion.mpr ⟨ψ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hψ⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_biUnion_le (s := Finset.univ.filter (fun ψ : AddChar G ℂ => ψ ≠ 1))
    (t := fun ψ => Finset.univ.filter (fun y : Fin X → G => Real.sqrt 2 * t < ‖∑ i, ψ (y i)‖))
  have hc3 : ((Finset.univ.filter B').card : ℝ) ≤
      ∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar G ℂ => ψ ≠ 1),
        ((Finset.univ.filter (fun y : Fin X → G => Real.sqrt 2 * t < ‖∑ i, ψ (y i)‖)).card : ℝ) := by
    exact_mod_cast le_trans hc1 hc2
  have hc4 : ∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar G ℂ => ψ ≠ 1),
        ((Finset.univ.filter (fun y : Fin X → G => Real.sqrt 2 * t < ‖∑ i, ψ (y i)‖)).card : ℝ) ≤
      ∑ _ψ ∈ Finset.univ.filter (fun ψ : AddChar G ℂ => ψ ≠ 1),
        4 * (Fintype.card G : ℝ) ^ X * Real.exp (-(t ^ 2 / (2 * X))) :=
    Finset.sum_le_sum fun ψ hψ => tail_char ψ (Finset.mem_filter.mp hψ).2 X hX t ht
  have hc5 : ((Finset.univ.filter (fun ψ : AddChar G ℂ => ψ ≠ 1)).card : ℝ) ≤ Fintype.card G := by
    have := Finset.card_filter_le (Finset.univ : Finset (AddChar G ℂ)) (fun ψ => ψ ≠ 1)
    have hcA' : Nat.card (AddChar G ℂ) = Fintype.card G := by
      have := @AddChar.card_eq G _ _
      rw [Nat.card_eq_fintype_card]
      convert this
    have hcA : Fintype.card (AddChar G ℂ) = Fintype.card G := by
      rw [Fintype.card_eq_nat_card]; exact hcA'
    rw [Finset.card_univ, hcA] at this
    exact_mod_cast this
  rw [Finset.sum_const, nsmul_eq_mul] at hc4
  have hE : 0 ≤ 4 * (Fintype.card G : ℝ) ^ X * Real.exp (-(t ^ 2 / (2 * X))) := by positivity
  have hfin : ((Finset.univ.filter B').card : ℝ) ≤
      Fintype.card G * (4 * (Fintype.card G : ℝ) ^ X * Real.exp (-(t ^ 2 / (2 * X)))) := by
    calc ((Finset.univ.filter B').card : ℝ) ≤ _ := le_trans hc3 hc4
      _ ≤ _ := mul_le_mul_of_nonneg_right hc5 hE
  rw [div_le_iff₀ hpow]
  have e : 8 * (Fintype.card G : ℝ) * Real.exp (-(t ^ 2 / (2 * X))) * (Fintype.card G : ℝ) ^ X =
      2 * (Fintype.card G * (4 * (Fintype.card G : ℝ) ^ X * Real.exp (-(t ^ 2 / (2 * X))))) := by ring
  rw [e]
  have := mul_le_mul_of_nonneg_left hfin (by norm_num : (0 : ℝ) ≤ 2)
  convert this using 4
  ext y; simp only [Finset.mem_filter]

end bad

end P416

namespace P416

section charsum

variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]

/-- `f_χ(x) = Σ_{|v| ≤ h} χ(x)^v` -/
def fchi (χ : AddChar A ℂ) (h : ℕ) (x : A) : ℂ := ∑ v ∈ Finset.Icc (-(h : ℤ)) h, χ x ^ v

lemma norm_chi (χ : AddChar A ℂ) (x : A) : ‖χ x‖ = 1 := AddChar.norm_apply χ x

lemma chi_ne_zero (χ : AddChar A ℂ) (x : A) : χ x ≠ 0 := by
  intro h; have := norm_chi χ x; rw [h, norm_zero] at this; exact zero_ne_one this

lemma norm_fchi_le (χ : AddChar A ℂ) (h : ℕ) (x : A) : ‖fchi χ h x‖ ≤ 2 * h + 1 := by
  unfold fchi
  calc ‖∑ v ∈ Finset.Icc (-(h : ℤ)) h, χ x ^ v‖ ≤ ∑ v ∈ Finset.Icc (-(h : ℤ)) h, ‖χ x ^ v‖ :=
        norm_sum_le _ _
    _ = ∑ _v ∈ Finset.Icc (-(h : ℤ)) h, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [norm_zpow, norm_chi, one_zpow]
    _ = 2 * h + 1 := by
        rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
        have : (h : ℤ) + 1 - -(h : ℤ) = 2 * h + 1 := by ring
        rw [this]
        norm_cast

/-- residue-class count in a symmetric interval -/
lemma count_residue (o : ℕ) (ho : 1 ≤ o) (h : ℕ) (u : ℤ) :
    (((Finset.Icc (-(h : ℤ)) h).filter (fun v => (o : ℤ) ∣ u - v)).card : ℝ) ≤ 2 * h / o + 1 := by
  set T := (Finset.Icc (-(h : ℤ)) h).filter (fun v => (o : ℤ) ∣ u - v) with hT
  have ho' : (0 : ℤ) < o := by exact_mod_cast ho
  have hinj : Set.InjOn (fun v : ℤ => (v + h) / (o : ℤ)) T := by
    intro v hv v' hv' heq
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq, hT] at hv hv'
    simp only at heq
    have h1 := Int.ediv_mul_le (v + h) ho'.ne'
    have h2 := Int.lt_ediv_add_one_mul_self (v + h) ho'
    have h3 := Int.ediv_mul_le (v' + h) ho'.ne'
    have h4 := Int.lt_ediv_add_one_mul_self (v' + h) ho'
    rw [heq] at h1 h2
    have hd : (o : ℤ) ∣ v - v' := by
      have := dvd_sub hv'.2 hv.2
      have e : u - v' - (u - v) = v - v' := by ring
      rwa [e] at this
    obtain ⟨q, hq⟩ := hd
    have hlt : |v - v'| < o := by
      rw [abs_lt]; constructor <;> nlinarith
    rw [hq, abs_mul, abs_of_pos ho'] at hlt
    have hq0 : q = 0 := by
      by_contra hne
      have : 1 ≤ |q| := Int.one_le_abs hne
      nlinarith
    rw [hq0, mul_zero] at hq
    linarith
  have himg : T.image (fun v : ℤ => (v + h) / (o : ℤ)) ⊆ Finset.Icc 0 ((2 * h : ℤ) / o) := by
    intro z hz
    simp only [Finset.mem_image, hT, Finset.mem_filter, Finset.mem_Icc] at hz
    obtain ⟨v, ⟨⟨hv1, hv2⟩, _⟩, rfl⟩ := hz
    rw [Finset.mem_Icc]
    constructor
    · exact Int.ediv_nonneg (by linarith) ho'.le
    · exact Int.ediv_le_ediv ho' (by linarith)
  have hc := Finset.card_le_card himg
  rw [Finset.card_image_of_injOn hinj, Int.card_Icc] at hc
  have hdiv : (((2 * h : ℤ) / o : ℤ) : ℝ) ≤ 2 * h / o := by
    have h1 := Int.ediv_mul_le (2 * h : ℤ) ho'.ne'
    have hor : (0 : ℝ) < o := by exact_mod_cast ho
    rw [le_div_iff₀ hor]
    have : ((((2 * h : ℤ) / o : ℤ) * o : ℤ) : ℝ) ≤ ((2 * h : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at this
    linarith
  have hnn : 0 ≤ (2 * h : ℤ) / o := Int.ediv_nonneg (by positivity) ho'.le
  have : (T.card : ℤ) ≤ (2 * h : ℤ) / o + 1 := by omega
  have : (T.card : ℝ) ≤ (((2 * h : ℤ) / o : ℤ) : ℝ) + 1 := by exact_mod_cast this
  linarith


lemma normSq_fchi_eq (χ : AddChar A ℂ) (h : ℕ) (x : A) :
    ((‖fchi χ h x‖ ^ 2 : ℝ) : ℂ) =
      ∑ u ∈ Finset.Icc (-(h : ℤ)) h, ∑ v ∈ Finset.Icc (-(h : ℤ)) h, (χ ^ (u - v)) x := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  unfold fchi
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [AddChar.zpow_apply, map_zpow₀, ← AddChar.inv_apply_eq_conj, inv_zpow', ← zpow_add₀ (chi_ne_zero χ x),
    sub_eq_add_neg]

end charsum

end P416

namespace P416

section good

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

lemma card_Icc_real (h : ℕ) : ((Finset.Icc (-(h : ℤ)) h).card : ℝ) = 2 * h + 1 := by
  rw [Int.card_Icc]
  have : ((h : ℤ) + 1 - -(h : ℤ)).toNat = 2 * h + 1 := by omega
  rw [this]; push_cast; ring

lemma sum_normSq_on_good (𝒳 : Finset G) (X : ℕ) (hX : 𝒳.card = X) (δ : ℝ) (hδ : 0 ≤ δ)
    (hgood : ∀ ψ : AddChar G ℂ, ψ ≠ 1 → ‖∑ x ∈ 𝒳, ψ x‖ ≤ X * δ) (χ : AddChar G ℂ) (h : ℕ) :
    ∑ y ∈ 𝒳, ‖fchi χ h y‖ ^ 2 ≤
      X * ((2 * h + 1) * (2 * h / orderOf χ + 1) + (2 * h + 1) ^ 2 * δ) := by
  classical
  have ho : 1 ≤ orderOf χ := orderOf_pos χ
  have hC : ((∑ y ∈ 𝒳, ‖fchi χ h y‖ ^ 2 : ℝ) : ℂ) =
      ∑ u ∈ Finset.Icc (-(h : ℤ)) h, ∑ v ∈ Finset.Icc (-(h : ℤ)) h, ∑ y ∈ 𝒳, (χ ^ (u - v)) y := by
    rw [Complex.ofReal_sum]
    simp_rw [normSq_fchi_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
  have hreal : (∑ y ∈ 𝒳, ‖fchi χ h y‖ ^ 2 : ℝ) = ‖((∑ y ∈ 𝒳, ‖fchi χ h y‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
  rw [hreal, hC]
  have hterm : ∀ u v : ℤ, ‖∑ y ∈ 𝒳, (χ ^ (u - v)) y‖ ≤
      if (orderOf χ : ℤ) ∣ u - v then (X : ℝ) else X * δ := by
    intro u v
    split_ifs with hd
    · have h1 : χ ^ (u - v) = 1 := (orderOf_dvd_iff_zpow_eq_one).mp hd
      rw [h1]
      simp only [AddChar.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one, hX]
      simp
    · apply hgood
      intro h1
      exact hd ((orderOf_dvd_iff_zpow_eq_one).mpr h1)
  calc ‖∑ u ∈ Finset.Icc (-(h : ℤ)) h, ∑ v ∈ Finset.Icc (-(h : ℤ)) h, ∑ y ∈ 𝒳, (χ ^ (u - v)) y‖
      ≤ ∑ u ∈ Finset.Icc (-(h : ℤ)) h, ∑ v ∈ Finset.Icc (-(h : ℤ)) h,
          ‖∑ y ∈ 𝒳, (χ ^ (u - v)) y‖ := by
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun u _ => norm_sum_le _ _)
    _ ≤ ∑ u ∈ Finset.Icc (-(h : ℤ)) h, ∑ v ∈ Finset.Icc (-(h : ℤ)) h,
          (if (orderOf χ : ℤ) ∣ u - v then (X : ℝ) else X * δ) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hterm u v
    _ ≤ ∑ _u ∈ Finset.Icc (-(h : ℤ)) h, ((X : ℝ) * (2 * h / orderOf χ + 1) + X * δ * (2 * h + 1)) := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        have h1 := count_residue (orderOf χ) ho h u
        have h2 : (((Finset.Icc (-(h : ℤ)) h).filter (fun v => ¬ (orderOf χ : ℤ) ∣ u - v)).card : ℝ) ≤
            2 * h + 1 := by
          rw [← card_Icc_real h]; exact_mod_cast Finset.card_filter_le _ _
        have hX0 : (0 : ℝ) ≤ X := by positivity
        have hXδ : (0 : ℝ) ≤ X * δ := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h1 hX0, mul_le_mul_of_nonneg_left h2 hXδ]
    _ = X * ((2 * h + 1) * (2 * h / orderOf χ + 1) + (2 * h + 1) ^ 2 * δ) := by
        rw [Finset.sum_const, nsmul_eq_mul, card_Icc_real]; ring

end good

end P416

namespace P416

section cond

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

lemma good_numeric (h : ℕ) (hh1 : 1 ≤ h) (δ : ℝ) (hδ : 0 < δ) (o : ℕ) (ho : 1 / δ ≤ o)
    (hh : 1 / δ ≤ h) :
    (2 * h + 1) * (2 * h / o + 1) + (2 * (h : ℝ) + 1) ^ 2 * δ ≤ 18 * h ^ 2 * δ := by
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh1
  have ho0 : (0 : ℝ) < o := lt_of_lt_of_le (by positivity) ho
  have h1 : 2 * (h : ℝ) / o ≤ 2 * h * δ := by
    rw [div_le_iff₀ ho0]
    have : 1 ≤ δ * o := by rw [div_le_iff₀ hδ] at ho; linarith
    nlinarith
  have h2 : (1 : ℝ) ≤ h * δ := by rw [div_le_iff₀ hδ] at hh; linarith
  have h3 : 2 * (h : ℝ) / o + 1 ≤ 3 * h * δ := by linarith
  have h4 : 2 * (h : ℝ) + 1 ≤ 3 * h := by linarith
  have h5 : (2 * (h : ℝ) + 1) * (2 * h / o + 1) ≤ 3 * h * (3 * h * δ) := by
    apply mul_le_mul h4 h3 (by positivity) (by positivity)
  have h6 : (2 * (h : ℝ) + 1) ^ 2 * δ ≤ (3 * h) ^ 2 * δ := by
    apply mul_le_mul_of_nonneg_right _ hδ.le
    exact pow_le_pow_left₀ (by positivity) h4 2
  nlinarith

lemma Fchi_zero (χ : AddChar G ℂ) (h : ℕ) {d : ℕ} (x : Fin d → G) :
    Fchi χ h x (Fin.elim0 : Fin 0 → G) = ∏ i, fchi χ h (x i) := by
  unfold Fchi; rw [Fin.prod_univ_zero, mul_one]; rfl

lemma condExp_re (𝒳 : Finset G) (X d : ℕ) (hX : 𝒳.card = X) (χ : AddChar G ℂ) (h : ℕ) :
    (condExp d 𝒳 (fun g => ((‖Fchi χ h g (Fin.elim0 : Fin 0 → G)‖ ^ 2 : ℝ) : ℂ))).re =
      (∑ y ∈ 𝒳, ‖fchi χ h y‖ ^ 2) ^ d / (X : ℝ) ^ d := by
  unfold condExp
  have hs : ∑ x ∈ Fintype.piFinset (fun _ : Fin d => 𝒳),
      ((‖Fchi χ h x (Fin.elim0 : Fin 0 → G)‖ ^ 2 : ℝ) : ℂ) =
      (((∑ y ∈ 𝒳, ‖fchi χ h y‖ ^ 2) ^ d : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sum]
    congr 1
    simp only [Fchi, fchi, Fin.prod_univ_zero, mul_one, norm_prod, ← Finset.prod_pow]
    rw [← Finset.prod_univ_sum (fun (_ : Fin d) => 𝒳)
      (fun _ y => ‖∑ v ∈ Finset.Icc (-(h : ℤ)) h, χ y ^ v‖ ^ 2)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hs, hX]
  have : (1 / ((X : ℂ) ^ d)) = (((1 / ((X : ℝ) ^ d)) : ℝ) : ℂ) := by push_cast; rfl
  rw [this, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

lemma condExp_bound (𝒳 : Finset G) (X d : ℕ) (hX : 𝒳.card = X) (hXpos : 0 < X) (δ : ℝ)
    (hδ : 0 < δ) (hgood : ∀ ψ : AddChar G ℂ, ψ ≠ 1 → ‖∑ x ∈ 𝒳, ψ x‖ ≤ X * δ)
    (χ : AddChar G ℂ) (h : ℕ) (hh1 : 1 ≤ h) (hord : 1 / δ ≤ orderOf χ) (hh : 1 / δ ≤ h) :
    (condExp d 𝒳 (fun g => ((‖Fchi χ h g (Fin.elim0 : Fin 0 → G)‖ ^ 2 : ℝ) : ℂ))).re ≤
      (18 * h ^ 2 * δ) ^ d := by
  rw [condExp_re 𝒳 X d hX χ h]
  have hS := sum_normSq_on_good 𝒳 X hX δ hδ.le hgood χ h
  have hn := good_numeric h hh1 δ hδ (orderOf χ) hord hh
  have hXr : (0 : ℝ) < X := by exact_mod_cast hXpos
  have hS' : ∑ y ∈ 𝒳, ‖fchi χ h y‖ ^ 2 ≤ X * (18 * h ^ 2 * δ) :=
    le_trans hS (mul_le_mul_of_nonneg_left hn hXr.le)
  rw [div_le_iff₀ (by positivity), ← mul_pow, mul_comm _ (X : ℝ)]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hS' d

end cond

end P416

namespace P416

section numerics

lemma log_le_four_qroot (n : ℝ) (hn : 0 < n) :
    Real.log n ≤ 4 * Real.sqrt (Real.sqrt n) := by
  set q := Real.sqrt (Real.sqrt n) with hq
  have hq0 : 0 < q := by positivity
  have hq4 : q ^ 4 = n := by
    rw [hq, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity),
      Real.sq_sqrt hn.le]
  have h1 : Real.log n = 4 * Real.log q := by
    rw [← hq4, Real.log_pow]; push_cast; ring
  have h2 := Real.log_le_sub_one_of_pos hq0
  rw [h1]; linarith

/-- `16 n^{1000√n} ≤ 2^n` for `n ≥ 6000⁴` -/
lemma num_C (n : ℕ) (hn : (6000 : ℝ) ^ 4 ≤ n) :
    16 * Real.exp (1000 * Real.sqrt n * Real.log n) ≤ (2 : ℝ) ^ n := by
  have hn0 : (0 : ℝ) < n := by linarith [show (0 : ℝ) < 6000 ^ 4 by norm_num]
  set q := Real.sqrt (Real.sqrt n) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hq4 : q ^ 4 = n := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hq2, Real.sq_sqrt hn0.le]
  have hq6000 : (6000 : ℝ) ≤ q := by
    by_contra h
    push_neg at h
    have : q ^ 4 < 6000 ^ 4 := pow_lt_pow_left₀ h hq0 (by norm_num)
    linarith
  have hL := log_le_four_qroot n hn0
  rw [← hq] at hL
  have h2 : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hl2 : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h16 : (16 : ℝ) = Real.exp (Real.log 16) := (Real.exp_log (by norm_num)).symm
  have hl16 : Real.log 16 < 3 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h5 := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num : (3 : ℕ) ≠ 0)
    rw [h3]; norm_num at h5 ⊢; linarith
  rw [h2, h16, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : Real.sqrt n = q ^ 2 := hq2.symm
  rw [hsq]
  have h3 : 1000 * q ^ 2 * Real.log n ≤ 4000 * q ^ 3 := by
    have : 0 ≤ q ^ 2 := by positivity
    nlinarith
  have h4 : 4000 * q ^ 3 + 3 ≤ 0.69 * q ^ 4 := by
    have hq3 : 0 ≤ q ^ 3 := by positivity
    nlinarith
  have h5 : 0.69 * (n : ℝ) ≤ n * Real.log 2 := by
    nlinarith
  rw [hq4] at h4
  linarith

/-- `48 n e^{20 d} ≤ n^{500√n}` -/
lemma num_D (n : ℕ) (c : ℝ) (hc : 0 < c) (hn : (45 + 29 * c) ^ 2 ≤ n) (hn3 : 3 ≤ n) :
    48 * n * Real.exp (20 * (dParam n c : ℝ)) ≤ Real.exp (500 * Real.sqrt n * Real.log n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hL1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    have := Real.exp_one_lt_d9; linarith
  have hsq : 45 + 29 * c ≤ Real.sqrt n := by
    rw [show 45 + 29 * c = Real.sqrt ((45 + 29 * c) ^ 2) by rw [Real.sqrt_sq (by linarith)]]
    exact Real.sqrt_le_sqrt hn
  -- bound on `d`
  have hl2 : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlog2 : log2 n ≤ 1.45 * Real.log n := by
    unfold log2
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith
  have hlog2nn : 0 ≤ c * log2 n := by
    apply mul_nonneg hc.le
    unfold log2; exact Real.logb_nonneg (by norm_num) (by linarith)
  have hd : (dParam n c : ℝ) ≤ Real.sqrt n + 2 + 1.45 * c * Real.log n := by
    unfold dParam
    push_cast
    have h1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg (n : ℝ))
    have h2 := Nat.ceil_lt_add_one hlog2nn
    nlinarith
  have h48 : (48 : ℝ) * n = Real.exp (Real.log 48 + Real.log n) := by
    rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hn0]
  have hl48 : Real.log 48 < 4 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h5 := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num : (4 : ℕ) ≠ 0)
    rw [h4]; norm_num at h5 ⊢; linarith
  rw [h48, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hs0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hL1 hs0, mul_le_mul_of_nonneg_right hsq (by linarith : (0:ℝ) ≤ Real.log n)]

/-- `N (√18)^d e^{−5d²} ≤ e^{−4d²}` for `N ≤ 2^{d²}`, `d ≥ 5` -/
lemma num_E (d : ℕ) (hd : 5 ≤ d) (N : ℝ) (hN : N ≤ (2 : ℝ) ^ (d ^ 2)) (hN0 : 0 ≤ N) :
    N * (Real.sqrt 18 ^ d * Real.exp (-(5 * (d : ℝ) ^ 2))) ≤ Real.exp (-4 * (d : ℝ) ^ 2) := by
  have hdr : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (2 : ℝ) ^ (d ^ 2) ≤ Real.exp (0.7 * (d : ℝ) ^ 2) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have := Real.log_two_lt_d9
    push_cast
    have : (0 : ℝ) ≤ (d : ℝ) ^ 2 := by positivity
    nlinarith
  have h18 : Real.sqrt 18 ^ d ≤ Real.exp (1.5 * d) := by
    have : Real.sqrt 18 ≤ Real.exp 1.5 := by
      rw [Real.sqrt_le_left (by positivity)]
      have h3 : Real.exp 1.5 ^ 2 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      have h4 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h5 := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num : (3 : ℕ) ≠ 0)
      rw [h4]; norm_num at h5 ⊢; linarith
    calc Real.sqrt 18 ^ d ≤ Real.exp 1.5 ^ d := pow_le_pow_left₀ (Real.sqrt_nonneg _) this d
      _ = Real.exp (1.5 * d) := by rw [← Real.exp_nat_mul]; ring_nf
  calc N * (Real.sqrt 18 ^ d * Real.exp (-(5 * (d : ℝ) ^ 2)))
      ≤ Real.exp (0.7 * (d : ℝ) ^ 2) * (Real.exp (1.5 * d) * Real.exp (-(5 * (d : ℝ) ^ 2))) := by
        apply mul_le_mul (le_trans hN h2) _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right h18 (by positivity)
    _ = Real.exp (0.7 * (d : ℝ) ^ 2 + 1.5 * d - 5 * (d : ℝ) ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-4 * (d : ℝ) ^ 2) := by
        apply Real.exp_le_exp.mpr; nlinarith

end numerics

end P416

namespace P416

section assembly

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

open Classical in
lemma probSubset_compl (X : ℕ) (hXN : X ≤ Fintype.card G) (E B : Finset G → Prop)
    (hEB : ∀ 𝒳 ∈ subsetsOfSize G X, ¬ B 𝒳 → E 𝒳) :
    1 - probSubset X B ≤ probSubset X E := by
  unfold probSubset
  have hpos : (0 : ℝ) < (subsetsOfSize G X).card := by
    unfold subsetsOfSize
    rw [Finset.card_powersetCard, Finset.card_univ]
    exact_mod_cast Nat.choose_pos hXN
  have h1 := Finset.card_filter_add_card_filter_not (s := subsetsOfSize G X) (fun 𝒳 => B 𝒳)
  have h2 : (subsetsOfSize G X).filter (fun 𝒳 => ¬ B 𝒳) ⊆ (subsetsOfSize G X).filter E := by
    intro 𝒳 h𝒳
    have := Finset.mem_filter.mp h𝒳
    exact Finset.mem_filter.mpr ⟨this.1, hEB 𝒳 this.1 this.2⟩
  have h3 := Finset.card_le_card h2
  rw [one_sub_div hpos.ne', div_le_div_iff_of_pos_right hpos]
  have h4 : ((subsetsOfSize G X).card : ℝ) - ((subsetsOfSize G X).filter B).card =
      ((subsetsOfSize G X).filter (fun 𝒳 => ¬ B 𝒳)).card := by
    rw [← h1]; push_cast; ring
  rw [h4]
  exact_mod_cast h3

end assembly

section nums2

lemma fail_num (N n : ℕ) (hN0 : 0 < N) (hN : (N : ℝ) ≤ (2 : ℝ) ^ n) (hn3 : 10 ≤ n) (Y : ℝ)
    (hY : 12 * (n : ℝ) ≤ Y) : 8 * (N : ℝ) * Real.exp (-Y) ≤ (N : ℝ) ^ (-15 : ℤ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hn3r : (10 : ℝ) ≤ n := by exact_mod_cast hn3
  have h5 : (N : ℝ) ^ 16 ≤ ((2 : ℝ) ^ n) ^ 16 := pow_le_pow_left₀ hNr.le hN 16
  have h6 : ((2 : ℝ) ^ n) ^ 16 = Real.exp (16 * n * Real.log 2) := by
    rw [← pow_mul, ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul,
      Real.exp_log (by norm_num)]
    push_cast; ring_nf
  have h7 : (8 : ℝ) ≤ Real.exp (0.9 * n) := by
    have h8 := Real.add_one_le_exp (0.9 * (n : ℝ))
    have h9 : Real.exp (0.9 * (n : ℝ)) = Real.exp (0.3 * n) ^ 3 := by
      rw [← Real.exp_nat_mul]; ring_nf
    have h10 := Real.add_one_le_exp (0.3 * (n : ℝ))
    have h11 : (4 : ℝ) ≤ Real.exp (0.3 * n) := by linarith
    rw [h9]
    have := pow_le_pow_left₀ (by norm_num) h11 3
    norm_num at this ⊢
    linarith
  have hl2 := Real.log_two_lt_d9
  have h12 : 0.9 * (n : ℝ) + 16 * n * Real.log 2 ≤ 12 * n := by nlinarith
  have h4 : 8 * (N : ℝ) ^ 16 ≤ Real.exp (12 * n) := by
    calc 8 * (N : ℝ) ^ 16 ≤ Real.exp (0.9 * n) * Real.exp (16 * n * Real.log 2) := by
          rw [← h6]; exact mul_le_mul h7 h5 (by positivity) (by positivity)
      _ = Real.exp (0.9 * n + 16 * n * Real.log 2) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (12 * n) := Real.exp_le_exp.mpr h12
  have h3 : Real.exp (-Y) ≤ Real.exp (-(12 * n)) := Real.exp_le_exp.mpr (by linarith)
  have hN15 : (N : ℝ) ^ (-15 : ℤ) = 1 / (N : ℝ) ^ 15 := by
    rw [zpow_neg, zpow_ofNat, one_div]
  rw [hN15, le_div_iff₀ (by positivity)]
  have he : Real.exp (12 * (n : ℝ)) * Real.exp (-(12 * n)) = 1 := by
    rw [← Real.exp_add]; simp
  calc 8 * (N : ℝ) * Real.exp (-Y) * (N : ℝ) ^ 15
      ≤ 8 * (N : ℝ) * Real.exp (-(12 * n)) * (N : ℝ) ^ 15 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 8 * (N : ℝ) ^ 16 * Real.exp (-(12 * n)) := by ring
    _ ≤ Real.exp (12 * n) * Real.exp (-(12 * n)) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = 1 := he

lemma twelve_num (n d : ℝ) (X : ℝ) (hX : 48 * n * Real.exp (20 * d) ≤ X) :
    12 * n ≤ X * Real.exp (-(20 * d)) / 4 := by
  have he : Real.exp (20 * d) * Real.exp (-(20 * d)) = 1 := by rw [← Real.exp_add]; simp
  have := mul_le_mul_of_nonneg_right hX (Real.exp_pos (-(20 * d))).le
  have e2 : 48 * n * Real.exp (20 * d) * Real.exp (-(20 * d)) = 48 * n := by
    rw [mul_assoc, he, mul_one]
  rw [e2] at this
  linarith

lemma t2_eq (X δ : ℝ) (hX : 0 < X) (d : ℝ) (hδ : δ = Real.exp (-(10 * d))) :
    (X * δ / Real.sqrt 2) ^ 2 / (2 * X) = X * Real.exp (-(20 * d)) / 4 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd : δ ^ 2 = Real.exp (-(20 * d)) := by
    rw [hδ, ← Real.exp_nat_mul]; ring_nf
  rw [div_pow, mul_pow, hs, hd]
  field_simp
  ring

lemma X_sq_num (X E P N : ℝ) (hE1 : 1 ≤ E) (hX : X ≤ 2 * E) (hX0 : 0 ≤ X)
    (hP : 16 * E ^ 2 ≤ P) (hPN : P < 2 * N) : 2 * X ^ 2 ≤ N := by
  have : X ^ 2 ≤ 4 * E ^ 2 := by nlinarith
  linarith

end nums2

end P416

namespace P416

section goodE

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

lemma card_addChar_eq : Nat.card (AddChar G ℂ) = Fintype.card G := by
  have := @AddChar.card_eq G _ _
  rw [Nat.card_eq_fintype_card]
  convert this

lemma good_imp_E (𝒳 : Finset G) (X d : ℕ) (hcard : 𝒳.card = X) (hXpos : 0 < X) (hd5 : 5 ≤ d)
    (hNd : (Fintype.card G : ℝ) ≤ (2 : ℝ) ^ (d ^ 2))
    (hgood : ∀ ψ : AddChar G ℂ, ψ ≠ 1 → ‖∑ x ∈ 𝒳, ψ x‖ ≤ X * Real.exp (-(10 * (d : ℝ))))
    (K : AddSubgroup G) (M : ℕ) :
    ∀ h : ℕ, Real.exp (31 * (d : ℝ)) ≤ h →
      ∑ᶠ χ ∈ {χ : AddChar G ℂ | χ ∈ charA M K ∧ Real.exp (10 * (d : ℝ)) ≤ (orderOf χ : ℝ)},
        Real.sqrt (condExp d 𝒳
          (fun g => ((‖Fchi χ h g (Fin.elim0 : Fin 0 → G)‖ ^ 2 : ℝ) : ℂ))).re ≤
      1 * (h : ℝ) ^ d * Real.exp (-4 * (d : ℝ) ^ 2) := by
  intro h hh
  set δ := Real.exp (-(10 * (d : ℝ))) with hδdef
  have hδ : 0 < δ := Real.exp_pos _
  have hδinv : 1 / δ = Real.exp (10 * (d : ℝ)) := by rw [hδdef, Real.exp_neg, one_div, inv_inv]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hh1 : 1 ≤ h := by
    have : (1 : ℝ) ≤ Real.exp (31 * (d : ℝ)) := Real.one_le_exp (by positivity)
    exact_mod_cast le_trans this hh
  have hhδ : 1 / δ ≤ h := by
    rw [hδinv]
    exact le_trans (Real.exp_le_exp.mpr (by linarith)) hh
  set B : ℝ := (h : ℝ) ^ d * (Real.sqrt 18 ^ d * Real.exp (-(5 * (d : ℝ) ^ 2))) with hB
  have hB0 : 0 ≤ B := by positivity
  have hterm : ∀ χ ∈ {χ : AddChar G ℂ | χ ∈ charA M K ∧ Real.exp (10 * (d : ℝ)) ≤ (orderOf χ : ℝ)},
      Real.sqrt (condExp d 𝒳
        (fun g => ((‖Fchi χ h g (Fin.elim0 : Fin 0 → G)‖ ^ 2 : ℝ) : ℂ))).re ≤ B := by
    intro χ hχ
    have hord : 1 / δ ≤ orderOf χ := by rw [hδinv]; exact hχ.2
    have hb := condExp_bound 𝒳 X d hcard hXpos δ hδ hgood χ h hh1 hord hhδ
    refine le_trans (Real.sqrt_le_sqrt hb) ?_
    set y : ℝ := Real.sqrt 18 * h * Real.exp (-(5 * (d : ℝ))) with hy
    have hy0 : 0 ≤ y := by positivity
    have hy2 : y ^ 2 = 18 * (h : ℝ) ^ 2 * δ := by
      rw [hy, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), hδdef, ← Real.exp_nat_mul]
      ring_nf
    have hyd : (18 * (h : ℝ) ^ 2 * δ) ^ d = (y ^ d) ^ 2 := by
      rw [← hy2, ← pow_mul, ← pow_mul, mul_comm]
    rw [hyd, Real.sqrt_sq (by positivity), hB, hy, mul_pow, mul_pow, ← Real.exp_nat_mul]
    have : (d : ℝ) * -(5 * (d : ℝ)) = -(5 * (d : ℝ) ^ 2) := by ring
    rw [this]
    ring_nf
    exact le_rfl
  haveI : Fintype (AddChar G ℂ) := Fintype.ofFinite _
  set SA := {χ : AddChar G ℂ | χ ∈ charA M K ∧ Real.exp (10 * (d : ℝ)) ≤ (orderOf χ : ℝ)}
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite SA)]
  have hcardS : (((Set.toFinite SA).toFinset).card : ℝ) ≤ Fintype.card G := by
    have h1 := Finset.card_le_univ ((Set.toFinite SA).toFinset)
    have h2 : Fintype.card (AddChar G ℂ) = Fintype.card G := by
      rw [Fintype.card_eq_nat_card]; exact card_addChar_eq
    rw [h2] at h1
    exact_mod_cast h1
  calc ∑ χ ∈ (Set.toFinite SA).toFinset, Real.sqrt (condExp d 𝒳
          (fun g => ((‖Fchi χ h g (Fin.elim0 : Fin 0 → G)‖ ^ 2 : ℝ) : ℂ))).re
      ≤ ∑ _χ ∈ (Set.toFinite SA).toFinset, B :=
        Finset.sum_le_sum fun χ hχ => hterm χ ((Set.Finite.mem_toFinset _).mp hχ)
    _ = ((Set.toFinite SA).toFinset).card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Fintype.card G * B := mul_le_mul_of_nonneg_right hcardS hB0
    _ = (h : ℝ) ^ d * (Fintype.card G * (Real.sqrt 18 ^ d * Real.exp (-(5 * (d : ℝ) ^ 2)))) := by
        rw [hB]; ring
    _ ≤ (h : ℝ) ^ d * Real.exp (-4 * (d : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (num_E d hd5 _ hNd (by positivity)) (by positivity)
    _ = 1 * (h : ℝ) ^ d * Real.exp (-4 * (d : ℝ) ^ 2) := by ring

end goodE

end P416


open P416 in
/-- arXiv:2609.36480v2, Proposition 4.16 (high-order character bound). -/
theorem solution : ∃ C₁ C₂ : ℝ, ∀ c : ℝ, 0 < c → ∃ n₀ : ℕ,
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
    n₀ ≤ Nat.clog 2 (Fintype.card G) → ∀ (K : AddSubgroup G) (M : ℕ), 1 ≤ M →
    1 - C₁ * (Fintype.card G : ℝ) ^ (-15 : ℤ) ≤
      probSubset (Xparam (Nat.clog 2 (Fintype.card G))) (fun 𝒳 => ∀ h : ℕ,
        Real.exp (31 * (dParam (Nat.clog 2 (Fintype.card G)) c : ℝ)) ≤ h →
        ∑ᶠ χ ∈ {χ : AddChar G ℂ | χ ∈ charA M K ∧
            Real.exp (10 * (dParam (Nat.clog 2 (Fintype.card G)) c : ℝ)) ≤ (orderOf χ : ℝ)},
          Real.sqrt (condExp (dParam (Nat.clog 2 (Fintype.card G)) c) 𝒳
            (fun g => ((‖Fchi χ h g (Fin.elim0 : Fin 0 → G)‖ ^ 2 : ℝ) : ℂ))).re ≤
        C₂ * (h : ℝ) ^ (dParam (Nat.clog 2 (Fintype.card G)) c) *
          Real.exp (-4 * (dParam (Nat.clog 2 (Fintype.card G)) c : ℝ) ^ 2)) := by
  refine ⟨1, 1, fun c hc => ⟨⌈(6000 : ℝ) ^ 4 + (45 + 29 * c) ^ 2⌉₊ + 3, ?_⟩⟩
  intro G _ _ _ hn0 K M _
  classical
  set N := Fintype.card G with hNdef
  set n := Nat.clog 2 N with hndef
  set d := dParam n c with hddef
  set X := Xparam n with hXdef
  -- sizes
  have hnr : (6000 : ℝ) ^ 4 + (45 + 29 * c) ^ 2 ≤ n := by
    have h1 := Nat.le_ceil ((6000 : ℝ) ^ 4 + (45 + 29 * c) ^ 2)
    have h2 : ((⌈(6000 : ℝ) ^ 4 + (45 + 29 * c) ^ 2⌉₊ : ℕ) : ℝ) ≤ n := by
      exact_mod_cast le_trans (Nat.le_add_right _ _) hn0
    linarith
  have hsq0 : (0 : ℝ) ≤ (45 + 29 * c) ^ 2 := sq_nonneg _
  have h6000 : (0 : ℝ) ≤ 6000 ^ 4 := by norm_num
  have hn6000 : (6000 : ℝ) ^ 4 ≤ n := by linarith
  have hnc : (45 + 29 * c) ^ 2 ≤ (n : ℝ) := by linarith
  have hn10 : 10 ≤ n := by
    have : (10 : ℝ) ≤ n := le_trans (by norm_num) hn6000
    exact_mod_cast this
  have hn3 : 3 ≤ n := by omega
  have hn0r : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN2 : N ≤ 2 ^ n := Nat.le_pow_clog one_lt_two N
  have hN1 : 1 < N := by
    by_contra h
    push_neg at h
    have : n = 0 := by rw [hndef]; exact Nat.clog_of_right_le_one h 2
    omega
  have hNlow : 2 ^ (n - 1) < N := Nat.pow_pred_clog_lt_self one_lt_two hN1
  have hN2r : (N : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hN2
  have hNlowr : (2 : ℝ) ^ n < 2 * N := by
    have e : 2 ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h2 : (2 : ℕ) ^ n < 2 * N := by rw [e]; omega
    exact_mod_cast h2
  -- `d`
  have hsqrtn : Real.sqrt n ≤ d := by
    rw [hddef]; unfold dParam; push_cast
    have h1 := Nat.le_ceil (Real.sqrt (n : ℝ))
    have h2 : (0 : ℝ) ≤ (⌈c * log2 n⌉₊ : ℝ) := Nat.cast_nonneg _
    linarith
  have hsq6000 : (6000 : ℝ) ^ 2 ≤ Real.sqrt n := by
    rw [show (6000 : ℝ) ^ 2 = Real.sqrt ((6000 ^ 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by rw [← pow_mul]; exact hn6000)
  have hd5 : 5 ≤ d := by
    have : (5 : ℝ) ≤ d := le_trans (le_trans (by norm_num) hsq6000) hsqrtn
    exact_mod_cast this
  have hnd : n ≤ d ^ 2 := by
    have : (n : ℝ) ≤ (d : ℝ) ^ 2 := by
      calc (n : ℝ) = Real.sqrt n ^ 2 := (Real.sq_sqrt hn0r.le).symm
        _ ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrtn 2
    exact_mod_cast this
  have hNd : (N : ℝ) ≤ (2 : ℝ) ^ (d ^ 2) :=
    le_trans hN2r (pow_le_pow_right₀ (by norm_num) hnd)
  -- `X`
  set E := Real.exp (500 * Real.sqrt n * Real.log n) with hEdef
  have hpow : (n : ℝ) ^ (500 * Real.sqrt n) = E := by
    rw [hEdef, Real.rpow_def_of_pos hn0r]; ring_nf
  have hE1 : (1 : ℝ) ≤ E := by
    apply Real.one_le_exp
    have : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
    positivity
  have hXlow : E ≤ X := by
    rw [← hpow, hXdef]; exact Nat.le_ceil _
  have hXup : (X : ℝ) ≤ 2 * E := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (n : ℝ) ^ (500 * Real.sqrt n) by positivity)
    rw [hpow] at h1
    have h2 : (X : ℝ) = (⌈(n : ℝ) ^ (500 * Real.sqrt n)⌉₊ : ℝ) := rfl
    rw [h2, hpow]; linarith
  have hXpos : 0 < X := by
    have : (0 : ℝ) < X := by linarith
    exact_mod_cast this
  have hC : 2 * X ^ 2 ≤ N := by
    have h1 := num_C n hn6000
    have hE2 : Real.exp (1000 * Real.sqrt n * Real.log n) = E ^ 2 := by
      rw [hEdef, ← Real.exp_nat_mul]; ring_nf
    rw [hE2] at h1
    have := X_sq_num X E ((2 : ℝ) ^ n) N hE1 hXup (Nat.cast_nonneg X) h1 hNlowr
    exact_mod_cast this
  have hXN : X ≤ N := by
    have : X ≤ X ^ 2 := by nlinarith
    omega
  -- the bad event and its probability
  set δ := Real.exp (-(10 * (d : ℝ))) with hδdef
  have hδ : 0 < δ := Real.exp_pos _
  set t := X * δ / Real.sqrt 2 with htdef
  have hXr : (0 : ℝ) < X := by exact_mod_cast hXpos
  have ht : 0 < t := by positivity
  have hst : Real.sqrt 2 * t = X * δ := by
    rw [htdef]; field_simp
  have hbad := prob_bad_le X hXpos hC t ht
  have hfail : 8 * (N : ℝ) * Real.exp (-(t ^ 2 / (2 * X))) ≤ (N : ℝ) ^ (-15 : ℤ) := by
    rw [htdef, t2_eq X δ hXr d hδdef]
    have hD := num_D n c hc hnc hn3
    rw [← hddef] at hD
    have h12 := twelve_num n d X (le_trans hD hXlow)
    exact fail_num N n (by omega) hN2r hn10 _ h12
  have hcompl := probSubset_compl X hXN _ (fun 𝒳 : Finset G => ∃ ψ : AddChar G ℂ, ψ ≠ 1 ∧
      Real.sqrt 2 * t < ‖∑ x ∈ 𝒳, ψ x‖) (by
    intro 𝒳 h𝒳 hnot
    have hcard : 𝒳.card = X := by
      unfold subsetsOfSize at h𝒳; rw [Finset.mem_powersetCard] at h𝒳; exact h𝒳.2
    have hgood : ∀ ψ : AddChar G ℂ, ψ ≠ 1 → ‖∑ x ∈ 𝒳, ψ x‖ ≤ X * δ := by
      intro ψ hψ
      by_contra hlt
      push_neg at hlt
      exact hnot ⟨ψ, hψ, by rw [hst]; exact hlt⟩
    exact good_imp_E 𝒳 X d hcard hXpos hd5 hNd hgood K M)
  have : 1 - 1 * (N : ℝ) ^ (-15 : ℤ) ≤ 1 - probSubset X (fun 𝒳 : Finset G => ∃ ψ : AddChar G ℂ,
      ψ ≠ 1 ∧ Real.sqrt 2 * t < ‖∑ x ∈ 𝒳, ψ x‖) := by
    linarith
  exact le_trans this hcompl
