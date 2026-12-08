-- Prove2me | solution 1 for Width4HSG.Main.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:51:34.712518+00:00
-- url     : https://prove2.me/submissions/de6c7f32-f92e-4e81-973c-94d693e5f9d9

import Mathlib
import Definitions.hex_a4.hex_38.Def_Width4HSG_Main_SmallBias

set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace W35
open Width4HSG.Main

lemma parseval {G L : Type*} [Fintype G] [Fintype L] [DecidableEq G] (χ : L → G → ℝ) (N : ℝ)
    (orth : ∀ z z', ∑ l, χ l z * χ l z' = if z = z' then N else 0) (d : G → ℝ) :
    ∑ l, (∑ z, d z * χ l z) ^ 2 = N * ∑ z, d z ^ 2 := by
  calc ∑ l, (∑ z, d z * χ l z) ^ 2 = ∑ l, ∑ z, ∑ z', d z * d z' * (χ l z * χ l z') := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => by ring
    _ = ∑ z, ∑ z', d z * d z' * ∑ l, χ l z * χ l z' := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z' _ => by rw [Finset.mul_sum]
    _ = N * ∑ z, d z ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [orth, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        ring

lemma l1_le {G L : Type*} [Fintype G] [Fintype L] [DecidableEq G] (χ : L → G → ℝ)
    (orth : ∀ z z', ∑ l, χ l z * χ l z' = if z = z' then (Fintype.card G : ℝ) else 0)
    (d : G → ℝ) :
    ∑ z, |d z| ≤ Real.sqrt (∑ l, (∑ z, d z * χ l z) ^ 2) := by
  rw [parseval χ _ orth d]
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset G)) (f := fun z => |d z|)
  simpa [sq_abs] using this

lemma sum_toReal {β : Type} [Fintype β] (P : PMF β) : ∑ x, (P x).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top P a)]
  have : ∑ a, P a = 1 := by rw [← PMF.tsum_coe P, tsum_fintype]
  rw [this]; simp

lemma map_toReal {α β : Type} [Fintype α] [DecidableEq β] (P : PMF α) (f : α → β) (b : β) :
    ((P.map f) b).toReal = ∑ a, if f a = b then (P a).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : f a = b
    · simp [h]
    · have : b ≠ f a := fun h' => h h'.symm
      simp [h, this]
  · intro a _; split_ifs <;> simp [P.apply_ne_top]

lemma exp_map {β γ : Type} [Fintype β] [Fintype γ] [DecidableEq γ] (D : PMF β) (r : β → γ)
    (F : γ → ℝ) : expectation (D.map r) F = expectation D (fun x => F (r x)) := by
  unfold expectation
  simp only [map_toReal, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [ite_mul]

section cube
variable {α : Type} [Fintype α] [DecidableEq α]

lemma char_prod (S : Finset α) (x : α → Bool) :
    character S x = ∏ i ∈ S, (if x i then (-1 : ℝ) else 1) := by
  unfold character
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

lemma card_cube : (Fintype.card (α → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card α := by
  simp

lemma orth (z z' : α → Bool) :
    ∑ T : Finset α, character T z * character T z' =
      if z = z' then (Fintype.card (α → Bool) : ℝ) else 0 := by
  have h1 : ∀ T : Finset α, character T z * character T z' =
      ∏ i ∈ T, (if z i = z' i then (1 : ℝ) else -1) := by
    intro T; rw [char_prod, char_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases z i <;> cases z' i <;> simp
  simp only [h1]
  have h2 := Finset.prod_one_add (s := (Finset.univ : Finset α))
    (f := fun i => if z i = z' i then (1 : ℝ) else -1)
  rw [Finset.powerset_univ] at h2
  rw [← h2]
  split_ifs with h
  · subst h
    rw [card_cube]
    simp
    norm_num
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    apply Finset.prod_eq_zero (Finset.mem_univ i); simp [hi]

lemma char_empty (x : α → Bool) : character (∅ : Finset α) x = 1 := by
  simp [character]

lemma unif_toReal (z : α → Bool) :
    ((PMF.uniformOfFintype (α → Bool)) z).toReal = (Fintype.card (α → Bool) : ℝ)⁻¹ := by
  simp [PMF.uniformOfFintype_apply]

lemma exp_empty (P : PMF (α → Bool)) : expectation P (character (∅ : Finset α)) = 1 := by
  unfold expectation; simp [char_empty, sum_toReal]

lemma unif_char (T : Finset α) (hT : T.Nonempty) :
    expectation (PMF.uniformOfFintype (α → Bool)) (character T) = 0 := by
  have hN : (0 : ℝ) < (Fintype.card (α → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hp := parseval (fun (T : Finset α) (z : α → Bool) => character T z)
    (Fintype.card (α → Bool) : ℝ) orth
    (fun z => ((PMF.uniformOfFintype (α → Bool)) z).toReal)
  have h1 : (Fintype.card (α → Bool) : ℝ) *
      ∑ z : α → Bool, ((PMF.uniformOfFintype (α → Bool)) z).toReal ^ 2 = 1 := by
    simp only [unif_toReal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  rw [h1] at hp
  have h2 : ∀ S : Finset α, ∑ z, ((PMF.uniformOfFintype (α → Bool)) z).toReal * character S z =
      expectation (PMF.uniformOfFintype (α → Bool)) (character S) := fun S => rfl
  simp only [h2] at hp
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset α)), exp_empty] at hp
  have h3 : ∑ S ∈ (Finset.univ : Finset (Finset α)).erase ∅,
      expectation (PMF.uniformOfFintype (α → Bool)) (character S) ^ 2 = 0 := by linarith
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun S _ => sq_nonneg _)).1 h3 T
    (Finset.mem_erase.2 ⟨hT.ne_empty, Finset.mem_univ _⟩)
  exact pow_eq_zero_iff (two_ne_zero) |>.1 h4

lemma tv_bound (P : PMF (α → Bool)) (δ : ℝ) (hδ : 0 ≤ δ)
    (hP : ∀ T : Finset α, T.Nonempty → |expectation P (character T)| ≤ δ) :
    ∑ z, |(P z).toReal - ((PMF.uniformOfFintype (α → Bool)) z).toReal| ≤
      δ * Real.sqrt ((2 : ℝ) ^ (Fintype.card α) - 1) := by
  have hl := l1_le (fun (T : Finset α) (z : α → Bool) => character T z) orth
    (fun z => (P z).toReal - ((PMF.uniformOfFintype (α → Bool)) z).toReal)
  have e : ∀ T : Finset α,
      ∑ z, ((P z).toReal - ((PMF.uniformOfFintype (α → Bool)) z).toReal) * character T z =
      expectation P (character T) - expectation (PMF.uniformOfFintype (α → Bool)) (character T) := by
    intro T; unfold expectation; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  simp only [e] at hl
  refine hl.trans ?_
  have hA : (0 : ℝ) ≤ (2 : ℝ) ^ (Fintype.card α) - 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (Fintype.card α) := one_le_pow₀ (by norm_num)
    linarith
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hA, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset α)),
    exp_empty, exp_empty, sub_self]
  have hcard : (((Finset.univ : Finset (Finset α)).erase ∅).card : ℝ) =
      (2 : ℝ) ^ (Fintype.card α) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
      Nat.cast_sub (Nat.one_le_two_pow)]
    simp
  have hs : ∑ S ∈ (Finset.univ : Finset (Finset α)).erase ∅,
      (expectation P (character S) -
        expectation (PMF.uniformOfFintype (α → Bool)) (character S)) ^ 2 ≤
      (((Finset.univ : Finset (Finset α)).erase ∅).card : ℝ) * δ ^ 2 := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun S hS => ?_
    have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.2 (Finset.mem_erase.1 hS).1
    rw [unif_char S hne, sub_zero, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hP S hne) 2
  rw [hcard] at hs
  linarith

end cube

lemma char_restrict {n : ℕ} (J : Finset (Fin n)) (T : Finset J) (x : Bits n) :
    character T (fun i : J => x i.val) =
      character (T.map (Function.Embedding.subtype _)) x := by
  unfold character
  rw [Finset.sum_map]
  rfl

lemma restr_bias {n : ℕ} (D : PMF (Bits n)) (δ : ℝ) (hD : SmallBias D δ) (J : Finset (Fin n))
    (T : Finset J) (hT : T.Nonempty) :
    |expectation (D.map fun x : Bits n => fun i : J => x i.val) (character T)| ≤ δ := by
  rw [exp_map]
  simp only [char_restrict]
  have h := hD (T.map (Function.Embedding.subtype _)) hT.map
  convert h

lemma unif_bias {n : ℕ} : SmallBias (PMF.uniformOfFintype (Bits n)) 0 := by
  intro S hS
  have h1 := unif_char S hS
  have h2 : |expectation (PMF.uniformOfFintype (Fin n → Bool)) (character S)| ≤ 0 := by
    rw [h1]; simp
  convert h2

end W35

open W35 in
open Width4HSG.Main in
theorem solution {n : ℕ} (hn : 4 ≤ n) (D : PMF (Bits n)) (δ : ℝ)
    (hD : SmallBias D δ) :
    (∀ J : Finset (Fin n),
      totalVariation (PMF.map (fun x : Bits n => fun i : J => x i.val) D)
        (PMF.uniformOfFintype (J → Bool)) ≤ δ / 2 * Real.sqrt ((2 : ℝ) ^ J.card - 1)) ∧
    ∀ k : ℕ, AlmostKWise D ((2 : ℝ) ^ ((k : ℝ) / 2) * δ) k
 := by
  have hδ : 0 ≤ δ :=
    (abs_nonneg _).trans (hD {⟨0, by omega⟩} (Finset.singleton_nonempty _))
  have key : ∀ (D' : PMF (Bits n)) (δ' : ℝ), 0 ≤ δ' → SmallBias D' δ' → ∀ J : Finset (Fin n),
      ∑ z, |((D'.map fun x : Bits n => fun i : J => x i.val) z).toReal -
        ((PMF.uniformOfFintype (J → Bool)) z).toReal| ≤ δ' * Real.sqrt ((2 : ℝ) ^ J.card - 1) := by
    intro D' δ' hδ' hD' J
    have := tv_bound (D'.map fun x : Bits n => fun i : J => x i.val) δ' hδ'
      (fun T hT => restr_bias D' δ' hD' J T hT)
    rwa [Fintype.card_coe] at this
  refine ⟨?_, ?_⟩
  · intro J
    unfold totalVariation
    have := key D δ hδ hD J
    linarith
  · intro k S hS f hf hdep
    classical
    set r : Bits n → (S → Bool) := fun x => fun i : S => x i.val with hr
    set F : (S → Bool) → ℝ := fun z => f (fun i => if h : i ∈ S then z ⟨i, h⟩ else false) with hF
    have hfF : ∀ x, f x = F (r x) := by
      intro x
      apply hdep
      intro i hi
      simp [hr, hi]
    have hF1 : ∀ z, |F z| ≤ 1 := fun z => abs_le.2 (hf _)
    have e1 : expectation D f = expectation (D.map r) F := by
      rw [exp_map]; unfold expectation
      exact Finset.sum_congr rfl fun x _ => by rw [hfF]
    have e2 : average f = expectation ((PMF.uniformOfFintype (Bits n)).map r) F := by
      rw [exp_map]; unfold expectation average
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hu : ((PMF.uniformOfFintype (Bits n)) x).toReal =
          (Fintype.card (Fin n → Bool) : ℝ)⁻¹ := unif_toReal x
      show f x / _ = _ * F (r x)
      rw [← hfF, hu]; ring
    suffices main : |expectation D f - average f| ≤ (2 : ℝ) ^ ((k : ℝ) / 2) * δ by
      convert main
    rw [e1, e2]
    have k1 := key D δ hδ hD S
    have k2 := key (PMF.uniformOfFintype (Bits n)) 0 le_rfl unif_bias S
    rw [zero_mul] at k2
    have hsq : Real.sqrt ((2 : ℝ) ^ S.card - 1) ≤ (2 : ℝ) ^ ((k : ℝ) / 2) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have h1 : ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ k := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((k : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)]
        have : (k : ℝ) / 2 * ((2 : ℕ) : ℝ) = k := by push_cast; ring
        rw [this, Real.rpow_natCast]
      rw [h1]
      have : (2 : ℝ) ^ S.card ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hS
      linarith
    unfold expectation
    rw [← Finset.sum_sub_distrib]
    calc |∑ z, (((D.map r) z).toReal * F z -
            (((PMF.uniformOfFintype (Bits n)).map r) z).toReal * F z)|
        ≤ ∑ z, |((D.map r) z).toReal * F z -
            (((PMF.uniformOfFintype (Bits n)).map r) z).toReal * F z| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z, (|((D.map r) z).toReal - ((PMF.uniformOfFintype (S → Bool)) z).toReal| +
            |(((PMF.uniformOfFintype (Bits n)).map r) z).toReal -
              ((PMF.uniformOfFintype (S → Bool)) z).toReal|) := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [← sub_mul, abs_mul]
          have h1 := abs_sub_le ((D.map r) z).toReal ((PMF.uniformOfFintype (S → Bool)) z).toReal
            (((PMF.uniformOfFintype (Bits n)).map r) z).toReal
          rw [abs_sub_comm ((PMF.uniformOfFintype (S → Bool)) z).toReal] at h1
          have h2 := hF1 z
          have h3 := abs_nonneg (((D.map r) z).toReal -
            (((PMF.uniformOfFintype (Bits n)).map r) z).toReal)
          nlinarith
      _ ≤ δ * Real.sqrt ((2 : ℝ) ^ S.card - 1) := by
          rw [Finset.sum_add_distrib]; linarith
      _ ≤ (2 : ℝ) ^ ((k : ℝ) / 2) * δ := by nlinarith
