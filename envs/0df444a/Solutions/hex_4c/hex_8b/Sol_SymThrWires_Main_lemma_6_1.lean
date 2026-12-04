-- Prove2me | solution 1 for SymThrWires.Main.lemma_6_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T12:03:56.499108+00:00
-- url     : https://prove2.me/submissions/68c987b8-88b9-46ca-bc4e-61b4ff1cf45d

import Mathlib
import Definitions.hex_b5.hex_64.Def_SymThrWires_Main_Masks

open SymThrWires.Main Finset

lemma symthr_coeff_bound (τ a : ℕ) : |newtonCoeff τ a| ≤ 2 ^ a := by
  unfold newtonCoeff
  calc |∑ i ∈ range (min a τ + 1), (-1 : ℤ) ^ (a - i) * (a.choose i : ℤ)|
      ≤ ∑ i ∈ range (min a τ + 1), |(-1 : ℤ) ^ (a - i) * (a.choose i : ℤ)| :=
        abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ range (min a τ + 1), (a.choose i : ℤ) := by
        refine sum_congr rfl fun i _ => ?_
        simp [abs_mul]
    _ ≤ ∑ i ∈ range (a + 1), (a.choose i : ℤ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro i; simp only [mem_range]; omega
        · intros; positivity
    _ = 2 ^ a := by exact_mod_cast Nat.sum_range_choose a

lemma symthr_identity (τ X D : ℕ) (hX : X ≤ D) :
    ∑ a ∈ range (D + 1), newtonCoeff τ a * (X.choose a : ℤ) = if X ≤ τ then 1 else 0 := by
  have h1 : ∑ a ∈ range (D + 1), newtonCoeff τ a * (X.choose a : ℤ) =
      ∑ a ∈ range (X + 1), newtonCoeff τ a * (X.choose a : ℤ) := by
    symm
    apply sum_subset
    · intro a; simp only [mem_range]; omega
    · intro a _ ha
      simp only [mem_range, not_lt] at ha
      simp [Nat.choose_eq_zero_of_lt (by omega : X < a)]
  rw [h1]
  have h2 : ∀ a, newtonCoeff τ a * (X.choose a : ℤ) =
      ∑ i ∈ Ico 0 (a + 1), if i ≤ τ then (-1 : ℤ) ^ (a - i) * (a.choose i : ℤ) * (X.choose a : ℤ)
        else 0 := by
    intro a
    unfold newtonCoeff
    rw [sum_mul, ← sum_filter]
    apply sum_congr
    · ext i; simp only [mem_range, mem_filter, mem_Ico]; omega
    · intros; rfl
  simp_rw [h2, range_eq_Ico]
  rw [← sum_Ico_Ico_comm]
  have h3 : ∀ i ∈ Ico 0 (X + 1), (∑ a ∈ Ico i (X + 1),
      if i ≤ τ then (-1 : ℤ) ^ (a - i) * (a.choose i : ℤ) * (X.choose a : ℤ) else 0) =
      if i = X ∧ i ≤ τ then 1 else 0 := by
    intro i hi
    simp only [mem_Ico] at hi
    by_cases hτ : i ≤ τ
    · simp only [hτ, if_true, and_true]
      rw [sum_Ico_eq_sum_range]
      have h4 : ∀ k ∈ range (X + 1 - i), (-1 : ℤ) ^ (i + k - i) * ((i + k).choose i : ℤ) *
          (X.choose (i + k) : ℤ) = (X.choose i : ℤ) * ((-1) ^ k * ((X - i).choose k : ℤ)) := by
        intro k hk
        simp only [mem_range] at hk
        have := Nat.choose_mul (n := X) (k := i + k) (s := i) (by omega)
        rw [show i + k - i = k by omega] at this ⊢
        have h5 : ((X.choose (i + k) : ℕ) : ℤ) * ((i + k).choose i : ℤ) =
            (X.choose i : ℤ) * ((X - i).choose k : ℤ) := by exact_mod_cast this
        linear_combination (-1 : ℤ) ^ k * h5
      rw [sum_congr rfl h4, ← mul_sum, show X + 1 - i = (X - i) + 1 by omega,
        Int.alternating_sum_range_choose]
      by_cases hXi : i = X
      · subst hXi; simp
      · simp [hXi, show X - i ≠ 0 by omega]
    · simp [hτ]
  rw [sum_congr rfl h3]
  by_cases hX : X ≤ τ
  · rw [sum_eq_single_of_mem X (by simp)]
    · simp [hX]
    · intro b _ hb; simp [hb]
  · rw [if_neg hX]
    apply sum_eq_zero
    intro i _
    rw [if_neg]
    rintro ⟨rfl, h⟩; exact hX h

lemma symthr_indic_apply {G : ℕ} (t : Finset (Fin G)) (i : Fin G) :
    (∑ j ∈ t, Finsupp.single j 1 : Fin G →₀ ℕ) i = if i ∈ t then 1 else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

lemma symthr_indic_support {G : ℕ} (t : Finset (Fin G)) :
    (∑ j ∈ t, Finsupp.single j 1 : Fin G →₀ ℕ).support = t := by
  ext i
  simp [Finsupp.mem_support_iff, symthr_indic_apply]

lemma symthr_coeff_esymm {G : ℕ} (s : Fin G →₀ ℕ) (a : ℕ) :
    MvPolynomial.coeff s (MvPolynomial.esymm (Fin G) ℤ a) =
      if (∑ j ∈ s.support, Finsupp.single j 1 : Fin G →₀ ℕ) = s ∧ s.support.card = a
      then 1 else 0 := by
  classical
  rw [MvPolynomial.esymm_eq_sum_monomial, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  have key : ∀ t : Finset (Fin G), ((∑ i ∈ t, Finsupp.single i 1 : Fin G →₀ ℕ) = s) ↔
      (t = s.support ∧ (∑ j ∈ s.support, Finsupp.single j 1 : Fin G →₀ ℕ) = s) := by
    intro t
    constructor
    · intro h
      have ht : t = s.support := by rw [← h, symthr_indic_support]
      exact ⟨ht, ht ▸ h⟩
    · rintro ⟨rfl, h⟩; exact h
  rw [sum_congr rfl (fun t _ => if_congr (key t) rfl rfl)]
  by_cases hP : (∑ j ∈ s.support, Finsupp.single j 1 : Fin G →₀ ℕ) = s
  · simp only [hP, and_true, true_and]
    rw [sum_ite_eq']
    simp [mem_powersetCard]
  · simp [hP]

lemma symthr_coeff_poly (τ D G : ℕ) (s : Fin G →₀ ℕ) :
    MvPolynomial.coeff s (thresholdPoly τ D G) =
      if (∑ j ∈ s.support, Finsupp.single j 1 : Fin G →₀ ℕ) = s ∧ s.support.card ≤ D
      then newtonCoeff τ s.support.card else 0 := by
  classical
  unfold thresholdPoly
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_C_mul, symthr_coeff_esymm]
  by_cases hP : (∑ j ∈ s.support, Finsupp.single j 1 : Fin G →₀ ℕ) = s
  · simp only [hP, true_and, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq]
    simp only [mem_range]
    by_cases h : s.support.card ≤ D
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]
  · simp [hP]

lemma symthr_eval_esymm {G : ℕ} (y : Fin G → Bool) (a : ℕ) :
    MvPolynomial.eval (fun i => if y i then (1 : ℤ) else 0) (MvPolynomial.esymm (Fin G) ℤ a) =
      ((univ.filter (fun i => y i = true)).card.choose a : ℤ) := by
  simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X]
  set S := univ.filter (fun i => y i = true)
  have hS : powersetCard a S = (powersetCard a univ).filter (fun t => t ⊆ S) := by
    ext t
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    tauto
  rw [← card_powersetCard, hS, natCast_card_filter]
  refine sum_congr rfl fun t _ => ?_
  rw [prod_boole]
  congr 1
  simp [S, Finset.subset_iff]

lemma symthr_count {G : ℕ} (y : Fin G → Bool) :
    (∑ i, (y i).toNat) = (univ.filter (fun i => y i = true)).card := by
  rw [card_filter]
  refine sum_congr rfl fun i _ => ?_
  cases y i <;> rfl

lemma symthr_eval_poly (τ D G : ℕ) (y : Fin G → Bool) (hy : (∑ i, (y i).toNat) ≤ D) :
    MvPolynomial.eval (fun i => if y i then (1 : ℤ) else 0) (thresholdPoly τ D G) =
      if (∑ i, (y i).toNat) ≤ τ then 1 else 0 := by
  unfold thresholdPoly
  simp only [map_sum, map_mul, MvPolynomial.eval_C, symthr_eval_esymm]
  rw [symthr_count] at hy ⊢
  exact symthr_identity τ _ D hy

theorem solution (τ D : ℕ) :
    (∀ a, a ≤ D → |SymThrWires.Main.newtonCoeff τ a| ≤ 2 ^ a) ∧
    (∀ X : ℕ, X ≤ D →
      (if X ≤ τ then (1 : ℤ) else 0) =
        ∑ a ∈ Finset.range (D + 1), SymThrWires.Main.newtonCoeff τ a * (X.choose a : ℤ)) ∧
    (∀ G : ℕ,
      (SymThrWires.Main.thresholdPoly τ D G).totalDegree ≤ D ∧
      (∀ s ∈ (SymThrWires.Main.thresholdPoly τ D G).support, ∀ i, s i ≤ 1) ∧
      (∀ s, |MvPolynomial.coeff s (SymThrWires.Main.thresholdPoly τ D G)| ≤ 2 ^ D) ∧
      ∀ y : Fin G → Bool, (∑ i, (y i).toNat) ≤ D →
        MvPolynomial.eval (fun i => if y i then (1 : ℤ) else 0) (SymThrWires.Main.thresholdPoly τ D G) =
          if (∑ i, (y i).toNat) ≤ τ then 1 else 0) ∧
    (∀ q : ℤ,
      (∀ X : ℕ, X ≤ D →
        ∑ a ∈ Finset.range (D + 1), SymThrWires.Main.newtonCoeff τ a * (X.choose a : ℤ) ≡
          (if X ≤ τ then 1 else 0) [ZMOD q]) ∧
      ∀ (G : ℕ) (y : Fin G → Bool), (∑ i, (y i).toNat) ≤ D →
        MvPolynomial.eval (fun i => if y i then (1 : ℤ) else 0) (SymThrWires.Main.thresholdPoly τ D G) ≡
          (if (∑ i, (y i).toNat) ≤ τ then 1 else 0) [ZMOD q]) ∧
    (∀ (G : ℕ) (y : Fin G → Bool) (s : ℤ), (s = 0 ∨ s = 1) →
      ((∑ i, (y i).toNat) ≤ D ∨ s = 0) →
        s * MvPolynomial.eval (fun i => if y i then (1 : ℤ) else 0) (SymThrWires.Main.thresholdPoly τ D G) =
          s * (if (∑ i, (y i).toNat) ≤ τ then 1 else 0)) := by
  refine ⟨fun a _ => symthr_coeff_bound τ a, fun X hX => (symthr_identity τ X D hX).symm,
    fun G => ⟨?_, ?_, ?_, fun y hy => symthr_eval_poly τ D G y hy⟩,
    fun q => ⟨fun X hX => by rw [symthr_identity τ X D hX],
      fun G y hy => by rw [symthr_eval_poly τ D G y hy]⟩, ?_⟩
  · unfold MvPolynomial.totalDegree
    refine Finset.sup_le fun s hs => ?_
    rw [MvPolynomial.mem_support_iff, symthr_coeff_poly] at hs
    split_ifs at hs with h
    · obtain ⟨h1, h2⟩ := h
      calc s.sum (fun _ e => e) = ∑ i ∈ s.support, s i := rfl
        _ = ∑ i ∈ s.support, 1 := by
            refine sum_congr rfl fun i hi => ?_
            rw [← h1, symthr_indic_apply, if_pos hi]
        _ ≤ D := by simpa using h2
    · exact absurd rfl hs
  · intro s hs i
    rw [MvPolynomial.mem_support_iff, symthr_coeff_poly] at hs
    split_ifs at hs with h
    · rw [← h.1, symthr_indic_apply]; split_ifs <;> omega
    · exact absurd rfl hs
  · intro s
    rw [symthr_coeff_poly]
    split_ifs with h
    · exact (symthr_coeff_bound τ _).trans (pow_le_pow_right₀ (by norm_num) h.2)
    · simp
  · intro G y s hs hor
    rcases hs with rfl | rfl
    · simp
    · rcases hor with h | h
      · rw [symthr_eval_poly τ D G y h]
      · exact absurd h one_ne_zero
