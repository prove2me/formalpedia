-- Prove2me | solution 1 for QTolTest1673.Unified.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T22:34:04.409341+00:00
-- url     : https://prove2.me/submissions/0af5118c-40fa-48a0-98cf-5bdd6971c4fb

import Definitions.hex_07.hex_df.Def_FourierDimTesting102_Quantum_Model

open FourierDimTesting102.Quantum

lemma qt21_pow_add (a b : ZMod 2) :
    (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val = (-1 : ℝ) ^ (a + b).val := by
  rw [← pow_add, ZMod.val_add, ← neg_one_pow_eq_pow_mod_two]

lemma qt21_chi_mul {n : ℕ} (u v x : V n) : chi u x * chi v x = chi (u + v) x := by
  unfold chi
  rw [qt21_pow_add, add_dotProduct]

lemma qt21_chi_comm {n : ℕ} (u x : V n) : chi u x = chi x u := by
  unfold chi
  rw [dotProduct_comm]

lemma qt21_card (n : ℕ) : ((Fintype.card (V n) : ℕ) : ℝ) = 2 ^ n := by
  simp [Fintype.card_fun, ZMod.card]

lemma qt21_sum_chi {n : ℕ} (w : V n) :
    ∑ x : V n, chi w x = if w = 0 then (2 : ℝ) ^ n else 0 := by
  split_ifs with hw
  · subst hw
    have h0 : ∀ x : V n, chi (0 : V n) x = 1 := fun x => by
      unfold chi
      rw [zero_dotProduct, ZMod.val_zero, pow_zero]
    simp only [h0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, qt21_card]
  · obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hw (funext h)
    have hwi : w i = 1 := by
      have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact this _ hi
    set e : V n := Pi.single i 1
    have he : chi w e = -1 := by
      simp [chi, e, dotProduct_single, hwi, ZMod.val_one]
    have hshift : ∑ x : V n, chi w (x + e) = ∑ x : V n, chi w x :=
      Fintype.sum_equiv (Equiv.addRight e) _ _ (fun _ => rfl)
    have hmul : ∀ x : V n, chi w (x + e) = - chi w x := by
      intro x
      rw [qt21_chi_comm, ← qt21_chi_mul, qt21_chi_comm x w, qt21_chi_comm e w, he]
      ring
    simp only [hmul, Finset.sum_neg_distrib] at hshift
    linarith

lemma qt21_add_eq_zero {n : ℕ} (u v : V n) : u + v = 0 ↔ u = v := by
  constructor
  · intro h
    funext i
    have h' := congrFun h i
    simp only [Pi.add_apply, Pi.zero_apply] at h'
    have : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact this _ _ h'
  · rintro rfl
    funext i
    simp only [Pi.add_apply, Pi.zero_apply]
    have : ∀ a : ZMod 2, a + a = 0 := by decide
    exact this _

lemma qt21_orth {n : ℕ} (u v : V n) :
    ∑ x : V n, chi u x * chi v x = if u = v then (2 : ℝ) ^ n else 0 := by
  simp only [qt21_chi_mul, qt21_sum_chi, qt21_add_eq_zero]

lemma qt21_dual {n : ℕ} (x y : V n) :
    ∑ u : V n, chi u y * chi u x = if y = x then (2 : ℝ) ^ n else 0 := by
  simp only [qt21_chi_comm _ y, qt21_chi_comm _ x]
  exact qt21_orth y x

lemma qt21_expand {n : ℕ} (g : V n → ℝ) (x : V n) :
    g x = ∑ u : V n, QAlgorithms.boolFourier g u * chi u x := by
  have h2 : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  unfold QAlgorithms.boolFourier
  have : ∀ u : V n, ((2 : ℝ) ^ n)⁻¹ * (∑ y : V n, g y * (-1 : ℝ) ^ (u ⬝ᵥ y).val) * chi u x
      = ((2 : ℝ) ^ n)⁻¹ * ∑ y : V n, g y * (chi u y * chi u x) := by
    intro u
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [chi]
    ring
  rw [Finset.sum_congr rfl (fun u _ => this u), ← Finset.mul_sum, Finset.sum_comm]
  simp only [← Finset.mul_sum, qt21_dual, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  field_simp

theorem solution (n : ℕ) :
    (∀ u v : V n, ((2 : ℝ) ^ n)⁻¹ * ∑ x : V n, chi u x * chi v x = if u = v then 1 else 0) ∧
      LinearIndependent ℝ (fun u : V n => (chi u : V n → ℝ)) ∧
      Submodule.span ℝ (Set.range fun u : V n => (chi u : V n → ℝ)) = ⊤ ∧
      (∀ (f : BoolFn n) (x : V n), toSign f x = ∑ u : V n, coeff f u * chi u x) ∧
      (∀ f : BoolFn n, ∑ u : V n, coeff f u ^ 2 = 1) := by
  have h2 : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    rw [qt21_orth]
    split_ifs <;> simp [h2]
  · rw [Fintype.linearIndependent_iff]
    intro g hg j
    have key : ∑ x : V n, (∑ i : V n, g i • chi i) x * chi j x = 0 := by
      rw [hg]
      simp
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul] at key
    rw [Finset.sum_comm] at key
    simp only [mul_assoc, ← Finset.mul_sum, qt21_orth, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at key
    rcases mul_eq_zero.mp key with h | h
    · exact h
    · exact absurd h h2
  · rw [eq_top_iff]
    intro g _
    have hg : g = ∑ u : V n, QAlgorithms.boolFourier g u • chi u := by
      funext x
      rw [qt21_expand g x]
      simp [Finset.sum_apply]
    rw [hg]
    exact Submodule.sum_mem _ fun u _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
  · intro f x
    exact qt21_expand (toSign f) x
  · intro f
    have hsq : ∀ x : V n, toSign f x * toSign f x = 1 := by
      intro x
      simp only [toSign, signOf]
      split_ifs <;> norm_num
    calc ∑ u : V n, coeff f u ^ 2
        = ∑ u : V n, coeff f u * (((2 : ℝ) ^ n)⁻¹ * ∑ x : V n, toSign f x * chi u x) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [sq]
          rfl
      _ = ((2 : ℝ) ^ n)⁻¹ * ∑ x : V n, toSign f x * ∑ u : V n, coeff f u * chi u x := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
          ring
      _ = ((2 : ℝ) ^ n)⁻¹ * ∑ x : V n, (1 : ℝ) := by
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          show toSign f x * ∑ u, QAlgorithms.boolFourier (toSign f) u * chi u x = 1
          rw [← qt21_expand (toSign f) x, hsq]
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, qt21_card]
          field_simp
