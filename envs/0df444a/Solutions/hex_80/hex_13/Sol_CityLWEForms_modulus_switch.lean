-- Prove2me | solution 1 for CityLWEForms.modulus_switch
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:31:29.032182+00:00
-- url     : https://prove2.me/submissions/22ddc2aa-81ab-4b5a-afe5-3ebab03f8891

import Mathlib
import Definitions.hex_78.hex_c8.Def_CityLWEForms

namespace CityLWEForms

open Matrix

theorem prob_eq {Ω : Type} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold prob; congr!

theorem prob_nonneg' {Ω : Type} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob; positivity

theorem prob_congr_equiv {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (F : Ω → Prop)
    (E : Ω' → Prop) (h : ∀ ω, F ω ↔ E (e ω)) : prob F = prob E := by
  classical
  simp only [prob_eq]
  rw [Fintype.card_congr e]
  congr 2
  exact Finset.card_bij (fun a _ => e a) (by intro a ha; simpa [← h] using ha)
    (by intro a _ b _ hab; exact e.injective hab)
    (by intro b hb; exact ⟨e.symm b, by simpa [h] using hb, by simp⟩)

theorem prob_fst {Ω R : Type} [Fintype Ω] [Fintype R] [Nonempty R] (E : Ω → Prop) :
    prob (fun x : Ω × R => E x.1) = prob E := by
  classical
  simp only [prob_eq]
  have h : (Finset.univ.filter (fun x : Ω × R => E x.1)) = (Finset.univ.filter E) ×ˢ Finset.univ := by
    ext x; simp
  have hR : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [h, Finset.card_product, Fintype.card_prod, Finset.card_univ]
  push_cast
  rw [mul_div_mul_right _ _ hR]

theorem prob_pull {Ω Ω' R : Type} [Fintype Ω] [Fintype Ω'] [Fintype R] [Nonempty R]
    (e : Ω ≃ Ω' × R) (F : Ω → Prop) (E : Ω' → Prop) (h : ∀ ω, F ω ↔ E (e ω).1) :
    prob F = prob E :=
  (prob_congr_equiv e F _ h).trans (prob_fst E)

theorem prob_and_indep {X Y : Type} [Fintype X] [Fintype Y] (P : X → Prop) (Q : Y → Prop) :
    prob (fun x : X × Y => P x.1 ∧ Q x.2) = prob P * prob Q := by
  classical
  simp only [prob_eq]
  have h : (Finset.univ.filter (fun x : X × Y => P x.1 ∧ Q x.2)) =
      (Finset.univ.filter P) ×ˢ (Finset.univ.filter Q) := by
    ext x; simp
  rw [h, Finset.card_product, Fintype.card_prod]
  push_cast
  rw [mul_div_mul_comm]

theorem prob_le_add {Ω : Type} [Fintype Ω] (F G Bad : Ω → Prop)
    (h : ∀ ω, F ω → G ω ∨ Bad ω) : prob F ≤ prob G + prob Bad := by
  classical
  simp only [prob_eq]
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (Finset.univ.filter F) ⊆ (Finset.univ.filter G) ∪ (Finset.univ.filter Bad) := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    exact h x hx
  have h2 := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
  exact_mod_cast h2

theorem prob_mono {Ω : Type} [Fintype Ω] (F G : Ω → Prop) (h : ∀ ω, F ω → G ω) :
    prob F ≤ prob G := by
  classical
  simp only [prob_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (Finset.univ.filter F) ⊆ (Finset.univ.filter G) := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact h x hx
  exact_mod_cast Finset.card_le_card this

theorem prob_abs_sub_le {Ω : Type} [Fintype Ω] (F G Bad : Ω → Prop)
    (h : ∀ ω, ¬ Bad ω → (F ω ↔ G ω)) : |prob F - prob G| ≤ prob Bad := by
  have h1 := prob_le_add F G Bad (fun ω hF => by
    by_cases hb : Bad ω
    · exact Or.inr hb
    · exact Or.inl ((h ω hb).1 hF))
  have h2 := prob_le_add G F Bad (fun ω hG => by
    by_cases hb : Bad ω
    · exact Or.inr hb
    · exact Or.inl ((h ω hb).2 hG))
  rw [abs_sub_le_iff]; constructor <;> linarith

theorem prob_snd_le {C Ω : Type} [Fintype C] [Fintype Ω] (E : Ω → Prop) :
    prob (fun x : C × Ω => E x.2) ≤ prob E := by
  classical
  rcases isEmpty_or_nonempty C with hC | hC
  · have : prob (fun x : C × Ω => E x.2) = 0 := by
      simp only [prob_eq]; simp
    rw [this]; exact prob_nonneg' E
  · exact le_of_eq (prob_pull (Equiv.prodComm C Ω) _ E (fun ω => Iff.rfl))

theorem prob_exists_le_sum {Ω ι : Type} [Fintype Ω] [Fintype ι] (E : ι → Ω → Prop) :
    prob (fun ω => ∃ i, E i ω) ≤ ∑ i, prob (E i) := by
  classical
  simp only [prob_eq]
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (Finset.univ.filter (fun ω => ∃ i, E i ω)) ⊆
      Finset.univ.biUnion (fun i => Finset.univ.filter (E i)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hx ⊢
    exact hx
  have h2 := (Finset.card_le_card this).trans Finset.card_biUnion_le
  exact_mod_cast h2

theorem bmod_unique (x f k : ℤ) (p : ℕ) (hp : p % 2 = 1) (hx : x = f + k * p)
    (hf : 2 * |f| < p) : Int.bmod x p = f := by
  subst hx
  rw [Int.add_mul_bmod_self_right]
  have := abs_lt.1 (show |f| < (p : ℤ) from by have := abs_nonneg f; omega)
  have h2 := abs_le.1 (le_refl |f|)
  apply Int.bmod_eq_of_le <;> omega

theorem dot_parity {N : ℕ} (c c' s : Fin N → ℤ) (h : ∀ i, c' i % 2 = c i % 2) :
    (c' ⬝ᵥ s) % 2 = (c ⬝ᵥ s) % 2 := by
  unfold dotProduct
  have : (∑ i, c' i * s i) ≡ (∑ i, c i * s i) [ZMOD 2] := by
    apply Int.ModEq.sum
    intro i _
    exact Int.ModEq.mul_right _ (h i)
  exact this

theorem modulus_switch_aux {N : ℕ} (q p : ℕ) (hq : q % 2 = 1) (hp : p % 2 = 1) :
    (∀ c : ℤ, |(q : ℤ) * mswitch q p c - p * c| ≤ q ∧ mswitch q p c % 2 = c % 2) ∧
    ∀ c c' s : Fin N → ℤ,
      (∀ i, |(q : ℤ) * c' i - p * c i| ≤ q) → (∀ i, c' i % 2 = c i % 2) →
      2 * (p : ℤ) * |Int.bmod (c ⬝ᵥ s) q| + 2 * q * ∑ i, |s i| < p * q →
      Int.bmod (c' ⬝ᵥ s) p % 2 = Int.bmod (c ⬝ᵥ s) q % 2 ∧
        (q : ℤ) * |Int.bmod (c' ⬝ᵥ s) p| ≤ p * |Int.bmod (c ⬝ᵥ s) q| + q * ∑ i, |s i| := by
  have hq0 : (0 : ℤ) < q := by omega
  have hp0 : (0 : ℤ) < p := by omega
  constructor
  · intro c
    unfold mswitch
    have h1 : (q : ℤ) * ((p : ℤ) * c / q) ≤ p * c := Int.mul_ediv_self_le hq0.ne'
    have h2 : (p : ℤ) * c < q * ((p : ℤ) * c / q) + q := Int.lt_mul_ediv_self_add hq0
    generalize ((p : ℤ) * c / q) = f at *
    split_ifs with h
    · refine ⟨?_, h⟩
      rw [abs_le]; constructor <;> linarith
    · refine ⟨?_, by omega⟩
      rw [abs_le, mul_add, mul_one]; constructor <;> linarith
  · intro c c' s h1 h2 h3
    set x := c ⬝ᵥ s with hxdef
    set e := Int.bmod x q with hedef
    set k := Int.bdiv x q with hkdef
    have hx : e + q * k = x := Int.bmod_add_bdiv x q
    set f := c' ⬝ᵥ s - k * p with hfdef
    have hsum : (q : ℤ) * (c' ⬝ᵥ s) - p * (c ⬝ᵥ s) = ∑ i, ((q : ℤ) * c' i - p * c i) * s i := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    have hqf : (q : ℤ) * f = p * e + ∑ i, ((q : ℤ) * c' i - p * c i) * s i := by
      rw [← hsum, hfdef, ← hxdef, ← hx]; ring
    have hb : |∑ i, ((q : ℤ) * c' i - p * c i) * s i| ≤ q * ∑ i, |s i| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (h1 i) (abs_nonneg _)
    have hqf' : (q : ℤ) * |f| ≤ p * |e| + q * ∑ i, |s i| := by
      have : (q : ℤ) * |f| = |(q : ℤ) * f| := by rw [abs_mul, abs_of_pos hq0]
      rw [this, hqf]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hp0]
      linarith
    have hf2 : 2 * |f| < p := by
      by_contra hcon
      push_neg at hcon
      have : (p : ℤ) * q ≤ 2 * |f| * q := mul_le_mul_of_nonneg_right hcon hq0.le
      nlinarith
    have hbm : Int.bmod (c' ⬝ᵥ s) p = f := by
      apply bmod_unique _ f k p hp _ hf2
      rw [hfdef]; ring
    rw [hbm]
    refine ⟨?_, hqf'⟩
    have hpar := dot_parity c c' s h2
    rw [← hxdef] at hpar
    have hkp : (k * (p : ℤ)) % 2 = k % 2 := by
      rw [Int.mul_emod]; have : (p : ℤ) % 2 = 1 := by omega
      rw [this]; omega
    have hqk : ((q : ℤ) * k) % 2 = k % 2 := by
      rw [Int.mul_emod]; have : (q : ℤ) % 2 = 1 := by omega
      rw [this]; omega
    have he : e = x - q * k := by linarith
    rw [hfdef, he]
    generalize (k * (p : ℤ)) = a at *
    generalize ((q : ℤ) * k) = b at *
    omega

end CityLWEForms

open CityLWEForms Matrix in
theorem solution {N : ℕ} (q p : ℕ) (hq : q % 2 = 1) (hp : p % 2 = 1) :
    (∀ c : ℤ, |(q : ℤ) * mswitch q p c - p * c| ≤ q ∧ mswitch q p c % 2 = c % 2) ∧
    ∀ c c' s : Fin N → ℤ,
      (∀ i, |(q : ℤ) * c' i - p * c i| ≤ q) → (∀ i, c' i % 2 = c i % 2) →
      2 * (p : ℤ) * |Int.bmod (c ⬝ᵥ s) q| + 2 * q * ∑ i, |s i| < p * q →
      Int.bmod (c' ⬝ᵥ s) p % 2 = Int.bmod (c ⬝ᵥ s) q % 2 ∧
        (q : ℤ) * |Int.bmod (c' ⬝ᵥ s) p| ≤ p * |Int.bmod (c ⬝ᵥ s) q| + q * ∑ i, |s i| :=
  CityLWEForms.modulus_switch_aux q p hq hp
