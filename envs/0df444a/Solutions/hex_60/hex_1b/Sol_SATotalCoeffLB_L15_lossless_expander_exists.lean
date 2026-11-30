-- Prove2me | solution 1 for SATotalCoeffLB.L15.lossless_expander_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:18:46.310477+00:00
-- url     : https://prove2.me/submissions/eba74282-23ad-4031-b338-34cc468ba868

import Mathlib

namespace L15B1
open Finset

lemma perm_count_invariant {α : Type} [Fintype α] [DecidableEq α] (S S' Y : Finset α)
    (h : S.card = S'.card) :
    (univ.filter fun σ : Equiv.Perm α => ∀ i ∈ S, σ i ∈ Y).card =
      (univ.filter fun σ : Equiv.Perm α => ∀ i ∈ S', σ i ∈ Y).card := by
  have hc : Fintype.card {x // x ∈ S'} = Fintype.card {x // x ∈ S} := by simp [h]
  let ε : {x // x ∈ S'} ≃ {x // x ∈ S} := Fintype.equivOfCardEq hc
  let τ : Equiv.Perm α := ε.extendSubtype
  have hτ : ∀ i (hi : i ∈ S'), τ i = ε ⟨i, hi⟩ := fun i hi => ε.extendSubtype_apply_of_mem i hi
  have hτS : ∀ i ∈ S', τ i ∈ S := fun i hi => by rw [hτ i hi]; exact (ε ⟨i, hi⟩).2
  have hτinv : ∀ j ∈ S, τ.symm j ∈ S' := by
    intro j hj
    have h1 : τ (ε.symm ⟨j, hj⟩).1 = j := by rw [hτ _ (ε.symm ⟨j, hj⟩).2]; simp
    have : τ.symm j = (ε.symm ⟨j, hj⟩).1 := by rw [Equiv.symm_apply_eq]; exact h1.symm
    rw [this]; exact (ε.symm ⟨j, hj⟩).2
  refine Finset.card_nbij' (fun σ => σ * τ) (fun σ => σ * τ⁻¹) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hσ ⊢
    intro i hi
    simpa [Equiv.Perm.mul_apply] using hσ (τ i) (hτS i hi)
  · intro σ hσ
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hσ ⊢
    intro j hj
    simpa [Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using hσ (τ.symm j) (hτinv j hj)
  · intro σ _; simp
  · intro σ _; simp

lemma perm_count_sum {α : Type} [Fintype α] [DecidableEq α] (s : ℕ) (Y : Finset α) :
    ∑ S' ∈ powersetCard s (univ : Finset α),
        (univ.filter fun σ : Equiv.Perm α => ∀ i ∈ S', σ i ∈ Y).card =
      (Fintype.card α).factorial * Y.card.choose s := by
  simp_rw [card_filter]
  rw [Finset.sum_comm]
  rw [← Fintype.card_perm, ← card_univ (α := Equiv.Perm α), card_eq_sum_ones, sum_mul]
  refine sum_congr rfl fun σ _ => ?_
  rw [one_mul, ← card_filter, ← card_powersetCard]
  refine Finset.card_nbij' (fun S' => S'.map σ.toEmbedding) (fun U => U.map σ.symm.toEmbedding)
    ?_ ?_ ?_ ?_
  · intro S' hS'
    simp only [Finset.mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and] at hS'
    simp only [Finset.mem_coe, mem_powersetCard, card_map]
    refine ⟨?_, hS'.1⟩
    intro y hy
    simp only [mem_map, Equiv.coe_toEmbedding] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    exact hS'.2 i hi
  · intro U hU
    simp only [Finset.mem_coe, mem_powersetCard] at hU
    simp only [Finset.mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and, card_map]
    refine ⟨hU.2, ?_⟩
    intro i hi
    simp only [mem_map, Equiv.coe_toEmbedding] at hi
    obtain ⟨y, hy, rfl⟩ := hi
    simpa using hU.1 hy
  · intro S' _; ext x; simp
  · intro U _; ext x; simp

lemma perm_count {α : Type} [Fintype α] [DecidableEq α] (S Y : Finset α) :
    (univ.filter fun σ : Equiv.Perm α => ∀ i ∈ S, σ i ∈ Y).card *
        (Fintype.card α).choose S.card =
      (Fintype.card α).factorial * Y.card.choose S.card := by
  rw [← perm_count_sum S.card Y]
  have : ∀ S' ∈ powersetCard S.card (univ : Finset α),
      (univ.filter fun σ : Equiv.Perm α => ∀ i ∈ S', σ i ∈ Y).card =
        (univ.filter fun σ : Equiv.Perm α => ∀ i ∈ S, σ i ∈ Y).card := by
    intro S' hS'
    rw [mem_powersetCard] at hS'
    exact perm_count_invariant S' S Y hS'.2
  rw [sum_congr rfl this, sum_const, card_powersetCard, card_univ, smul_eq_mul, mul_comm]

end L15B1

namespace L15B1
open Finset

lemma desc_le (m n : ℕ) (hmn : m ≤ n) : ∀ s : ℕ,
    m.descFactorial s * n ^ s ≤ m ^ s * n.descFactorial s
  | 0 => by simp
  | s + 1 => by
    have ih := desc_le m n hmn s
    have h2 : (m - s) * n ≤ m * (n - s) := by
      rcases le_or_gt s m with h | h
      · have hn : s ≤ n := le_trans h hmn
        zify [h, hn]; nlinarith
      · simp [Nat.sub_eq_zero_of_le h.le]
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    calc (m - s) * m.descFactorial s * (n ^ s * n)
        = (m.descFactorial s * n ^ s) * ((m - s) * n) := by ring
      _ ≤ (m ^ s * n.descFactorial s) * (m * (n - s)) := Nat.mul_le_mul ih h2
      _ = m ^ s * m * ((n - s) * n.descFactorial s) := by ring

lemma pow_div_fact_le (m : ℕ) : ((m : ℝ) ^ m) / (m.factorial : ℝ) ≤ 3 ^ m := by
  have h1 := Real.pow_div_factorial_le_exp (x := (m : ℝ)) (Nat.cast_nonneg m) m
  have h2 : Real.exp (m : ℝ) = Real.exp 1 ^ m := by
    rw [← Real.exp_nat_mul, mul_one]
  have h3 : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9; linarith
  calc _ ≤ Real.exp (m : ℝ) := h1
    _ = Real.exp 1 ^ m := h2
    _ ≤ 3 ^ m := pow_le_pow_left₀ (Real.exp_pos 1).le h3 m

lemma choose_ratio_le (m n s : ℕ) (hmn : m ≤ n) (hsn : s ≤ n) (hn : 0 < n) :
    ((m.choose s : ℝ) / (n.choose s : ℝ)) ≤ ((m : ℝ) / n) ^ s := by
  have hd := desc_le m n hmn s
  have hpos : (0 : ℝ) < n.descFactorial s := by
    exact_mod_cast Nat.descFactorial_pos.mpr hsn
  have hfac : (0 : ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
  have e1 : (m.choose s : ℝ) = m.descFactorial s / s.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; field_simp
  have e2 : (n.choose s : ℝ) = n.descFactorial s / s.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; field_simp
  rw [e1, e2, div_div_div_cancel_right₀ hfac.ne', div_pow, div_le_div_iff₀ hpos (by positivity)]
  exact_mod_cast hd

lemma term_bound (r s : ℕ) (hs : 1 ≤ s) (hr : 98771498496 * s ≤ r) :
    ((6 * r).choose s : ℝ) * (r.choose (11 * s - 1) : ℝ) *
        (((6 * (11 * s - 1)).choose s : ℝ) / ((6 * r).choose s : ℝ)) ^ 13 ≤ (1 / 256) ^ s := by
  set t := 11 * s - 1 with ht_def
  have ht : t + 1 = 11 * s := by omega
  have htr : t ≤ r := by omega
  have hr0 : 0 < r := by omega
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr0
  have hsn : s ≤ 6 * r := by omega
  have hN : (0 : ℝ) < ((6 * r).choose s : ℝ) := by exact_mod_cast Nat.choose_pos hsn
  set N := ((6 * r).choose s : ℝ) with hN_def
  set ρ := (((6 * t).choose s : ℝ) / N) with hρ_def
  have hρ0 : 0 ≤ ρ := by positivity
  have h1 : N * ρ = ((6 * t).choose s : ℝ) := by rw [hρ_def]; field_simp
  have hρ : ρ ≤ ((t : ℝ) / r) ^ s := by
    have := choose_ratio_le (6 * t) (6 * r) s (by omega) hsn (by omega)
    rw [hρ_def, hN_def]
    calc _ ≤ (((6 * t : ℕ) : ℝ) / ((6 * r : ℕ) : ℝ)) ^ s := this
      _ = ((t : ℝ) / r) ^ s := by
        congr 1; push_cast; field_simp
  set x := (t : ℝ) / r with hx_def
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hx_def, div_le_one hrR]; exact_mod_cast htr
  have hρ12 : ρ ^ 12 ≤ x ^ t * x ^ (s + 1) := by
    calc ρ ^ 12 ≤ (x ^ s) ^ 12 := pow_le_pow_left₀ hρ0 hρ 12
      _ = x ^ t * x ^ (s + 1) := by rw [← pow_mul, ← pow_add]; congr 1; omega
  have hA : (r.choose t : ℝ) * x ^ t ≤ 3 ^ t := by
    have hc := Nat.choose_le_pow_div (α := ℝ) t r
    have hfac : (0 : ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos t
    calc (r.choose t : ℝ) * x ^ t ≤ ((r : ℝ) ^ t / t.factorial) * x ^ t :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (pow_nonneg hx0 t)
      _ = (t : ℝ) ^ t / t.factorial := by
          rw [hx_def, div_pow]; field_simp
      _ ≤ 3 ^ t := pow_div_fact_le t
  have hB : x ^ (s + 1) ≤ (11 * s / r : ℝ) ^ s := by
    calc x ^ (s + 1) = x ^ s * x := pow_succ x s
      _ ≤ x ^ s * 1 := mul_le_mul_of_nonneg_left hx1 (pow_nonneg hx0 s)
      _ = x ^ s := mul_one _
      _ ≤ (11 * s / r : ℝ) ^ s := by
          apply pow_le_pow_left₀ hx0
          rw [hx_def]; apply div_le_div_of_nonneg_right _ hrR.le
          have : (t : ℝ) + 1 = 11 * s := by exact_mod_cast ht
          linarith
  have hC : ((6 * t).choose s : ℝ) ≤ 198 ^ s := by
    have hc := Nat.choose_le_pow_div (α := ℝ) s (6 * t)
    have hfac : (0 : ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
    have h6 : ((6 * t : ℕ) : ℝ) ≤ 66 * s := by
      have : (t : ℝ) + 1 = 11 * s := by exact_mod_cast ht
      push_cast; linarith
    calc ((6 * t).choose s : ℝ) ≤ ((6 * t : ℕ) : ℝ) ^ s / s.factorial := hc
      _ ≤ (66 * s : ℝ) ^ s / s.factorial := by
          apply div_le_div_of_nonneg_right _ hfac.le
          exact pow_le_pow_left₀ (by positivity) h6 s
      _ = 66 ^ s * ((s : ℝ) ^ s / s.factorial) := by rw [mul_pow]; ring
      _ ≤ 66 ^ s * 3 ^ s := mul_le_mul_of_nonneg_left (pow_div_fact_le s) (by positivity)
      _ = 198 ^ s := by rw [← mul_pow]; norm_num
  have h3 : (3 : ℝ) ^ t ≤ 3 ^ (11 * s) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hK : (198 * 3 ^ 11 * (11 * s / r) : ℝ) ≤ 1 / 256 := by
    have hrs : (98771498496 : ℝ) * s ≤ r := by exact_mod_cast hr
    rw [mul_div_assoc', div_le_div_iff₀ hrR (by norm_num)]
    nlinarith
  have hCr0 : (0 : ℝ) ≤ (r.choose t : ℝ) := by positivity
  calc N * (r.choose t : ℝ) * ρ ^ 13
      = ((6 * t).choose s : ℝ) * ((r.choose t : ℝ) * ρ ^ 12) := by
        rw [← h1]; ring
    _ ≤ 198 ^ s * (3 ^ (11 * s) * (11 * s / r : ℝ) ^ s) := by
        apply mul_le_mul hC _ (by positivity) (by positivity)
        calc (r.choose t : ℝ) * ρ ^ 12 ≤ (r.choose t : ℝ) * (x ^ t * x ^ (s + 1)) :=
              mul_le_mul_of_nonneg_left hρ12 hCr0
          _ = ((r.choose t : ℝ) * x ^ t) * x ^ (s + 1) := by ring
          _ ≤ 3 ^ t * (11 * s / r : ℝ) ^ s :=
              mul_le_mul hA hB (pow_nonneg hx0 _) (by positivity)
          _ ≤ 3 ^ (11 * s) * (11 * s / r : ℝ) ^ s :=
              mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = (198 * 3 ^ 11 * (11 * s / r) : ℝ) ^ s := by
        rw [mul_pow, mul_pow, ← pow_mul]; ring
    _ ≤ (1 / 256) ^ s := pow_le_pow_left₀ (by positivity) hK s

end L15B1

namespace L15B1
open Finset

lemma geom_bound (r : ℕ) : ∑ k ∈ range r, ((1 : ℝ) / 256) ^ (k + 1) = 1 / 255 * (1 - (1 / 256) ^ r) := by
  induction r with
  | zero => simp
  | succ r ih => rw [sum_range_succ, ih, pow_succ]; ring

lemma exists_good (r : ℕ) (hr : 1 ≤ r) (e : Fin (6 * r) ≃ Fin r × Fin 6) :
    ∃ π : Fin 13 → Equiv.Perm (Fin (6 * r)), ∀ S : Finset (Fin (6 * r)),
      (S.card : ℝ) ≤ 1 / (6 * 98771498496) * (6 * r : ℕ) →
        11 * S.card ≤ (S.biUnion fun i => univ.image (fun ℓ => (e (π ℓ i)).1)).card := by
  by_contra hne
  push Not at hne
  classical
  set Cc : ℕ := 98771498496
  let cnt : Finset (Fin (6 * r)) → Finset (Fin r) → ℕ := fun S T =>
    (univ.filter fun σ : Equiv.Perm (Fin (6 * r)) => ∀ i ∈ S, (e (σ i)).1 ∈ T).card
  let I := (range r).filter fun k => Cc * (k + 1) ≤ r
  let U := I.biUnion fun k => (powersetCard (k + 1) (univ : Finset (Fin (6 * r)))).biUnion fun S =>
    (powersetCard (11 * (k + 1) - 1) (univ : Finset (Fin r))).biUnion fun T =>
      univ.filter fun π : Fin 13 → Equiv.Perm (Fin (6 * r)) => ∀ ℓ, ∀ i ∈ S, (e (π ℓ i)).1 ∈ T
  have hcover : (univ : Finset (Fin 13 → Equiv.Perm (Fin (6 * r)))) ⊆ U := by
    intro π _
    obtain ⟨S, hS1, hS2⟩ := hne π
    set s := S.card with hs
    have hs1 : 1 ≤ s := by
      rcases Nat.eq_zero_or_pos s with h | h
      · rw [h] at hS2; omega
      · exact h
    have hCs : Cc * s ≤ r := by
      have : (s : ℝ) * Cc ≤ r := by
        have h6 : ((6 * r : ℕ) : ℝ) = 6 * r := by push_cast; ring
        rw [h6] at hS1
        have : (s : ℝ) ≤ r / Cc := by
          calc (s : ℝ) ≤ 1 / (6 * 98771498496) * (6 * r) := hS1
            _ = r / Cc := by simp only [Cc]; push_cast; ring
        rwa [le_div_iff₀ (by simp [Cc])] at this
      have : ((Cc * s : ℕ) : ℝ) ≤ r := by push_cast; linarith
      exact_mod_cast this
    set N := S.biUnion fun i => univ.image (fun ℓ => (e (π ℓ i)).1)
    have hN : N.card ≤ 11 * s - 1 := by omega
    obtain ⟨T, hNT, hT⟩ := Finset.exists_superset_card_eq hN
      (by simp only [Fintype.card_fin, Cc] at hCs ⊢; omega)
    simp only [U, mem_biUnion]
    refine ⟨s - 1, ?_, S, ?_, T, ?_, ?_⟩
    · simp only [I, mem_filter, mem_range]; constructor <;> (simp only [Cc] at hCs ⊢; omega)
    · rw [mem_powersetCard]; exact ⟨subset_univ _, by omega⟩
    · rw [mem_powersetCard]; refine ⟨subset_univ _, ?_⟩; rw [hT]; congr 1; omega
    · rw [mem_filter]; refine ⟨mem_univ _, fun ℓ i hi => hNT ?_⟩
      exact mem_biUnion.2 ⟨i, hi, mem_image.2 ⟨ℓ, mem_univ _, rfl⟩⟩
  have hpi : ∀ (S : Finset (Fin (6 * r))) (T : Finset (Fin r)),
      (univ.filter fun π : Fin 13 → Equiv.Perm (Fin (6 * r)) =>
        ∀ ℓ, ∀ i ∈ S, (e (π ℓ i)).1 ∈ T).card = cnt S T ^ 13 := by
    intro S T
    have : (univ.filter fun π : Fin 13 → Equiv.Perm (Fin (6 * r)) =>
        ∀ ℓ, ∀ i ∈ S, (e (π ℓ i)).1 ∈ T) =
        Fintype.piFinset (fun _ : Fin 13 =>
          univ.filter fun σ : Equiv.Perm (Fin (6 * r)) => ∀ i ∈ S, (e (σ i)).1 ∈ T) := by
      ext π; simp [Fintype.mem_piFinset]
    rw [this, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  have hY : ∀ T : Finset (Fin r), (univ.filter fun x : Fin (6 * r) => (e x).1 ∈ T).card =
      6 * T.card := by
    intro T
    have : (univ.filter fun x : Fin (6 * r) => (e x).1 ∈ T).card = (T ×ˢ (univ : Finset (Fin 6))).card := by
      refine Finset.card_nbij' (fun x => e x) (fun y => e.symm y) ?_ ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hx
        simp [hx]
      · intro y hy; simp only [Finset.mem_coe, mem_product, mem_univ, and_true] at hy
        simp [hy]
      · intro x _; simp
      · intro y _; simp
    rw [this, card_product, card_univ, Fintype.card_fin, mul_comm]
  have hcntR : ∀ (S : Finset (Fin (6 * r))) (T : Finset (Fin r)), 1 ≤ S.card → S.card ≤ 6 * r →
      (cnt S T : ℝ) = (6 * r).factorial *
        (((6 * T.card).choose S.card : ℝ) / ((6 * r).choose S.card : ℝ)) := by
    intro S T _ hsn
    have h := perm_count S (univ.filter fun x : Fin (6 * r) => (e x).1 ∈ T)
    rw [hY T, Fintype.card_fin] at h
    have h2 : cnt S T * (6 * r).choose S.card = (6 * r).factorial * (6 * T.card).choose S.card := by
      simpa [cnt] using h
    have hpos : (0 : ℝ) < ((6 * r).choose S.card : ℝ) := by exact_mod_cast Nat.choose_pos hsn
    have hR : (cnt S T : ℝ) * ((6 * r).choose S.card : ℝ) =
        (6 * r).factorial * ((6 * T.card).choose S.card : ℝ) := by exact_mod_cast h2
    field_simp
    linarith
  have hcard := card_le_card hcover
  have hcardR : ((Fintype.card (Fin 13 → Equiv.Perm (Fin (6 * r))) : ℕ) : ℝ) ≤
      ∑ k ∈ I, ∑ S ∈ powersetCard (k + 1) (univ : Finset (Fin (6 * r))),
        ∑ T ∈ powersetCard (11 * (k + 1) - 1) (univ : Finset (Fin r)), ((cnt S T : ℝ) ^ 13) := by
    rw [← card_univ]
    have h1 : U.card ≤ ∑ k ∈ I, ∑ S ∈ powersetCard (k + 1) (univ : Finset (Fin (6 * r))),
        ∑ T ∈ powersetCard (11 * (k + 1) - 1) (univ : Finset (Fin r)), cnt S T ^ 13 := by
      refine le_trans (card_biUnion_le) (sum_le_sum fun k _ => ?_)
      refine le_trans (card_biUnion_le) (sum_le_sum fun S _ => ?_)
      refine le_trans (card_biUnion_le) (sum_le_sum fun T _ => ?_)
      rw [hpi]
    have := le_trans hcard h1
    exact_mod_cast this
  set F : ℝ := ((6 * r).factorial : ℝ)
  have hF : 0 < F := by positivity
  have hsum : ∑ k ∈ I, ∑ S ∈ powersetCard (k + 1) (univ : Finset (Fin (6 * r))),
        ∑ T ∈ powersetCard (11 * (k + 1) - 1) (univ : Finset (Fin r)), ((cnt S T : ℝ) ^ 13) ≤
      F ^ 13 * ∑ k ∈ range r, ((1 : ℝ) / 256) ^ (k + 1) := by
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun k => Cc * (k + 1) ≤ r) (range r))
      (fun _ _ _ => by positivity))
    refine sum_le_sum fun k hk => ?_
    simp only [I, mem_filter, mem_range] at hk
    have hk1 : 1 ≤ k + 1 := by omega
    have hkn : k + 1 ≤ 6 * r := by omega
    have inner : ∀ S ∈ powersetCard (k + 1) (univ : Finset (Fin (6 * r))),
        ∀ T ∈ powersetCard (11 * (k + 1) - 1) (univ : Finset (Fin r)),
        ((cnt S T : ℝ) ^ 13) = (F * (((6 * (11 * (k + 1) - 1)).choose (k + 1) : ℝ) /
            ((6 * r).choose (k + 1) : ℝ))) ^ 13 := by
      intro S hS T hT
      rw [mem_powersetCard] at hS hT
      rw [hcntR S T (by omega) (by omega), hS.2, hT.2]
    rw [sum_congr rfl fun S hS => sum_congr rfl fun T hT => inner S hS T hT]
    simp only [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hb := term_bound r (k + 1) hk1 hk.2
    calc ((6 * r).choose (k + 1) : ℝ) * ((r.choose (11 * (k + 1) - 1) : ℝ) *
          (F * (((6 * (11 * (k + 1) - 1)).choose (k + 1) : ℝ) / ((6 * r).choose (k + 1) : ℝ))) ^ 13)
        = F ^ 13 * (((6 * r).choose (k + 1) : ℝ) * (r.choose (11 * (k + 1) - 1) : ℝ) *
          (((6 * (11 * (k + 1) - 1)).choose (k + 1) : ℝ) / ((6 * r).choose (k + 1) : ℝ)) ^ 13) := by
          ring
      _ ≤ F ^ 13 * (1 / 256) ^ (k + 1) := mul_le_mul_of_nonneg_left hb (by positivity)
  have hcardF : ((Fintype.card (Fin 13 → Equiv.Perm (Fin (6 * r))) : ℕ) : ℝ) = F ^ 13 := by
    simp [F, Fintype.card_perm]
  rw [hcardF] at hcardR
  have hg := geom_bound r
  have hlt : ∑ k ∈ range r, ((1 : ℝ) / 256) ^ (k + 1) < 1 := by
    rw [hg]; have : (0 : ℝ) ≤ (1 / 256) ^ r := by positivity
    nlinarith
  have : F ^ 13 ≤ F ^ 13 * ∑ k ∈ range r, ((1 : ℝ) / 256) ^ (k + 1) := le_trans hcardR hsum
  have hF13 : 0 < F ^ 13 := by positivity
  nlinarith

end L15B1

theorem solution :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ r : ℕ, 1 ≤ r →
      ∃ nbr : Fin (6 * r) → Fin 13 → Fin r,
        (∀ j : Fin r,
          (Finset.univ.filter fun p : Fin (6 * r) × Fin 13 => nbr p.1 p.2 = j).card = 78) ∧
        ∀ S : Finset (Fin (6 * r)), (S.card : ℝ) ≤ δ * (6 * r : ℕ) →
          11 * S.card ≤ (S.biUnion fun i => Finset.univ.image (nbr i)).card := by
  refine ⟨1 / (6 * 98771498496), by norm_num, by norm_num, ?_⟩
  intro r hr
  let e : Fin (6 * r) ≃ Fin r × Fin 6 := (finCongr (Nat.mul_comm 6 r)).trans finProdFinEquiv.symm
  obtain ⟨π, hπ⟩ := L15B1.exists_good r hr e
  refine ⟨fun i ℓ => (e (π ℓ i)).1, ?_, hπ⟩
  intro j
  have : (Finset.univ.filter fun p : Fin (6 * r) × Fin 13 => (e (π p.2 p.1)).1 = j).card =
      (({j} ×ˢ (Finset.univ : Finset (Fin 6))) ×ˢ (Finset.univ : Finset (Fin 13))).card := by
    refine Finset.card_nbij' (fun p => (e (π p.2 p.1), p.2))
      (fun q => ((π q.2).symm (e.symm q.1), q.2)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_product, Finset.mem_singleton]
      exact ⟨⟨hp, Finset.mem_univ _⟩, Finset.mem_univ _⟩
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ,
        and_true] at hq
      simp [hq]
    · intro p _; simp
    · intro q _; simp
  simpa using this
