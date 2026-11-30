-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_26
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:38:56.737003+00:00
-- url     : https://prove2.me/submissions/2d107a50-d410-4196-94c6-28d848e3a914

import Mathlib

set_option autoImplicit false

namespace FullHolantF626

theorem disj {r : ℕ} (h : (Fin r → Bool) → ℂ) (h0 : h (fun _ => false) = 1) (i j : Fin r)
    (v₀ : Bool → ℂ) (v : Fin r → Bool → ℂ)
    (hv : ∀ t : Fin r → Bool, t i = t j →
        h t = v₀ (t i) * ∏ k ∈ (Finset.univ.erase i).erase j, v k (t k))
    (x y : Fin r → Bool) (hx : x i = x j) (hy : y i = y j) (hd : ∀ k, (x k && y k) = false) :
    h (fun k => x k || y k) = h x * h y := by
  have hzero := hv (fun _ => false) rfl
  simp only [h0] at hzero
  have key : ∀ (w : Bool → ℂ) (a b : Bool), (a && b) = false → w (a || b) * w false = w a * w b := by
    intro w a b hab; cases a <;> cases b <;> simp_all [mul_comm]
  rw [hv x hx, hv y hy, hv _ (by simp only [hx, hy])]
  set S := (Finset.univ.erase i).erase j
  calc v₀ (x i || y i) * ∏ k ∈ S, v k (x k || y k)
      = v₀ (x i || y i) * (∏ k ∈ S, v k (x k || y k)) * (v₀ false * ∏ k ∈ S, v k false) := by
        rw [← hzero, mul_one]
    _ = (v₀ (x i || y i) * v₀ false) * ∏ k ∈ S, (v k (x k || y k) * v k false) := by
        rw [Finset.prod_mul_distrib]; ring
    _ = (v₀ (x i) * v₀ (y i)) * ∏ k ∈ S, (v k (x k) * v k (y k)) := by
        rw [key _ _ _ (hd i)]
        congr 1
        exact Finset.prod_congr rfl fun k _ => key _ _ _ (hd k)
    _ = v₀ (x i) * (∏ k ∈ S, v k (x k)) * (v₀ (y i) * ∏ k ∈ S, v k (y k)) := by
        rw [Finset.prod_mul_distrib]; ring

theorem prod_three (f : Fin 3 → ℂ) (i j k : Fin 3) (h1 : i ≠ j) (h2 : k ≠ i) (h3 : k ≠ j) :
    ∏ l, f l = f i * f j * f k := by
  have hs : (Finset.univ.erase i).erase j = {k} := by
    have key : ∀ i j k l : Fin 3, i ≠ j → k ≠ i → k ≠ j → ((l ≠ j ∧ l ≠ i) ↔ l = k) := by decide
    ext l
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
    exact key i j k l h1 h2 h3
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (show j ∈ Finset.univ.erase i by simp [Ne.symm h1]), hs,
    Finset.prod_singleton]
  ring

end FullHolantF626

open FullHolantF626 in
theorem solution (r : ℕ) (hr : 3 ≤ r) (h : (Fin r → Bool) → ℂ) (hnz : ∀ t, h t ≠ 0)
    (h0 : h (fun _ => false) = 1)
    (hrank : ∀ i j : Fin r, i ≠ j → ∃ (v₀ : Bool → ℂ) (v : Fin r → Bool → ℂ),
      ∀ t : Fin r → Bool, t i = t j →
        h t = v₀ (t i) * ∏ k ∈ (Finset.univ.erase i).erase j, v k (t k)) :
    (4 ≤ r → ∃ ρ : Fin r → ℂ, (∀ i, ρ i ≠ 0) ∧ ∀ t, h t = ∏ i, if t i then ρ i else 1) ∧
    (r = 3 → ∃ (ρ : Fin r → ℂ) (κ : ℂ), (∀ i, ρ i ≠ 0) ∧ κ ≠ 0 ∧
      (∀ i, h (fun k => decide (k = i)) = ρ i) ∧
      (∀ i j, i ≠ j → h (fun k => decide (k = i ∨ k = j)) = κ * ρ i * ρ j) ∧
      h (fun _ => true) = κ * ∏ i, ρ i) := by
  -- the disjoint-union identity in a diagonal slice
  have hdisj : ∀ i j : Fin r, i ≠ j → ∀ x y : Fin r → Bool, x i = x j → y i = y j →
      (∀ k, (x k && y k) = false) → h (fun k => x k || y k) = h x * h y := by
    intro i j hij x y hx hy hd
    obtain ⟨v₀, v, hv⟩ := hrank i j hij
    exact disj h h0 i j v₀ v hv x y hx hy hd
  refine ⟨fun hr4 => ?_, fun hr3 => ?_⟩
  · refine ⟨fun i => h (fun k => decide (k = i)), fun i => hnz _, ?_⟩
    have hind : ∀ s : Finset (Fin r),
        h (fun l => decide (l ∈ s)) = ∏ i ∈ s, h (fun k => decide (k = i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using h0
      | insert k s hks ih =>
        rw [Finset.prod_insert hks, ← ih]
        -- two equal coordinates outside `k`
        have hcard : (Finset.univ : Finset Bool).card < ((Finset.univ : Finset (Fin r)).erase k).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp; omega
        obtain ⟨i, hi, j, hj, hij, hval⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
          (f := fun l => decide (l ∈ s)) (fun a _ => Finset.mem_univ _)
        have hik : i ≠ k := Finset.ne_of_mem_erase hi
        have hjk : j ≠ k := Finset.ne_of_mem_erase hj
        have := hdisj i j hij (fun l => decide (l ∈ s)) (fun l => decide (l = k)) hval
          (by simp [hik, hjk]) (by
            intro l
            by_cases hl : l = k
            · subst hl; simp [hks]
            · simp [hl])
        rw [mul_comm, ← this]
        congr 1
        funext l
        by_cases hl : l = k
        · subst hl; simp
        · simp [hl]
    intro t
    have ht : t = fun l => decide (l ∈ Finset.univ.filter fun l => t l = true) := by
      funext l; simp
    rw [ht, hind, Finset.prod_filter]
    simp
  · subst hr3
    set ρ : Fin 3 → ℂ := fun i => h (fun k => decide (k = i)) with hρ
    have hρ0 : ∀ i, ρ i ≠ 0 := fun i => hnz _
    have hall : ∀ i j k : Fin 3, i ≠ j → k ≠ i → k ≠ j →
        h (fun _ => true) = h (fun l => decide (l = i ∨ l = j)) * ρ k := by
      intro i j k hij hki hkj
      have hd3 : ∀ i j k l : Fin 3, i ≠ j → k ≠ i → k ≠ j →
          (decide (l = i ∨ l = j) && decide (l = k)) = false := by decide
      have hc3 : ∀ i j k l : Fin 3, i ≠ j → k ≠ i → k ≠ j →
          (decide (l = i ∨ l = j) || decide (l = k)) = true := by decide
      have := hdisj i j hij (fun l => decide (l = i ∨ l = j)) (fun l => decide (l = k))
        (by simp) (by simp [Ne.symm hki, Ne.symm hkj]) (fun l => hd3 i j k l hij hki hkj)
      rw [← this]
      congr 1
      funext l
      exact (hc3 i j k l hij hki hkj).symm
    have h3 : ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide
    refine ⟨ρ, h (fun _ => true) / ∏ i, ρ i, hρ0, ?_, fun i => rfl, ?_, ?_⟩
    · exact div_ne_zero (hnz _) (Finset.prod_ne_zero_iff.2 fun i _ => hρ0 i)
    · intro i j hij
      obtain ⟨k, hki, hkj⟩ := h3 i j
      rw [prod_three ρ i j k hij hki hkj, hall i j k hij hki hkj]
      have := hρ0 i; have := hρ0 j; have := hρ0 k
      field_simp
    · have : ∏ i, ρ i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hρ0 i
      field_simp
