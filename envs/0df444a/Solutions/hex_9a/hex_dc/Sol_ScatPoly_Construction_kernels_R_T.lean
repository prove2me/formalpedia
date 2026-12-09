-- Prove2me | solution 1 for ScatPoly.Construction.kernels_R_T
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-09T16:08:03.87702+00:00
-- url     : https://prove2.me/submissions/5c40f956-fd50-4c35-bf91-cc38dc32d8d7

import Mathlib
import Definitions.hex_44.hex_1b.Def_ScatPoly_Construction_Model

namespace ScatAux

/-- In a finite field of order `N²`, every `a` with `a^(N+1) = 1` is an `(N-1)`-th power. -/
lemma exists_root {F : Type*} [Field F] [Fintype F] (N : ℕ) (hN : 2 ≤ N)
    (hcard : Fintype.card F = N ^ 2) (a : F) (ha : a ≠ 0) (ha1 : a ^ (N + 1) = 1) :
    ∃ x : F, x ≠ 0 ∧ x ^ (N - 1) = a := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = N ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
      hcard]
  obtain ⟨j, hj⟩ := mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 a ha))
  have hj' : g ^ j = Units.mk0 a ha := hj
  have hpow : g ^ (j * (N + 1)) = 1 := by
    rw [pow_mul, hj']
    ext
    simp [ha1]
  have hdvd := orderOf_dvd_of_pow_eq_one hpow
  rw [hord] at hdvd
  have hfac : N ^ 2 - 1 = (N - 1) * (N + 1) := by
    have : N ^ 2 = N * N := by ring
    rw [this]
    cases N with
    | zero => omega
    | succ m => simp; ring_nf; omega
  rw [hfac] at hdvd
  have hdj : N - 1 ∣ j := Nat.dvd_of_mul_dvd_mul_right (by omega) hdvd
  obtain ⟨m, rfl⟩ := hdj
  refine ⟨((g ^ m : Fˣ) : F), Units.ne_zero _, ?_⟩
  have : (g ^ m) ^ (N - 1) = Units.mk0 a ha := by
    rw [← pow_mul, mul_comm, hj']
  have := congrArg (fun u : Fˣ => (u : F)) this
  simpa using this

end ScatAux

open ScatPoly.Construction ScatCaps.LinearSets

theorem solution (F : Type*) [Field F] [Fintype F] (p r t q : ℕ) [Fact p.Prime] [CharP F p]
    (hp : Odd p) (hr : 0 < r) (hq : q = p ^ r) (ht : 3 ≤ t)
    (hcard : Fintype.card F = q ^ (2 * t))
    (h : F) (hh : h ^ (q ^ t + 1) = -1) :
    (∀ x y : F, Rmap q t h (x + y) = Rmap q t h x + Rmap q t h y) ∧
    (∀ x y : F, Tmap q t h (x + y) = Tmap q t h x + Tmap q t h y) ∧
    (∀ l ∈ subfieldOf F p r t, ∀ x : F, Rmap q t h (l * x) = l * Rmap q t h x) ∧
    (∀ l ∈ subfieldOf F p r t, ∀ x : F, Tmap q t h (l * x) = l * Tmap q t h x) ∧
    IsFqSubspace (subfieldOf F p r t) {x : F | Rmap q t h x = 0} ∧
    HasRank (subfieldOf F p r t) {x : F | Rmap q t h x = 0} 1 ∧
    IsFqSubspace (subfieldOf F p r t) {x : F | Tmap q t h x = 0} ∧
    HasRank (subfieldOf F p r t) {x : F | Tmap q t h x = 0} 1 ∧
    {x : F | Tmap q t h x = 0} =
      (fun x => h ^ q ^ (t - 1) / h ^ q * x) '' {x : F | Rmap q t h x = 0} := by
  classical
  set N := q ^ t with hNdef
  have hpp := (Fact.out : p.Prime)
  have hNp : N = p ^ (r * t) := by rw [hNdef, hq, ← pow_mul]
  have hq1 : 1 < q := by rw [hq]; exact Nat.one_lt_pow (by omega) hpp.one_lt
  have hN2 : 2 ≤ N := by
    have : q ≤ q ^ t := Nat.le_self_pow (by omega) q
    omega
  have hqodd : Odd q := by rw [hq]; exact hp.pow
  have hNodd : Odd N := hqodd.pow
  have hmem : ∀ l, l ∈ subfieldOf F p r t ↔ l ^ N = l := by
    intro l
    unfold subfieldOf
    rw [RingHom.mem_eqLocusField, iterateFrobenius_def, hNp]
    rfl
  have hadd : ∀ x y : F, (x + y) ^ N = x ^ N + y ^ N := by
    intro x y; rw [hNp]; exact add_pow_char_pow x y p (r * t)
  have hh0 : h ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hh
    have : (0 : F) = -1 := hh
    have h1 : (1 : F) = 0 := by linear_combination this
    exact one_ne_zero h1
  set c := h ^ q ^ (t - 1) / h ^ q with hc
  have hc0 : c ≠ 0 := div_ne_zero (pow_ne_zero _ hh0) (pow_ne_zero _ hh0)
  have hRdef : ∀ x, Rmap q t h x = x ^ N + c * x := fun x => rfl
  have hTdef : ∀ x, Tmap q t h x = x ^ N + c⁻¹ * x := by
    intro x; show x ^ q ^ t + h ^ q / h ^ q ^ (t - 1) * x = _; rw [hc, inv_div]
  have hcN : c ^ (N + 1) = 1 := by
    have e1 : (h ^ q ^ (t - 1)) ^ (N + 1) = -1 := by
      rw [← pow_mul, mul_comm, pow_mul, hh]
      exact (Odd.pow hqodd).neg_one_pow
    have e2 : (h ^ q) ^ (N + 1) = -1 := by
      rw [← pow_mul, mul_comm, pow_mul, hh]
      exact hqodd.neg_one_pow
    rw [hc, div_pow, e1, e2]; norm_num
  have hcinvN : (c⁻¹) ^ (N + 1) = 1 := by rw [inv_pow, hcN, inv_one]
  -- generic facts for maps `x ↦ x^N + e x`
  have lin_add : ∀ e : F, ∀ x y : F, (x + y) ^ N + e * (x + y) = (x ^ N + e * x) + (y ^ N + e * y) := by
    intro e x y; rw [hadd]; ring
  have lin_mul : ∀ e : F, ∀ l ∈ subfieldOf F p r t, ∀ x : F,
      (l * x) ^ N + e * (l * x) = l * (x ^ N + e * x) := by
    intro e l hl x; rw [mul_pow, (hmem l).mp hl]; ring
  have subsp : ∀ e : F, IsFqSubspace (subfieldOf F p r t) {x : F | x ^ N + e * x = 0} := by
    intro e
    refine ⟨by simp [zero_pow (by omega : N ≠ 0)], fun u v hu hv => ?_, fun a u hu => ?_⟩
    · simp only [Set.mem_ofPred_eq] at hu hv ⊢; rw [lin_add, hu, hv, add_zero]
    · simp only [Set.mem_ofPred_eq, smul_eq_mul] at hu ⊢
      rw [lin_mul e a a.2, hu, mul_zero]
  have rank1 : ∀ e : F, e ≠ 0 → e ^ (N + 1) = 1 →
      HasRank (subfieldOf F p r t) {x : F | x ^ N + e * x = 0} 1 := by
    intro e he heN
    have hm1 : (-e) ^ (N + 1) = 1 := by
      rw [neg_pow, heN, mul_one]
      exact (hNodd.add_one).neg_one_pow
    have hcardF : Fintype.card F = N ^ 2 := by rw [hcard, hNdef, ← pow_mul, mul_comm]
    obtain ⟨x0, hx0, hx0p⟩ := ScatAux.exists_root N hN2 hcardF (-e) (neg_ne_zero.mpr he) hm1
    have hx0N : x0 ^ N = -e * x0 := by
      rw [← hx0p, ← pow_succ, Nat.sub_add_cancel (by omega)]
    unfold HasRank
    rw [pow_one]
    symm
    apply Nat.card_congr
    refine Equiv.ofBijective (fun l => ⟨(l : F) * x0, ?_⟩) ⟨?_, ?_⟩
    · show ((l : F) * x0) ^ N + e * ((l : F) * x0) = 0
      rw [lin_mul e l l.2, hx0N]; ring
    · intro l l' hll
      have : (l : F) * x0 = l' * x0 := congrArg Subtype.val hll
      exact Subtype.ext (mul_right_cancel₀ hx0 this)
    · rintro ⟨x, hx⟩
      simp only [Set.mem_ofPred_eq] at hx
      refine ⟨⟨x / x0, (hmem _).mpr ?_⟩, ?_⟩
      · have hxN : x ^ N = -e * x := by linear_combination hx
        rw [div_pow, hxN, hx0N]
        field_simp
      · apply Subtype.ext
        show x / x0 * x0 = x
        field_simp
  refine ⟨fun x y => by rw [hRdef, hRdef, hRdef]; exact lin_add c x y,
    fun x y => by rw [hTdef, hTdef, hTdef]; exact lin_add c⁻¹ x y,
    fun l hl x => by rw [hRdef, hRdef]; exact lin_mul c l hl x,
    fun l hl x => by rw [hTdef, hTdef]; exact lin_mul c⁻¹ l hl x, ?_, ?_, ?_, ?_, ?_⟩
  · have : {x : F | Rmap q t h x = 0} = {x : F | x ^ N + c * x = 0} := by ext x; simp [hRdef]
    rw [this]; exact subsp c
  · have : {x : F | Rmap q t h x = 0} = {x : F | x ^ N + c * x = 0} := by ext x; simp [hRdef]
    rw [this]; exact rank1 c hc0 hcN
  · have : {x : F | Tmap q t h x = 0} = {x : F | x ^ N + c⁻¹ * x = 0} := by ext x; simp [hTdef]
    rw [this]; exact subsp c⁻¹
  · have : {x : F | Tmap q t h x = 0} = {x : F | x ^ N + c⁻¹ * x = 0} := by ext x; simp [hTdef]
    rw [this]; exact rank1 c⁻¹ (inv_ne_zero hc0) hcinvN
  · ext y
    simp only [Set.mem_ofPred_eq, Set.mem_image, hTdef, hRdef]
    have hcN' : c ^ N * c = 1 := by rw [← pow_succ]; exact hcN
    have hcNi : c ^ N = c⁻¹ := eq_inv_of_mul_eq_one_left hcN'
    constructor
    · intro hy
      refine ⟨y / c, ?_, by field_simp⟩
      have hyN : y ^ N = -c⁻¹ * y := by linear_combination hy
      rw [div_pow, hyN, hcNi]
      field_simp
      ring
    · rintro ⟨x, hx, rfl⟩
      have hxN : x ^ N = -c * x := by linear_combination hx
      rw [mul_pow, hxN, hcNi]
      field_simp
      ring
