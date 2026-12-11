-- Prove2me | solution 1 for GongMSD.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-11T08:04:16.101784+00:00
-- url     : https://prove2.me/submissions/440abe52-31ca-4d32-a28e-67566e192ef5

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false
open Matrix
open scoped BigOperators
set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

-- e63_frob, e63_sub_sum, e63_coset: reused from our accepted proof of
-- GongMSD.norm_gate_criterion_eq63 (batch J, 2026-12-10).
theorem e63_frob (s : ℕ) {ι : Type*} {m : ℕ} (z : Fin m → BinField s) (G : Fin m → ι → BinField s)
    (i : ι) (j : ℕ) :
    (∑ a, z a • G a) i ^ (2 ^ j) = ∑ a, z a ^ (2 ^ j) * G a i ^ (2 ^ j) := by
  rw [Finset.sum_apply, sum_pow_char_pow 2 j]
  simp [smul_eq_mul, mul_pow]

theorem e63_sub_sum {m : ℕ} (k : ℕ) {M : Type*} [AddCommMonoid M] (f : {a : Fin m // k ≤ a.val} → M) :
    ∑ i, f i = ∑ a : Fin m, if h : k ≤ a.val then f ⟨a, h⟩ else 0 := by
  rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
  refine (Finset.sum_bij (fun i _ => ⟨i.1, by simp [i.2]⟩) (by simp) (by
    intro a _ b _ h
    have := congrArg Subtype.val h
    exact Subtype.ext this)
    (by intro b _; exact ⟨⟨b.1, (Finset.mem_filter.mp b.2).2⟩, by simp, rfl⟩) (by intro a _; rfl))

theorem e63_coset (s : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (G : Fin m → ι → BinField s) (k : ℕ) (u : Fin m → BinField s) (x : ι → BinField s)
    (hx : x - logicalWord G k u ∈ stabSpace G k) :
    ∃ z : Fin m → BinField s, x = ∑ a, z a • G a ∧ ∀ a : Fin m, a.val < k → z a = u a := by
  have hset : {v | ∃ a : Fin m, k ≤ a.val ∧ G a = v} =
      Set.range (fun a : {a : Fin m // k ≤ a.val} => G a.1) := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_range, Subtype.exists, exists_prop]
  rw [stabSpace, hset, Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c, hc⟩ := hx
  refine ⟨fun a => if h : k ≤ a.val then c ⟨a, h⟩ else u a, ?_, ?_⟩
  · have hx' : x = logicalWord G k u + ∑ i, c i • G i.1 := by rw [hc]; abel
    rw [hx', logicalWord, e63_sub_sum k, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases h : k ≤ a.val
    · rw [if_neg (by omega), dif_pos h, zero_add]; simp only [dif_pos h]
    · rw [if_pos (by omega), dif_neg h, add_zero]; simp only [dif_neg h]
  · intro a ha
    simp only [dif_neg (show ¬ k ≤ a.val by omega)]

/-- The bit `[x ≠ 0]` as a natural number. -/
noncomputable def e63tb (s : ℕ) (x : BinField s) : ℕ := if x = 0 then 0 else 1

theorem l42_sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  unfold sgn
  rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

theorem l42_sgn_sum {ι : Type*} (S : Finset ι) (f : ι → ZMod 2) :
    ∏ i ∈ S, sgn (f i) = sgn (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sgn]
  | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, l42_sgn_add]

/-- `Σ_i Γ_i x_i^7 = Σ_{a<k} τ_a z_a^7` for `x = Σ_a z_a g_a` under Eq. (42). -/
theorem l42_key (s : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (G : Fin m → ι → BinField s) (k : ℕ) (Γ : ι → BinField s) (τ : Fin m → BinField s)
    (h42 : TwistedTriorth Γ τ G k) (z : Fin m → BinField s) :
    ∑ i, Γ i * (∑ a, z a • G a) i ^ 7 =
      ∑ a : Fin m, if a.val < k then τ a * z a ^ 7 else 0 := by
  have hx : ∀ i, Γ i * (∑ a, z a • G a) i ^ 7 =
      ∑ a, ∑ b, ∑ c, z c ^ 4 * z b ^ 2 * z a * (Γ i * G c i ^ 4 * G b i ^ 2 * G a i) := by
    intro i
    have h7 : (∑ a, z a • G a) i ^ 7 = (∑ a, z a • G a) i ^ (2 ^ 2) *
        (∑ a, z a • G a) i ^ (2 ^ 1) * (∑ a, z a • G a) i ^ (2 ^ 0) := by ring
    rw [h7, e63_frob, e63_frob, e63_frob]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    ring
  simp_rw [hx]
  have hswap : ∀ F : ι → Fin m → Fin m → Fin m → BinField s,
      ∑ i, ∑ a, ∑ b, ∑ c, F i a b c = ∑ a, ∑ b, ∑ c, ∑ i, F i a b c := by
    intro F
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
  rw [hswap]
  unfold TwistedTriorth at h42
  simp_rw [← Finset.mul_sum, h42]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [mul_ite, mul_zero, ite_and]
  simp [Finset.sum_ite_eq']
  split_ifs <;> ring

theorem l42_main (s : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (G : Fin m → ι → BinField s) (k : ℕ) (Γ : ι → BinField s) (τ : Fin m → BinField s)
    (h42 : TwistedTriorth Γ τ G k) (β : BinField s) (u : Fin m → BinField s) :
    transversalDiag (fun i γ => sgn (tr (β * Γ i * γ ^ 7))) *ᵥ codeState G k u =
      sgn (tr (β * ∑ a : Fin m, if a.val < k then τ a * u a ^ 7 else 0)) • codeState G k u := by
  funext x
  rw [transversalDiag, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  unfold codeState
  split_ifs with hx
  swap
  · simp
  rw [mul_one, mul_one]
  obtain ⟨z, rfl, hz⟩ := e63_coset s G k u x hx
  rw [l42_sgn_sum]
  unfold tr
  rw [← map_sum]
  have hsum : ∑ i, β * Γ i * (∑ a, z a • G a) i ^ 7 = β * ∑ i, Γ i * (∑ a, z a • G a) i ^ 7 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, l42_key s G k Γ τ h42 z]
  congr 3
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with ha
  · rw [hz a ha]
  · rfl

end GongMSD

open GongMSD in
theorem solution (s : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (G : Fin m → ι → BinField s) (k : ℕ) (Γ : ι → BinField s) (τ : Fin m → BinField s)
    (h42 : TwistedTriorth Γ τ G k) (β : BinField s) (u : Fin m → BinField s) :
    transversalDiag (fun i γ => sgn (tr (β * Γ i * γ ^ 7))) *ᵥ codeState G k u =
      sgn (tr (β * ∑ a : Fin m, if a.val < k then τ a * u a ^ 7 else 0)) • codeState G k u :=
  l42_main s G k Γ τ h42 β u
