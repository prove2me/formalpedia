-- Prove2me | solution 1 for Erdos274.Step4.false_of_small_primes
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:33:35.563907+00:00
-- url     : https://prove2.me/submissions/461be009-e4e3-4150-9039-d81ef29dd955

module
public import Definitions.hex_0e.hex_29.Def_Erdos274_KnownCases_Solvable_Chamber
public import Definitions.hex_91.hex_d3.Def_Erdos274_KnownCases_Solvable_Step4Closure
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_a1.hex_46.Def_Erdos274_KnownCases_Solvable_Minimality
public import Definitions.hex_a4.hex_5b.Def_Erdos274_ExactCovering_FiniteIndex
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.IntervalCases
public import Lean.Elab.Tactic.Omega
public import Definitions.hex_25.hex_fb.Def_Erdos274_KnownCases_Solvable_SmallPrimes
public import Theorems.hex_e0.hex_ea.Thm_Erdos274_Step4_eq_of_coprime_index
public import Theorems.hex_93.hex_af.Thm_Erdos274_DivisorWeight_Smooth_mul
public import Theorems.hex_bb.hex_37.Thm_Erdos274_DivisorWeight_Smooth_of_dvd
public import Theorems.hex_95.hex_75.Thm_Erdos274_DivisorWeight_W_univ_ratio
public import Theorems.hex_f4.hex_1e.Thm_Erdos274_DivisorWeight_coe_one_sub_ratioN
public import Theorems.hex_31.hex_28.Thm_Erdos274_DivisorWeight_vec_injOn
public import Theorems.hex_38.hex_9f.Thm_Erdos274_DivisorWeight_vec_le_iff
public import Theorems.hex_0c.hex_a0.Thm_Erdos274_DivisorWeight_w_vec
public import Theorems.hex_9f.hex_13.Thm_Erdos274_ExpWeight_W_empty
public import Theorems.hex_1b.hex_38.Thm_Erdos274_ExpWeight_W_shift
public import Theorems.hex_ae.hex_13.Thm_Erdos274_ExpWeight_W_singleton
public import Theorems.hex_a1.hex_32.Thm_Erdos274_ExpWeight_W_union_of_disjoint
public import Theorems.hex_0d.hex_13.Thm_Erdos274_ExpWeight_mem_shift
public import Theorems.hex_ce.hex_05.Thm_Erdos274_ExpWeight_sum_add_weight_le_W_of_injOn
public import Theorems.hex_43.hex_13.Thm_Erdos274_Group_ExactCovering_cellEquiv_apply
public import Theorems.hex_4c.hex_f9.Thm_Erdos274_Group_ExactCovering_part_ne_top_of_one_lt_card
public import Theorems.hex_05.hex_26.Thm_Erdos274_PrimeOrder_piBelow_def
public import Theorems.hex_38.hex_ed.Thm_Erdos274_Step4Closure_prod_le_piBelow
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
public import Theorems.hex_0e.hex_c1.Thm_Erdos274_exactCovering_sum_inv_index_of_finite
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
attribute [local simp] Erdos274.ExpWeight.W_empty
attribute [local simp] Erdos274.Group.ExactCovering.cellEquiv_apply
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorMass_singleton
attribute [local simp] Erdos274.mass_empty



set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4
open QuotientShadow SevenJoin ExpWeight ApexCharging DivisorWeight PrimeOrder
open scoped ENNReal NNReal Pointwise
universe u v
variable {G : Type u} [Group G] {κ : Type v} [Fintype κ]
namespace Erdos274.Step4
theorem _root_.solution [Finite G] (C : Group.ExactCovering G κ)
    (hκ : 1 < Fintype.card κ) (hinj : Function.Injective fun i ↦ (C.parts i).index)
    (hno2 : ∀ i, (C.parts i).index ≠ 2) (h3 : ∀ q, q.Prime → q ∣ Nat.card G → q ≤ 3) :
    False := by
  classical
  set n := Nat.card G with hndef
  have hn0 : n ≠ 0 := Nat.card_pos.ne'
  set d : κ → ℕ := fun i ↦ (C.parts i).index with hd
  have hdn : ∀ i, d i ∣ n := fun i ↦ (C.parts i).index_dvd_card
  have hd1 : ∀ i, d i ≠ 1 := fun i h ↦
    C.part_ne_top_of_one_lt_card hκ i (Subgroup.index_eq_one.mp h)
  have hd0 : ∀ i, d i ≠ 0 := fun i ↦ (C.parts i).index_ne_zero_of_finite
  -- the prime factors of an index are `2` or `3`
  have hpf : ∀ i, ∀ r, r.Prime → r ∣ d i → r = 2 ∨ r = 3 := by
    intro i r hr hri
    have := h3 r hr ((hri.trans (hdn i)))
    interval_cases r <;> simp_all (config := { decide := true })
  -- every index is even, or every index is divisible by `3`
  have hcase : (∀ i, 2 ∣ d i) ∨ (∀ i, 3 ∣ d i) := by
    by_contra hno
    push Not at hno
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hno
    have hcop : Nat.Coprime (d i) (d j) := by
      refine Nat.coprime_of_dvd fun r hr hri hrj ↦ ?_
      rcases hpf j r hr hrj with rfl | rfl
      · exact hi hri
      · exact hj hrj
    have hij := eq_of_coprime_index C hcop
    subst hij
    rcases Nat.exists_prime_and_dvd (hd1 i) with ⟨r, hr, hri⟩
    rcases hpf i r hr hri with rfl | rfl
    · exact hi hri
    · exact hj hri
  -- the coordinates
  let ι := {x // x ∈ n.primeFactors}
  let q : ι → ℕ := Subtype.val
  have hq : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors i.2
  have hqi : Function.Injective q := Subtype.val_injective
  have hsm : Smooth q n := ⟨hn0, fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  have hsmd : ∀ i, Smooth q (d i) := fun i ↦ hsm.of_dvd (hdn i)
  have hinjv : Set.InjOn (fun i ↦ vec q (d i)) (Finset.univ : Finset κ) :=
    fun a _ b _ h ↦ hinj (vec_injOn hq hqi (hsmd a) (hsmd b) h)
  -- `∑ 1/dᵢ = 1` and `Π ≤ 3`
  have hsum : ∑ i, w (ratio q) (vec q (d i)) = 1 := by
    have hQ := exactCovering_sum_inv_index_of_finite C
    have hR : ∑ i, ((d i : ℝ≥0)⁻¹ : ℝ≥0) = 1 := by
      rw [← NNReal.coe_inj]
      have h := congrArg (Rat.cast : ℚ → ℝ) hQ
      push_cast at h ⊢
      exact h
    rw [Finset.sum_congr rfl fun i _ ↦ w_vec hq hqi (hsmd i), ← ENNReal.ofNNReal_finsetSum, hR]
    rfl
  have hPi : (PiN q : ℝ≥0∞) ≤ 3 := by
    have h := Step4Closure.prod_le_piBelow Nat.prime_three (Q := n.primeFactors) fun x hx ↦
      ⟨Nat.prime_of_mem_primeFactors hx,
        h3 x (Nat.prime_of_mem_primeFactors hx) (Nat.dvd_of_mem_primeFactors hx)⟩
    have hp3 : piBelow 3 = 2 := by
      rw [piBelow_def, show Nat.primesBelow 3 = {2} by decide]
      simp [mertensProd]
      norm_num
    rw [hp3] at h
    have hPiR : (PiN q : ℝ) ≤ 3 := by
      refine le_trans (le_of_eq ?_) (h.trans (by norm_num))
      rw [PiN, NNReal.coe_prod, ← Finset.prod_coe_sort n.primeFactors]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [NNReal.coe_inv, coe_one_sub_ratioN hq i]
    have : PiN q ≤ 3 := by exact_mod_cast hPiR
    exact_mod_cast this
  have hWu : W (ratio q) Set.univ = (PiN q : ℝ≥0∞) := W_univ_ratio hq
  -- an extra point of the target set, not an index
  -- a target set containing every index vector and one more point has weight above `1`
  have hkey : ∀ (S : Set (ι → ℕ)) (x : ι → ℕ), x ∈ S → (∀ i, x ≠ vec q (d i)) →
      (∀ i, vec q (d i) ∈ S) → 1 + w (ratio q) x ≤ W (ratio q) S := by
    intro S x hxS hx hS
    have h := sum_add_weight_le_W_of_injOn (r := ratio q)
      (J := Finset.univ) (fun i ↦ vec q (d i)) hinjv x S hxS
      (fun i _ ↦ hx i) (fun i _ ↦ hS i)
    simpa only [hsum] using h
  -- the extra point `t·n`
  have hsmt : ∀ t, t ∣ n → Smooth q (t * n) := by
    intro t ht
    exact (hsm.of_dvd ht).mul hsm
  have hnew : ∀ t, 1 < t → t ∣ n → ∀ i, vec q (t * n) ≠ vec q (d i) := by
    intro t ht htn i h
    have := vec_injOn hq hqi (hsmt t htn) (hsmd i) h
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (hdn i)
    rw [← this] at hle
    nlinarith [Nat.pos_of_ne_zero hn0]
  have hwpos : ∀ t, t ∣ n → w (ratio q) (vec q (t * n)) ≠ 0 := by
    intro t htn
    rw [w_vec hq hqi (hsmt t htn), ne_eq, ENNReal.coe_eq_zero, inv_eq_zero, Nat.cast_eq_zero]
    exact (hsmt t htn).1
  obtain ⟨i₀⟩ : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  rcases hcase with h2 | h3'
  · -- every index is even, and none is `2`
    have h2n : 2 ∣ n := (h2 i₀).trans (hdn i₀)
    have hs2 : Smooth q 2 := hsm.of_dvd h2n
    have hn1 : 1 < n := by
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (hdn i₀)
      have := hd1 i₀
      have := hd0 i₀
      omega
    set S := shift (vec q 2) Set.univ \ {vec q 2} with hS
    have hin : ∀ z, vec q 2 ≤ z → z ≠ vec q 2 → z ∈ S := fun z hz hne ↦
      ⟨mem_shift.mpr ⟨hz, Set.mem_univ _⟩, hne⟩
    have hk := hkey S (vec q (2 * n))
      (hin _ ((vec_le_iff hs2 (hsmt 2 h2n).1).mpr (Dvd.intro n rfl))
        fun h ↦ by
          have := vec_injOn hq hqi (hsmt 2 h2n) hs2 h
          omega)
      (hnew 2 (by norm_num) h2n)
      fun i ↦ hin _ ((vec_le_iff hs2 (hd0 i)).mpr (h2 i))
        fun h ↦ hno2 i (vec_injOn hq hqi (hsmd i) hs2 h)
    have hsplit : W (ratio q) S + w (ratio q) (vec q 2) =
        W (ratio q) (shift (vec q 2) Set.univ) := by
      have hsub : {vec q 2} ⊆ shift (vec q 2) Set.univ := by
        rw [Set.singleton_subset_iff]
        exact mem_shift.mpr ⟨le_rfl, Set.mem_univ _⟩
      rw [← W_singleton, ← W_union_of_disjoint Set.disjoint_sdiff_left,
        Set.sdiff_union_of_subset hsub]
    rw [W_shift, hWu, w_vec hq hqi hs2] at hsplit
    have hbound : 1 + w (ratio q) (vec q (2 * n)) + ((((2 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ≤
        1 + ((((2 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      calc 1 + w (ratio q) (vec q (2 * n)) + ((((2 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)
          ≤ W (ratio q) S + ((((2 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by gcongr
        _ = ((((2 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) * (PiN q : ℝ≥0∞) := hsplit
        _ ≤ ((((2 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) * 3 := by gcongr
        _ = 1 + ((((2 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
          rw [← ENNReal.coe_ofNat, ← ENNReal.coe_one, ← ENNReal.coe_mul, ← ENNReal.coe_add]
          congr 1
          rw [← NNReal.coe_inj]
          push_cast
          norm_num
    have hb := (ENNReal.add_le_add_iff_right ENNReal.coe_ne_top).mp hbound
    exact (ENNReal.lt_add_right ENNReal.one_ne_top (hwpos 2 h2n)).not_ge hb
  · -- every index is divisible by `3`
    have h3n : 3 ∣ n := (h3' i₀).trans (hdn i₀)
    have hs3 : Smooth q 3 := hsm.of_dvd h3n
    set S := shift (vec q 3) Set.univ with hS
    have hin : ∀ z, vec q 3 ≤ z → z ∈ S := fun z hz ↦ mem_shift.mpr ⟨hz, Set.mem_univ _⟩
    have hk := hkey S (vec q (3 * n))
      (hin _ ((vec_le_iff hs3 (hsmt 3 h3n).1).mpr (Dvd.intro n rfl)))
      (hnew 3 (by norm_num) h3n)
      fun i ↦ hin _ ((vec_le_iff hs3 (hd0 i)).mpr (h3' i))
    rw [hS, W_shift, hWu, w_vec hq hqi hs3] at hk
    have hb : 1 + w (ratio q) (vec q (3 * n)) ≤ 1 := by
      refine hk.trans ?_
      calc ((((3 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) * (PiN q : ℝ≥0∞)
          ≤ ((((3 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) * 3 := by gcongr
        _ = 1 := by
          rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul, ← ENNReal.coe_one]
          congr 1
          rw [← NNReal.coe_inj]
          push_cast
          norm_num
    exact (ENNReal.lt_add_right ENNReal.one_ne_top (hwpos 3 h3n)).not_ge hb
end Erdos274.Step4
