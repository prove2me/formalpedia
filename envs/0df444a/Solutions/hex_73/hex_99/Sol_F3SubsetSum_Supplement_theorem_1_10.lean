-- Prove2me | solution 1 for F3SubsetSum.Supplement.theorem_1_10
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-09T10:55:20.990543+00:00
-- url     : https://prove2.me/submissions/4d7d4123-a85a-43ce-8749-4bf7f71d6557

import Mathlib
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin
import Definitions.hex_cb.hex_14.Def_F3SubsetSum_MachineCodes
import Definitions.hex_62.hex_a6.Def_F3SubsetSum_Supplement_SubsetSumQ
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime

set_option autoImplicit false

namespace T10Prob

/-! ## Section 1: Parameter & Threshold Helpers -/

def mBlk (q d' : ℕ) : ℕ :=
  let k := (q + 3) / 4
  let p := k - 1
  (d' + 1) * ∏ j ∈ Finset.range p, (p ^ j * d' + k)

theorem threshold_bounds_q3 (n : ℕ) (hn : 1 ≤ n) : (n + 1) ^ 2 ≤ 3 ^ 9 * n ^ 2 := by
  have h1 : n + 1 ≤ 2 * n := by omega
  calc
    (n + 1) ^ 2 ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = 4 * n ^ 2 := by ring
    _ ≤ 3 ^ 9 * n ^ 2 := by nlinarith

theorem mBlk_pos (q d' : ℕ) (hq : 5 ≤ q) : 1 ≤ mBlk q d' := by
  unfold mBlk
  have hk : 1 ≤ (q + 3) / 4 := by omega
  have hprod :
      0 < ∏ j ∈ Finset.range ((q + 3) / 4 - 1), (((q + 3) / 4 - 1) ^ j * d' + (q + 3) / 4) :=
    Finset.prod_pos fun _ _ => by omega
  nlinarith

theorem mBlk_mono {q d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : mBlk q d₁ ≤ mBlk q d₂ := by
  unfold mBlk
  refine Nat.mul_le_mul (by omega) ?_
  refine Finset.prod_le_prod' fun _ _ => ?_
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _

theorem threshold_bounds_q5 (q n : ℕ) (hq : 5 ≤ q) (hn : 1 ≤ n) :
    2 * n + 1 + (4 * n + 2) * (2 * q.size + 2) * mBlk q (n - 1) ≤
      q ^ (q ^ 2) * n ^ (1 + (q + 3) / 4) := by
  set k := (q + 3) / 4
  set p := k - 1
  have hk2 : 2 ≤ k := by omega
  have hp1 : 1 ≤ p := by omega
  have hk_eq : p + 1 = k := by omega
  have h4p : 4 * p ≤ q := by omega
  have hpq : p ≤ q := by omega
  have hkq : k ≤ q := by omega
  have hq1 : 1 ≤ q := by omega
  have hq2 : 2 ≤ q := by omega
  have hm_prod :
      ∏ j ∈ Finset.range p, (p ^ j * (n - 1) + k) ≤ (2 * q ^ p * n) ^ p := by
    calc
      ∏ j ∈ Finset.range p, (p ^ j * (n - 1) + k)
          ≤ ∏ _j ∈ Finset.range p, (2 * q ^ p * n) := by
            refine Finset.prod_le_prod' fun j hj => ?_
            have hjp : j ≤ p := Nat.le_of_lt (Finset.mem_range.1 hj)
            have hpj : p ^ j ≤ q ^ p := by
              calc
                p ^ j ≤ q ^ j := Nat.pow_le_pow_left hpq j
                _ ≤ q ^ p := Nat.pow_le_pow_right hq1 hjp
            have h1 : p ^ j * (n - 1) ≤ q ^ p * n := Nat.mul_le_mul hpj (by omega)
            have h2 : k ≤ q ^ p * n := by
              calc
                k ≤ q := hkq
                _ = q ^ 1 := (pow_one q).symm
                _ ≤ q ^ p := Nat.pow_le_pow_right hq1 hp1
                _ = q ^ p * 1 := (mul_one _).symm
                _ ≤ q ^ p * n := Nat.mul_le_mul_left _ hn
            calc
              p ^ j * (n - 1) + k ≤ q ^ p * n + q ^ p * n := Nat.add_le_add h1 h2
              _ = 2 * q ^ p * n := by ring
      _ = (2 * q ^ p * n) ^ p := by rw [Finset.prod_const, Finset.card_range]
  have hm_bound : mBlk q (n - 1) ≤ q ^ (p * p + p) * n ^ k := by
    have hsub : n - 1 + 1 = n := by omega
    have h2p : 2 ^ p ≤ q ^ p := Nat.pow_le_pow_left hq2 p
    calc
      mBlk q (n - 1)
          = (n - 1 + 1) * ∏ j ∈ Finset.range p, (p ^ j * (n - 1) + k) := rfl
      _ = n * ∏ j ∈ Finset.range p, (p ^ j * (n - 1) + k) := by rw [hsub]
      _ ≤ n * (2 * q ^ p * n) ^ p := Nat.mul_le_mul_left n hm_prod
      _ = 2 ^ p * q ^ (p * p) * (n * n ^ p) := by
          rw [mul_pow, mul_pow, ← pow_mul]
          ring
      _ = 2 ^ p * q ^ (p * p) * n ^ k := by
          rw [← hk_eq, add_comm p 1, pow_add, pow_one]
      _ ≤ q ^ p * q ^ (p * p) * n ^ k := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2p)
      _ = q ^ (p * p + p) * n ^ k := by rw [← pow_add, add_comm p (p * p)]
  have hqsize : q.size ≤ q := Nat.size_le.2 Nat.lt_two_pow_self
  have hqsize_bd : 2 * q.size + 2 ≤ 3 * q := by omega
  have h4n : 4 * n + 2 ≤ 6 * n := by omega
  have h2n : 2 * n + 1 ≤ 3 * n := by omega
  have hn_pow : n ≤ n ^ (1 + k) := by
    calc
      n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ (1 + k) := Nat.pow_le_pow_right hn (by omega)
  have hterm2 :
      (4 * n + 2) * (2 * q.size + 2) * mBlk q (n - 1) ≤
        18 * q ^ (p * p + p + 1) * n ^ (1 + k) := by
    calc
      (4 * n + 2) * (2 * q.size + 2) * mBlk q (n - 1)
          ≤ (6 * n) * (3 * q) * (q ^ (p * p + p) * n ^ k) := by
            exact Nat.mul_le_mul (Nat.mul_le_mul h4n hqsize_bd) hm_bound
      _ = 18 * (q * q ^ (p * p + p)) * (n * n ^ k) := by ring
      _ = 18 * q ^ (p * p + p + 1) * n ^ (1 + k) := by
            rw [← pow_succ' q (p * p + p), add_comm 1 k, ← pow_succ' n k]
  have hq_pow_pos : 1 ≤ q ^ (p * p + p + 1) := Nat.one_le_pow _ _ hq1
  have h25 : 25 ≤ q ^ 2 := by nlinarith
  have hexp16 : 16 * (p * p + p + 3) ≤ 16 * q ^ 2 := by nlinarith
  have hexp : p * p + p + 3 ≤ q ^ 2 := by omega
  have hq_exp : q ^ (p * p + p + 3) ≤ q ^ (q ^ 2) := Nat.pow_le_pow_right hq1 hexp
  calc
    2 * n + 1 + (4 * n + 2) * (2 * q.size + 2) * mBlk q (n - 1)
        ≤ 3 * n ^ (1 + k) + 18 * q ^ (p * p + p + 1) * n ^ (1 + k) := by
          exact Nat.add_le_add (le_trans h2n (Nat.mul_le_mul_left 3 hn_pow)) hterm2
    _ = (3 + 18 * q ^ (p * p + p + 1)) * n ^ (1 + k) := by ring
    _ ≤ (25 * q ^ (p * p + p + 1)) * n ^ (1 + k) := by
          refine Nat.mul_le_mul_right _ ?_
          omega
    _ ≤ (q ^ 2 * q ^ (p * p + p + 1)) * n ^ (1 + k) := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h25)
    _ = q ^ (p * p + p + 3) * n ^ (1 + k) := by
          rw [← pow_add]; ring_nf
    _ ≤ q ^ (q ^ 2) * n ^ (1 + k) := Nat.mul_le_mul_right _ hq_exp

/-! ## Private Equivalence & Counting Helpers -/

private def linearFormEquiv {q m : ℕ} [Fact q.Prime] (α : Fin m → ZMod q)
    (i₀ : Fin m) (hα : α i₀ ≠ 0) :
    (Fin m → ZMod q) ≃ (Fin m → ZMod q) where
  toFun v i := if i = i₀ then ∑ j, α j * v j else v i
  invFun w i := if i = i₀ then (α i₀)⁻¹ * (w i₀ - ∑ j ∈ Finset.univ.erase i₀, α j * w j) else w i
  left_inv v := by
    ext i
    by_cases hi : i = i₀
    · subst hi
      simp only [↓reduceIte]
      have hsum :
          ∑ j ∈ Finset.univ.erase i, α j * (if j = i then ∑ r, α r * v r else v j) =
            ∑ j ∈ Finset.univ.erase i, α j * v j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j ≠ i := (Finset.mem_erase.1 hj).1
        simp [hji]
      rw [hsum]
      have hsplit : α i * v i + ∑ j ∈ Finset.univ.erase i, α j * v j = ∑ j, α j * v j :=
        Finset.add_sum_erase Finset.univ (fun j => α j * v j) (Finset.mem_univ i)
      rw [← hsplit, add_sub_cancel_right, inv_mul_cancel_left₀ hα]
    · simp [hi]
  right_inv w := by
    ext i
    by_cases hi : i = i₀
    · subst hi
      simp only [↓reduceIte]
      have hsplit :=
        Finset.add_sum_erase Finset.univ
          (fun j =>
            α j *
              (if j = i then (α i)⁻¹ * (w i - ∑ r ∈ Finset.univ.erase i, α r * w r) else w j))
          (Finset.mem_univ i)
      rw [← hsplit]
      have hfirst :
          α i * ((α i)⁻¹ * (w i - ∑ r ∈ Finset.univ.erase i, α r * w r)) =
            w i - ∑ r ∈ Finset.univ.erase i, α r * w r :=
        mul_inv_cancel_left₀ hα _
      have hrest :
          ∑ j ∈ Finset.univ.erase i,
              α j *
                (if j = i then (α i)⁻¹ * (w i - ∑ r ∈ Finset.univ.erase i, α r * w r) else w j) =
            ∑ j ∈ Finset.univ.erase i, α j * w j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j ≠ i := (Finset.mem_erase.1 hj).1
        simp [hji]
      rw [if_pos rfl, hfirst, hrest, sub_add_cancel]
    · simp [hi]

private lemma card_filter_linearForm_zero {q m : ℕ} [Fact q.Prime] [NeZero q]
    (α : Fin m → ZMod q) (i₀ : Fin m) (hα : α i₀ ≠ 0) :
    (Finset.univ.filter fun v : Fin m → ZMod q => (∑ j, α j * v j) = 0).card = q ^ (m - 1) := by
  let e := linearFormEquiv α i₀ hα
  have hcard :
      (Finset.univ.filter fun v : Fin m → ZMod q => (∑ j, α j * v j) = 0).card =
        (Finset.univ.filter fun w : Fin m → ZMod q => w i₀ = 0).card := by
    refine Finset.card_equiv e fun v => ?_
    simp [e, linearFormEquiv]
  rw [hcard]
  have hpi :
      (Finset.univ.filter fun w : Fin m → ZMod q => w i₀ = 0) =
        (Fintype.piFinset fun _ : Fin m => (Finset.univ : Finset (ZMod q))).filter
          (fun w => w i₀ = 0) := by
    ext w
    simp
  rw [hpi, Fintype.card_filter_piFinset_const_eq_of_mem _ _ (Finset.mem_univ (0 : ZMod q))]
  simp [ZMod.card]

/-! ## Section 2: Basis Failure Bound -/

open Classical in
theorem basis_fail_bound (q : ℕ) [Fact q.Prime] (hq : 5 ≤ q) (n : ℕ) (hn : 1 ≤ n) :
    ((Finset.univ.filter fun H : Fin (2 * n) → Fin n → ZMod q =>
        Submodule.span (ZMod q) (Set.range H) ≠ ⊤).card : ℝ) /
      (q : ℝ) ^ (2 * n * n) ≤ (2 : ℝ) ^ (-(n : ℝ) - 1) := by
  have : NeZero q := ⟨by omega⟩
  let Bad : Finset (Fin (2 * n) → Fin n → ZMod q) :=
    Finset.univ.filter fun H => Submodule.span (ZMod q) (Set.range H) ≠ ⊤
  let NZ : Finset (Fin n → ZMod q) := Finset.univ.filter fun y => y ≠ 0
  let R : (Fin (2 * n) → Fin n → ZMod q) → (Fin n → ZMod q) → Prop :=
    fun H y => ∀ i : Fin (2 * n), (∑ j : Fin n, y j * H i j) = 0
  have hBad_ex : ∀ H ∈ Bad, ∃ y ∈ NZ, R H y := by
    intro H hH
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hH
    have hlt : Submodule.span (ZMod q) (Set.range H) < ⊤ := lt_top_iff_ne_top.mpr hH
    obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    let y : Fin n → ZMod q := fun j => φ (Pi.single j 1)
    have hφ_eq : ∀ x : Fin n → ZMod q, φ x = ∑ j : Fin n, y j * x j := by
      intro x
      have hx : x = ∑ j : Fin n, x j • Pi.single j (1 : ZMod q) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      simp [map_sum, map_smul, smul_eq_mul, y, mul_comm]
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply hφ_ne
      exact LinearMap.ext fun x => by simp [hφ_eq x, hy0]
    refine ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy_ne⟩, fun i => ?_⟩
    have hi_mem : H i ∈ Submodule.span (ZMod q) (Set.range H) :=
      Submodule.subset_span ⟨i, rfl⟩
    have hi_ker : φ (H i) = 0 := hφ_ker hi_mem
    rwa [hφ_eq (H i)] at hi_ker
  have hBad_deg : ∀ H ∈ Bad, q - 1 ≤ (NZ.filter fun y => R H y).card := by
    intro H hH
    obtain ⟨y₀, hy₀_mem, hy₀_R⟩ := hBad_ex H hH
    have hy₀_ne : y₀ ≠ 0 := (Finset.mem_filter.1 hy₀_mem).2
    have hj₀ : ∃ j₀ : Fin n, y₀ j₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hy₀_ne (funext h)
    obtain ⟨j₀, hj₀⟩ := hj₀
    let C : Finset (ZMod q) := Finset.univ.filter fun c => c ≠ 0
    have hC_card : C.card = q - 1 := by
      have hC_eq : C = Finset.univ.erase (0 : ZMod q) := by
        ext c
        simp [C, Finset.mem_erase]
      rw [hC_eq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    rw [← hC_card]
    refine Finset.card_le_card_of_injOn (fun c => c • y₀) ?_ ?_
    · intro c hc
      simp only [C, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp only [Finset.mem_coe, Finset.mem_filter, NZ, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro h0
        have h0' := congrFun h0 j₀
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at h0'
        rcases h0' with hc0 | hj0'
        · exact hc hc0
        · exact hj₀ hj0'
      · intro i
        calc
          ∑ j : Fin n, (c • y₀) j * H i j = ∑ j : Fin n, c * (y₀ j * H i j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp [smul_eq_mul, mul_assoc]
          _ = c * ∑ j : Fin n, y₀ j * H i j := by rw [← Finset.mul_sum]
          _ = c * 0 := by rw [hy₀_R i]
          _ = 0 := mul_zero c
    · intro c₁ _ c₂ _ heq
      have h1 := congrFun heq j₀
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      exact mul_right_cancel₀ hj₀ h1
  have hdouble :
      (q - 1) * Bad.card ≤ ∑ y ∈ NZ, (Finset.univ.filter fun H => R H y).card := by
    calc
      (q - 1) * Bad.card = ∑ _H ∈ Bad, (q - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ H ∈ Bad, (NZ.filter fun y => R H y).card := Finset.sum_le_sum hBad_deg
      _ ≤ ∑ H : Fin (2 * n) → Fin n → ZMod q, (NZ.filter fun y => R H y).card :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = ∑ H : Fin (2 * n) → Fin n → ZMod q, ∑ y ∈ NZ, (if R H y then 1 else 0) := by
          refine Finset.sum_congr rfl fun H _ => ?_
          rw [Finset.card_filter]
      _ = ∑ y ∈ NZ, ∑ H : Fin (2 * n) → Fin n → ZMod q, (if R H y then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ y ∈ NZ, (Finset.univ.filter fun H => R H y).card := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.card_filter]
  have hrow :
      ∀ y ∈ NZ, (Finset.univ.filter fun H => R H y).card = q ^ (2 * n * (n - 1)) := by
    intro y hy
    have hy_ne : y ≠ 0 := (Finset.mem_filter.1 hy).2
    have hj₀ : ∃ j₀ : Fin n, y j₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hy_ne (funext h)
    obtain ⟨j₀, hj₀⟩ := hj₀
    let Row : Finset (Fin n → ZMod q) := Finset.univ.filter fun v => (∑ j, y j * v j) = 0
    have hpi :
        (Finset.univ.filter fun H => R H y) = Fintype.piFinset (fun _ : Fin (2 * n) => Row) := by
      ext H
      simp [R, Row, Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [card_filter_linearForm_zero y j₀ hj₀, ← pow_mul, mul_comm (n - 1) (2 * n)]
  have hNZ_card : NZ.card = q ^ n - 1 := by
    have hNZ_eq : NZ = Finset.univ.erase (0 : Fin n → ZMod q) := by
      ext y
      simp [NZ, Finset.mem_erase]
    rw [hNZ_eq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hnat_bound : (q - 1) * Bad.card ≤ (q ^ n - 1) * q ^ (2 * n * (n - 1)) := by
    calc
      (q - 1) * Bad.card ≤ ∑ y ∈ NZ, (Finset.univ.filter fun H => R H y).card := hdouble
      _ = ∑ _y ∈ NZ, q ^ (2 * n * (n - 1)) := Finset.sum_congr rfl hrow
      _ = NZ.card * q ^ (2 * n * (n - 1)) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (q ^ n - 1) * q ^ (2 * n * (n - 1)) := by rw [hNZ_card]
  have hnat_bound2 : (q - 1) * Bad.card ≤ q ^ n * q ^ (2 * n * (n - 1)) :=
    hnat_bound.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have hqR : (5 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hq1R : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hreal_bound :
      ((q : ℝ) - 1) * (Bad.card : ℝ) ≤ (q : ℝ) ^ n * (q : ℝ) ^ (2 * n * (n - 1)) := by
    have hcast :
        (((q - 1) * Bad.card : ℕ) : ℝ) ≤ ((q ^ n * q ^ (2 * n * (n - 1)) : ℕ) : ℝ) := by
      exact_mod_cast hnat_bound2
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_pow] at hcast
    exact hcast
  have hexp_eq : 2 * n * (n - 1) + 2 * n = 2 * n * n := by
    have hn1 : (n - 1) + 1 = n := by omega
    calc
      2 * n * (n - 1) + 2 * n = 2 * n * ((n - 1) + 1) := by ring
      _ = 2 * n * n := by rw [hn1]
  have hdiv :
      (Bad.card : ℝ) / (q : ℝ) ^ (2 * n * n) ≤ 1 / (((q : ℝ) - 1) * (q : ℝ) ^ n) := by
    have hdenom : 0 < ((q : ℝ) - 1) * (q : ℝ) ^ n := by positivity
    rw [div_le_div_iff₀ (by positivity) hdenom, one_mul]
    calc
      (Bad.card : ℝ) * (((q : ℝ) - 1) * (q : ℝ) ^ n)
          = (((q : ℝ) - 1) * (Bad.card : ℝ)) * (q : ℝ) ^ n := by ring
      _ ≤ ((q : ℝ) ^ n * (q : ℝ) ^ (2 * n * (n - 1))) * (q : ℝ) ^ n := by
          exact mul_le_mul_of_nonneg_right hreal_bound (by positivity)
      _ = (q : ℝ) ^ (2 * n * (n - 1) + 2 * n) := by
          rw [pow_add, show 2 * n = n + n by ring, pow_add]
          ring
      _ = (q : ℝ) ^ (2 * n * n) := by rw [hexp_eq]
  have hq_ge_2 : (2 : ℝ) ≤ q := by linarith
  have hpow_ge : (2 : ℝ) ^ n ≤ (q : ℝ) ^ n := by gcongr
  have hden_ge : 4 * (2 : ℝ) ^ n ≤ ((q : ℝ) - 1) * (q : ℝ) ^ n := by
    have h4 : (4 : ℝ) ≤ (q : ℝ) - 1 := by linarith
    exact mul_le_mul h4 hpow_ge (by positivity) (by linarith)
  have h2pow :
      1 / (4 * (2 : ℝ) ^ n) = (2 : ℝ) ^ (-(n : ℝ) - 2) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_natCast (2 : ℝ) n,
      ← Real.rpow_add (by norm_num), one_div, ← Real.rpow_neg (by norm_num)]
    congr 1
    ring
  have hexp_le : (2 : ℝ) ^ (-(n : ℝ) - 2) ≤ (2 : ℝ) ^ (-(n : ℝ) - 1) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith
  calc
    (Bad.card : ℝ) / (q : ℝ) ^ (2 * n * n)
        ≤ 1 / (((q : ℝ) - 1) * (q : ℝ) ^ n) := hdiv
    _ ≤ 1 / (4 * (2 : ℝ) ^ n) := one_div_le_one_div_of_le (by positivity) hden_ge
    _ = (2 : ℝ) ^ (-(n : ℝ) - 2) := h2pow
    _ ≤ (2 : ℝ) ^ (-(n : ℝ) - 1) := hexp_le

/-! ## Section 3: Proposition 5.3 Single-Attempt Bound -/

private def subsetSumEquiv1 {q B : ℕ} (T : Finset (Fin B)) (j₀ : Fin B) (hj₀ : j₀ ∈ T) :
    (Fin B → ZMod q) ≃ (Fin B → ZMod q) where
  toFun β j := if j = j₀ then ∑ r ∈ T, β r else β j
  invFun γ j := if j = j₀ then γ j₀ - ∑ r ∈ T.erase j₀, γ r else γ j
  left_inv β := by
    ext j
    by_cases hj : j = j₀
    · subst hj
      simp only [↓reduceIte]
      have hsum :
          ∑ r ∈ T.erase j, (if r = j then ∑ s ∈ T, β s else β r) = ∑ r ∈ T.erase j, β r := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrj : r ≠ j := (Finset.mem_erase.1 hr).1
        simp [hrj]
      rw [hsum]
      have hsplit : β j + ∑ r ∈ T.erase j, β r = ∑ r ∈ T, β r :=
        Finset.add_sum_erase T β hj₀
      rw [← hsplit, add_sub_cancel_right]
    · simp [hj]
  right_inv γ := by
    ext j
    by_cases hj : j = j₀
    · subst hj
      simp only [↓reduceIte]
      have hsplit :=
        Finset.add_sum_erase T
          (fun r => if r = j then γ j - ∑ s ∈ T.erase j, γ s else γ r) hj₀
      rw [← hsplit, if_pos rfl]
      have hsum :
          ∑ r ∈ T.erase j, (if r = j then γ j - ∑ s ∈ T.erase j, γ s else γ r) =
            ∑ r ∈ T.erase j, γ r := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrj : r ≠ j := (Finset.mem_erase.1 hr).1
        simp [hrj]
      rw [hsum, sub_add_cancel]
    · simp [hj]

private def subsetSumEquiv2 {q B : ℕ} (T₁ T₂ : Finset (Fin B))
    (j₁ j₂ : Fin B) (hj₁ : j₁ ∈ T₁) (hj₁₂ : j₁ ∉ T₂) (hj₂ : j₂ ∈ T₂) :
    (Fin B → ZMod q) ≃ (Fin B → ZMod q) where
  toFun β j :=
    if j = j₁ then ∑ r ∈ T₁, β r else if j = j₂ then ∑ r ∈ T₂, β r else β j
  invFun γ j :=
    let b₂ := γ j₂ - ∑ r ∈ T₂.erase j₂, γ r
    let b₁ := γ j₁ - ∑ r ∈ T₁.erase j₁, (if r = j₂ then b₂ else γ r)
    if j = j₁ then b₁ else if j = j₂ then b₂ else γ j
  left_inv β := by
    have h12 : j₁ ≠ j₂ := fun h => hj₁₂ (h ▸ hj₂)
    ext j
    set γ : Fin B → ZMod q :=
      fun r => if r = j₁ then ∑ s ∈ T₁, β s else if r = j₂ then ∑ s ∈ T₂, β s else β r
    have hb₂ : γ j₂ - ∑ r ∈ T₂.erase j₂, γ r = β j₂ := by
      have hg₂ : γ j₂ = ∑ r ∈ T₂, β r := by simp [γ, h12.symm]
      have hsum₂ : ∑ r ∈ T₂.erase j₂, γ r = ∑ r ∈ T₂.erase j₂, β r := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr2 : r ≠ j₂ := (Finset.mem_erase.1 hr).1
        have hrT2 : r ∈ T₂ := (Finset.mem_erase.1 hr).2
        have hr1 : r ≠ j₁ := fun h => hj₁₂ (h ▸ hrT2)
        simp [γ, hr1, hr2]
      rw [hg₂, hsum₂, ← Finset.add_sum_erase T₂ β hj₂, add_sub_cancel_right]
    have hb₁ :
        γ j₁ - ∑ r ∈ T₁.erase j₁, (if r = j₂ then γ j₂ - ∑ s ∈ T₂.erase j₂, γ s else γ r) =
          β j₁ := by
      have hg₁ : γ j₁ = ∑ r ∈ T₁, β r := by simp [γ]
      have hsum₁ :
          ∑ r ∈ T₁.erase j₁, (if r = j₂ then γ j₂ - ∑ s ∈ T₂.erase j₂, γ s else γ r) =
            ∑ r ∈ T₁.erase j₁, β r := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr1 : r ≠ j₁ := (Finset.mem_erase.1 hr).1
        by_cases hr2 : r = j₂
        · subst hr2; simp [hb₂]
        · simp [γ, hr1, hr2]
      rw [hg₁, hsum₁, ← Finset.add_sum_erase T₁ β hj₁, add_sub_cancel_right]
    dsimp only
    change (if j = j₁ then γ j₁ - ∑ r ∈ T₁.erase j₁, (if r = j₂ then γ j₂ - ∑ s ∈ T₂.erase j₂, γ s else γ r)
      else if j = j₂ then γ j₂ - ∑ r ∈ T₂.erase j₂, γ r else γ j) = β j
    by_cases h₁ : j = j₁
    · subst h₁; simp only [↓reduceIte]; exact hb₁
    · by_cases h₂ : j = j₂
      · subst h₂; simp only [h₁, ↓reduceIte]; exact hb₂
      · simp [γ, h₁, h₂]
  right_inv γ := by
    have h12 : j₁ ≠ j₂ := fun h => hj₁₂ (h ▸ hj₂)
    ext j
    set b₂ := γ j₂ - ∑ r ∈ T₂.erase j₂, γ r
    set b₁ := γ j₁ - ∑ r ∈ T₁.erase j₁, (if r = j₂ then b₂ else γ r)
    set β : Fin B → ZMod q := fun r => if r = j₁ then b₁ else if r = j₂ then b₂ else γ r
    have hsum₂ : ∑ r ∈ T₂, β r = γ j₂ := by
      rw [← Finset.add_sum_erase T₂ β hj₂]
      have hβ₂ : β j₂ = b₂ := by simp [β, h12.symm]
      have hrest₂ : ∑ r ∈ T₂.erase j₂, β r = ∑ r ∈ T₂.erase j₂, γ r := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr2 : r ≠ j₂ := (Finset.mem_erase.1 hr).1
        have hrT2 : r ∈ T₂ := (Finset.mem_erase.1 hr).2
        have hr1 : r ≠ j₁ := fun h => hj₁₂ (h ▸ hrT2)
        simp [β, hr1, hr2]
      rw [hβ₂, hrest₂, sub_add_cancel]
    have hsum₁ : ∑ r ∈ T₁, β r = γ j₁ := by
      rw [← Finset.add_sum_erase T₁ β hj₁]
      have hβ₁ : β j₁ = b₁ := by simp [β]
      have hrest₁ :
          ∑ r ∈ T₁.erase j₁, β r = ∑ r ∈ T₁.erase j₁, (if r = j₂ then b₂ else γ r) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr1 : r ≠ j₁ := (Finset.mem_erase.1 hr).1
        simp [β, hr1]
      rw [hβ₁, hrest₁, sub_add_cancel]
    dsimp only
    change (if j = j₁ then ∑ r ∈ T₁, β r else if j = j₂ then ∑ r ∈ T₂, β r else β j) = γ j
    by_cases h₁ : j = j₁
    · subst h₁; simp only [↓reduceIte]; exact hsum₁
    · by_cases h₂ : j = j₂
      · subst h₂; simp only [h₁, ↓reduceIte]; exact hsum₂
      · simp [β, h₁, h₂]

private lemma card_filter_subsetSum1 {q B : ℕ} [NeZero q]
    (T : Finset (Fin B)) (hT : T.Nonempty) (a : ZMod q) :
    (Finset.univ.filter fun β : Fin B → ZMod q => (∑ j ∈ T, β j) = a).card = q ^ (B - 1) := by
  obtain ⟨j₀, hj₀⟩ := hT
  let e := subsetSumEquiv1 (q := q) T j₀ hj₀
  have hcard :
      (Finset.univ.filter fun β : Fin B → ZMod q => (∑ j ∈ T, β j) = a).card =
        (Finset.univ.filter fun γ : Fin B → ZMod q => γ j₀ = a).card := by
    refine Finset.card_equiv e fun β => ?_
    simp [e, subsetSumEquiv1]
  rw [hcard]
  have hpi :
      (Finset.univ.filter fun γ : Fin B → ZMod q => γ j₀ = a) =
        (Fintype.piFinset fun _ : Fin B => (Finset.univ : Finset (ZMod q))).filter
          (fun γ => γ j₀ = a) := by
    ext γ
    simp
  rw [hpi, Fintype.card_filter_piFinset_const_eq_of_mem _ _ (Finset.mem_univ a)]
  simp [ZMod.card]

private lemma card_filter_two_eq {q B : ℕ} [NeZero q]
    (j₁ j₂ : Fin B) (hne : j₁ ≠ j₂) (a : ZMod q) :
    (Finset.univ.filter fun γ : Fin B → ZMod q => γ j₁ = a ∧ γ j₂ = a).card = q ^ (B - 2) := by
  let s : Fin B → Finset (ZMod q) := fun j => if j = j₁ ∨ j = j₂ then {a} else Finset.univ
  have hpi :
      (Finset.univ.filter fun γ : Fin B → ZMod q => γ j₁ = a ∧ γ j₂ = a) =
        Fintype.piFinset s := by
    ext γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, s]
    constructor
    · rintro ⟨h1, h2⟩ j
      split_ifs with h
      · rcases h with rfl | rfl <;> simp [h1, h2]
      · exact Finset.mem_univ _
    · intro h
      refine ⟨?_, ?_⟩
      · have h1 := h j₁
        simp only [true_or, ↓reduceIte, Finset.mem_singleton] at h1
        exact h1
      · have h2 := h j₂
        simp only [or_true, ↓reduceIte, Finset.mem_singleton] at h2
        exact h2
  rw [hpi, Fintype.card_piFinset]
  have hprod :
      ∏ j : Fin B, (s j).card = ∏ j : Fin B, (if j = j₁ ∨ j = j₂ then 1 else q) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp only [s]
    split_ifs <;> simp [ZMod.card]
  rw [hprod, Finset.prod_ite]
  have hones : ∏ _j ∈ Finset.univ.filter (fun j : Fin B => j = j₁ ∨ j = j₂), 1 = 1 := by
    simp
  have hcompl :
      Finset.univ.filter (fun j : Fin B => ¬ (j = j₁ ∨ j = j₂)) =
        (Finset.univ.erase j₁).erase j₂ := by
    ext j
    simp [Finset.mem_erase, not_or, and_comm]
  have hcard_compl : ((Finset.univ.erase j₁).erase j₂).card = B - 2 := by
    have hj₂_mem : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hj₂_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  rw [hones, one_mul, hcompl, Finset.prod_const, hcard_compl]

private lemma card_filter_subsetSum2_aux {q B : ℕ} [NeZero q]
    (T₁ T₂ : Finset (Fin B)) (j₁ j₂ : Fin B) (hj₁ : j₁ ∈ T₁) (hj₁₂ : j₁ ∉ T₂) (hj₂ : j₂ ∈ T₂)
    (a : ZMod q) :
    (Finset.univ.filter fun β : Fin B → ZMod q =>
        (∑ j ∈ T₁, β j) = a ∧ (∑ j ∈ T₂, β j) = a).card = q ^ (B - 2) := by
  have hne : j₁ ≠ j₂ := fun h => hj₁₂ (h ▸ hj₂)
  let e := subsetSumEquiv2 (q := q) T₁ T₂ j₁ j₂ hj₁ hj₁₂ hj₂
  have hcard :
      (Finset.univ.filter fun β : Fin B → ZMod q =>
          (∑ j ∈ T₁, β j) = a ∧ (∑ j ∈ T₂, β j) = a).card =
        (Finset.univ.filter fun γ : Fin B → ZMod q => γ j₁ = a ∧ γ j₂ = a).card := by
    refine Finset.card_equiv e fun β => ?_
    simp [e, subsetSumEquiv2, hne.symm]
  rw [hcard, card_filter_two_eq j₁ j₂ hne a]

private lemma card_filter_subsetSum2 {q B : ℕ} [NeZero q]
    (T₁ T₂ : Finset (Fin B)) (hT₁ : T₁.Nonempty) (hT₂ : T₂.Nonempty) (hne : T₁ ≠ T₂)
    (a : ZMod q) :
    (Finset.univ.filter fun β : Fin B → ZMod q =>
        (∑ j ∈ T₁, β j) = a ∧ (∑ j ∈ T₂, β j) = a).card = q ^ (B - 2) := by
  by_cases hsub : ¬ T₁ ⊆ T₂
  · obtain ⟨j₁, hj₁, hj₁₂⟩ := Finset.not_subset.1 hsub
    obtain ⟨j₂, hj₂⟩ := hT₂
    exact card_filter_subsetSum2_aux T₁ T₂ j₁ j₂ hj₁ hj₁₂ hj₂ a
  · push Not at hsub
    have hsub2 : ¬ T₂ ⊆ T₁ := fun h => hne (Finset.Subset.antisymm hsub h)
    obtain ⟨j₂, hj₂, hj₂₁⟩ := Finset.not_subset.1 hsub2
    obtain ⟨j₁, hj₁⟩ := hT₁
    have hcomm :
        (Finset.univ.filter fun β : Fin B → ZMod q =>
            (∑ j ∈ T₁, β j) = a ∧ (∑ j ∈ T₂, β j) = a) =
          Finset.univ.filter fun β : Fin B → ZMod q =>
            (∑ j ∈ T₂, β j) = a ∧ (∑ j ∈ T₁, β j) = a := by
      ext β
      simp [and_comm]
    rw [hcomm]
    exact card_filter_subsetSum2_aux T₂ T₁ j₂ j₁ hj₂ hj₂₁ hj₁ a

private lemma bad_beta_a_bound {q B : ℕ} [NeZero q] (hq : 2 ≤ q) (hB : 2 ≤ B) (a : ZMod q) :
    (Finset.univ.filter fun β : Fin B → ZMod q =>
        ∀ T : Finset (Fin B), (∑ j ∈ T, β j) ≠ a).card * (2 ^ B - 1) ≤ (q - 1) * q ^ B := by
  let 𝓝 : Finset (Finset (Fin B)) := Finset.univ.filter Finset.Nonempty
  let N : ℕ := 𝓝.card
  have hN_eq : N = 2 ^ B - 1 := by
    have h𝓝 : 𝓝 = Finset.univ.erase (∅ : Finset (Fin B)) := by
      ext T
      simp [𝓝, Finset.nonempty_iff_ne_empty, Finset.mem_erase]
    dsimp only [N]
    rw [h𝓝, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  have h2B : 4 ≤ 2 ^ B := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB
  have hN_pos : 0 < N := by omega
  let Y : (Fin B → ZMod q) → ℝ :=
    fun β => ∑ T ∈ 𝓝, if (∑ j ∈ T, β j) = a then (1 : ℝ) else 0
  let μ : ℝ := (N : ℝ) / (q : ℝ)
  have hsum1 : ∑ β : Fin B → ZMod q, Y β = (N : ℝ) * (q : ℝ) ^ (B - 1) := by
    calc
      ∑ β : Fin B → ZMod q, Y β
          = ∑ T ∈ 𝓝, ∑ β : Fin B → ZMod q, (if (∑ j ∈ T, β j) = a then (1 : ℝ) else 0) :=
            Finset.sum_comm
      _ = ∑ T ∈ 𝓝, (q : ℝ) ^ (B - 1) := by
          refine Finset.sum_congr rfl fun T hT => ?_
          have hTne : T.Nonempty := (Finset.mem_filter.1 hT).2
          have hc :
              (∑ β : Fin B → ZMod q, (if (∑ j ∈ T, β j) = a then (1 : ℝ) else 0)) =
                ((Finset.univ.filter fun β : Fin B → ZMod q => (∑ j ∈ T, β j) = a).card : ℝ) := by
            rw [Finset.card_filter]
            push_cast
            rfl
          rw [hc, card_filter_subsetSum1 T hTne a]
          push_cast
          rfl
      _ = (N : ℝ) * (q : ℝ) ^ (B - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsum2 :
      ∑ β : Fin B → ZMod q, (Y β) ^ 2 =
        (N : ℝ) * (q : ℝ) ^ (B - 1) + (N : ℝ) * ((N : ℝ) - 1) * (q : ℝ) ^ (B - 2) := by
    have hsq :
        ∀ β : Fin B → ZMod q,
          (Y β) ^ 2 =
            ∑ T₁ ∈ 𝓝, ∑ T₂ ∈ 𝓝,
              (if (∑ j ∈ T₁, β j) = a ∧ (∑ j ∈ T₂, β j) = a then (1 : ℝ) else 0) := by
      intro β
      dsimp only [Y]
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun T₁ _ => Finset.sum_congr rfl fun T₂ _ => ?_
      by_cases h1 : (∑ j ∈ T₁, β j) = a <;> by_cases h2 : (∑ j ∈ T₂, β j) = a <;>
        simp [h1, h2]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hswap :
        (∑ T₁ ∈ 𝓝, ∑ β : Fin B → ZMod q, ∑ T₂ ∈ 𝓝,
            if (∑ j ∈ T₁, β j) = a ∧ (∑ j ∈ T₂, β j) = a then (1 : ℝ) else 0) =
          ∑ T₁ ∈ 𝓝, ∑ T₂ ∈ 𝓝,
            (if T₁ = T₂ then (q : ℝ) ^ (B - 1) else (q : ℝ) ^ (B - 2)) := by
      refine Finset.sum_congr rfl fun T₁ hT₁ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T₂ hT₂ => ?_
      have hc :
          (∑ β : Fin B → ZMod q,
              (if (∑ j ∈ T₁, β j) = a ∧ (∑ j ∈ T₂, β j) = a then (1 : ℝ) else 0)) =
            ((Finset.univ.filter fun β : Fin B → ZMod q =>
                (∑ j ∈ T₁, β j) = a ∧ (∑ j ∈ T₂, β j) = a).card : ℝ) := by
        rw [Finset.card_filter]
        push_cast
        rfl
      rw [hc]
      by_cases heq : T₁ = T₂
      · subst heq
        have hTne : T₁.Nonempty := (Finset.mem_filter.1 hT₁).2
        have hflt :
            (Finset.univ.filter fun β : Fin B → ZMod q =>
                (∑ j ∈ T₁, β j) = a ∧ (∑ j ∈ T₁, β j) = a) =
              Finset.univ.filter fun β : Fin B → ZMod q => (∑ j ∈ T₁, β j) = a := by
          ext β; simp
        rw [if_pos rfl, hflt, card_filter_subsetSum1 T₁ hTne a]
        push_cast; rfl
      · have hT₁ne : T₁.Nonempty := (Finset.mem_filter.1 hT₁).2
        have hT₂ne : T₂.Nonempty := (Finset.mem_filter.1 hT₂).2
        rw [if_neg heq, card_filter_subsetSum2 T₁ T₂ hT₁ne hT₂ne heq a]
        push_cast; rfl
    rw [hswap]
    have hinner :
        ∀ T₁ ∈ 𝓝,
          (∑ T₂ ∈ 𝓝, (if T₁ = T₂ then (q : ℝ) ^ (B - 1) else (q : ℝ) ^ (B - 2))) =
            (q : ℝ) ^ (B - 1) + ((N : ℝ) - 1) * (q : ℝ) ^ (B - 2) := by
      intro T₁ hT₁
      have hrewrite :
          ∀ T₂ ∈ 𝓝,
            (if T₁ = T₂ then (q : ℝ) ^ (B - 1) else (q : ℝ) ^ (B - 2)) =
              (q : ℝ) ^ (B - 2) +
                (if T₂ = T₁ then (q : ℝ) ^ (B - 1) - (q : ℝ) ^ (B - 2) else 0) := by
        intro T₂ _
        by_cases h : T₁ = T₂
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [Finset.sum_congr rfl hrewrite, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_ite_eq', if_pos hT₁]
      change (N : ℝ) * (q : ℝ) ^ (B - 2) + ((q : ℝ) ^ (B - 1) - (q : ℝ) ^ (B - 2)) = _
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    change (N : ℝ) * ((q : ℝ) ^ (B - 1) + ((N : ℝ) - 1) * (q : ℝ) ^ (B - 2)) = _
    ring
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (q : ℝ) ≠ 0 := by linarith
  have hcard_univ : Fintype.card (Fin B → ZMod q) = q ^ B := by
    simp [ZMod.card]
  have hB1 : (q : ℝ) ^ (B - 1) = (q : ℝ) * (q : ℝ) ^ (B - 2) := by
    have h : B - 1 = (B - 2) + 1 := by omega
    conv_lhs => rw [h, pow_succ']
  have hB0 : (q : ℝ) ^ B = (q : ℝ) ^ 2 * (q : ℝ) ^ (B - 2) := by
    have h : B = (B - 2) + 2 := by omega
    conv_lhs => rw [h, pow_add, mul_comm]
  have hvar :
      ∑ β : Fin B → ZMod q, (Y β - μ) ^ 2 =
        (q : ℝ) ^ (B - 2) * (N : ℝ) * ((q : ℝ) - 1) := by
    have hexpand :
        ∀ β : Fin B → ZMod q, (Y β - μ) ^ 2 = (Y β) ^ 2 + (-(2 * μ) * Y β + μ ^ 2) := by
      intro β; ring
    simp_rw [hexpand]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, hcard_univ, nsmul_eq_mul, hsum1, hsum2]
    push_cast
    rw [hB1, hB0]
    dsimp only [μ]
    field_simp [hq0]
    ring
  let Bad_a : Finset (Fin B → ZMod q) :=
    Finset.univ.filter fun β => ∀ T : Finset (Fin B), (∑ j ∈ T, β j) ≠ a
  have hBad_val : ∀ β ∈ Bad_a, (Y β - μ) ^ 2 = μ ^ 2 := by
    intro β hβ
    have hβ' : ∀ T : Finset (Fin B), (∑ j ∈ T, β j) ≠ a := (Finset.mem_filter.1 hβ).2
    have hY0 : Y β = 0 := by
      dsimp only [Y]
      refine Finset.sum_eq_zero fun T _ => ?_
      simp [hβ' T]
    rw [hY0, zero_sub, neg_sq]
  have hcheb :
      (Bad_a.card : ℝ) * μ ^ 2 ≤ (q : ℝ) ^ (B - 2) * (N : ℝ) * ((q : ℝ) - 1) := by
    calc
      (Bad_a.card : ℝ) * μ ^ 2
          = ∑ _β ∈ Bad_a, μ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ β ∈ Bad_a, (Y β - μ) ^ 2 := (Finset.sum_congr rfl hBad_val).symm
      _ ≤ ∑ β : Fin B → ZMod q, (Y β - μ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
      _ = (q : ℝ) ^ (B - 2) * (N : ℝ) * ((q : ℝ) - 1) := hvar
  have hN_posR : (0 : ℝ) < N := by exact_mod_cast hN_pos
  have hq_posR : (0 : ℝ) < q := by linarith
  have hreal_final :
      (Bad_a.card : ℝ) * (N : ℝ) ≤ ((q : ℝ) - 1) * (q : ℝ) ^ B := by
    have h1 : (Bad_a.card : ℝ) * (N : ℝ) ^ 2 / (q : ℝ) ^ 2 ≤ (q : ℝ) ^ (B - 2) * (N : ℝ) * ((q : ℝ) - 1) := by
      simpa [μ, div_pow, mul_div_assoc] using hcheb
    have h2 : (Bad_a.card : ℝ) * (N : ℝ) ^ 2 ≤ (q : ℝ) ^ B * (N : ℝ) * ((q : ℝ) - 1) := by
      have h2' := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 2)
      rw [div_mul_cancel₀ _ (by positivity)] at h2'
      calc
        (Bad_a.card : ℝ) * (N : ℝ) ^ 2
            ≤ (q : ℝ) ^ (B - 2) * (N : ℝ) * ((q : ℝ) - 1) * (q : ℝ) ^ 2 := h2'
        _ = ((q : ℝ) ^ 2 * (q : ℝ) ^ (B - 2)) * (N : ℝ) * ((q : ℝ) - 1) := by ring
        _ = (q : ℝ) ^ B * (N : ℝ) * ((q : ℝ) - 1) := by rw [hB0]
    have h3 : (Bad_a.card : ℝ) * (N : ℝ) * (N : ℝ) ≤ (((q : ℝ) - 1) * (q : ℝ) ^ B) * (N : ℝ) := by
      linarith [h2]
    exact le_of_mul_le_mul_right h3 hN_posR
  have hcast :
      ((Bad_a.card * N : ℕ) : ℝ) ≤ (((q - 1) * q ^ B : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_pow]
    exact hreal_final
  have hnat : Bad_a.card * N ≤ (q - 1) * q ^ B := by exact_mod_cast hcast
  rwa [← hN_eq]

private lemma bad_beta_bound {q B : ℕ} [Fact q.Prime] (hq : 5 ≤ q) (hB : 4 * q ^ 2 < 2 ^ B) :
    4 * (Finset.univ.filter fun β : Fin B → ZMod q =>
        ¬ ∀ a : ZMod q, ∃ T : Finset (Fin B), (∑ j ∈ T, β j) = a).card ≤ q ^ B := by
  have : NeZero q := ⟨by omega⟩
  have hB2 : 2 ≤ B := by
    by_contra h
    have : B ≤ 1 := by omega
    have : 2 ^ B ≤ 2 := Nat.pow_le_pow_right (by norm_num) this
    nlinarith
  let Badβ : Finset (Fin B → ZMod q) :=
    Finset.univ.filter fun β => ¬ ∀ a : ZMod q, ∃ T : Finset (Fin B), (∑ j ∈ T, β j) = a
  let NZq : Finset (ZMod q) := Finset.univ.filter fun a => a ≠ 0
  have hsub :
      Badβ ⊆
        NZq.biUnion (fun a => Finset.univ.filter fun β => ∀ T : Finset (Fin B), (∑ j ∈ T, β j) ≠ a) := by
    intro β hβ
    simp only [Badβ, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_exists] at hβ
    obtain ⟨a, ha⟩ := hβ
    have ha0 : a ≠ 0 := by
      intro h0
      subst h0
      exact ha ∅ Finset.sum_empty
    exact Finset.mem_biUnion.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha0⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩
  have hcard_sum :
      Badβ.card ≤
        ∑ a ∈ NZq, (Finset.univ.filter fun β : Fin B → ZMod q =>
          ∀ T : Finset (Fin B), (∑ j ∈ T, β j) ≠ a).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hNZq_card : NZq.card = q - 1 := by
    have hNZq : NZq = Finset.univ.erase (0 : ZMod q) := by
      ext a
      simp [NZq, Finset.mem_erase]
    rw [hNZq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hmul : Badβ.card * (2 ^ B - 1) ≤ (q - 1) ^ 2 * q ^ B := by
    calc
      Badβ.card * (2 ^ B - 1)
          ≤ (∑ a ∈ NZq, (Finset.univ.filter fun β : Fin B → ZMod q =>
              ∀ T : Finset (Fin B), (∑ j ∈ T, β j) ≠ a).card) * (2 ^ B - 1) :=
            Nat.mul_le_mul_right _ hcard_sum
      _ = ∑ a ∈ NZq, (Finset.univ.filter fun β : Fin B → ZMod q =>
              ∀ T : Finset (Fin B), (∑ j ∈ T, β j) ≠ a).card * (2 ^ B - 1) := by
            rw [Finset.sum_mul]
      _ ≤ ∑ _a ∈ NZq, (q - 1) * q ^ B :=
            Finset.sum_le_sum fun a _ => bad_beta_a_bound (by omega) hB2 a
      _ = NZq.card * ((q - 1) * q ^ B) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (q - 1) ^ 2 * q ^ B := by rw [hNZq_card, sq]; ring
  have h4q : 4 * (q - 1) ^ 2 ≤ 2 ^ B - 1 := by
    have hq_sub : (q - 1) ^ 2 < q ^ 2 := by
      have : q - 1 < q := by omega
      exact Nat.pow_lt_pow_left this (by norm_num)
    have h4lt : 4 * (q - 1) ^ 2 < 2 ^ B := by omega
    omega
  have h1 : 4 * Badβ.card * (2 ^ B - 1) ≤ (2 ^ B - 1) * q ^ B := by
    calc
      4 * Badβ.card * (2 ^ B - 1) = 4 * (Badβ.card * (2 ^ B - 1)) := by ring
      _ ≤ 4 * ((q - 1) ^ 2 * q ^ B) := Nat.mul_le_mul_left 4 hmul
      _ = (4 * (q - 1) ^ 2) * q ^ B := by ring
      _ ≤ (2 ^ B - 1) * q ^ B := Nat.mul_le_mul_right _ h4q
  have hpos : 0 < 2 ^ B - 1 := by
    have : 4 ≤ 2 ^ B := by
      calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB2
    omega
  rw [mul_comm (2 ^ B - 1) (q ^ B)] at h1
  exact Nat.le_of_mul_le_mul_right h1 hpos

open Classical in
theorem prop53_fail_bound (q : ℕ) [Fact q.Prime] (hq : 5 ≤ q) (d' m_blk : ℕ)
    (α_fn : (Fin m_blk → Fin d' → ZMod q) → Fin m_blk → ZMod q)
    (hα_ne : ∀ w, ∃ i : Fin m_blk, α_fn w i ≠ 0) :
    let B := 2 * q.size + 2
    ((Finset.univ.filter fun X : Fin B → Fin m_blk → (Fin d' → ZMod q) × ZMod q =>
        ¬ ∀ a : ZMod q, ∃ T : Finset (Fin B),
            (∑ j ∈ T, ∑ i : Fin m_blk, α_fn (fun r => (X j r).1) i * (X j i).2) = a).card : ℝ) /
      ((q : ℝ) ^ (d' + 1)) ^ (B * m_blk) ≤ (1 : ℝ) / 4 := by
  intro B
  have : NeZero q := ⟨by omega⟩
  have hm_pos : 1 ≤ m_blk := by
    obtain ⟨i, _⟩ := hα_ne (fun _ => 0)
    exact Fin.pos i
  have hB_lt : 4 * q ^ 2 < 2 ^ B := by
    have hqsize : q < 2 ^ q.size := Nat.lt_size_self q
    have hqsq : q ^ 2 < (2 ^ q.size) ^ 2 := Nat.pow_lt_pow_left hqsize (by norm_num)
    have hpow : 4 * (2 ^ q.size) ^ 2 = 2 ^ B := by
      dsimp only [B]
      rw [← pow_mul, mul_comm q.size 2, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add,
        add_comm 2 (2 * q.size)]
    omega
  let W_type := Fin B → Fin m_blk → Fin d' → ZMod q
  let Λ_type := Fin B → Fin m_blk → ZMod q
  let eX :
      (Fin B → Fin m_blk → (Fin d' → ZMod q) × ZMod q) ≃ W_type × Λ_type :=
    { toFun := fun X => (fun j r => (X j r).1, fun j r => (X j r).2)
      invFun := fun p j r => (p.1 j r, p.2 j r)
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let BadW (W : W_type) : Finset Λ_type :=
    Finset.univ.filter fun Λ =>
      ¬ ∀ a : ZMod q, ∃ T : Finset (Fin B),
          (∑ j ∈ T, ∑ i : Fin m_blk, α_fn (W j) i * Λ j i) = a
  have hbad_sum :
      (Finset.univ.filter fun X : Fin B → Fin m_blk → (Fin d' → ZMod q) × ZMod q =>
          ¬ ∀ a : ZMod q, ∃ T : Finset (Fin B),
              (∑ j ∈ T, ∑ i : Fin m_blk, α_fn (fun r => (X j r).1) i * (X j i).2) = a).card =
        ∑ W : W_type, (BadW W).card := by
    have hcard1 :
        (Finset.univ.filter fun X : Fin B → Fin m_blk → (Fin d' → ZMod q) × ZMod q =>
            ¬ ∀ a : ZMod q, ∃ T : Finset (Fin B),
                (∑ j ∈ T, ∑ i : Fin m_blk, α_fn (fun r => (X j r).1) i * (X j i).2) = a).card =
          (Finset.univ.filter fun p : W_type × Λ_type => p.2 ∈ BadW p.1).card := by
      refine Finset.card_equiv eX fun X => ?_
      simp [BadW, eX]
    rw [hcard1, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun W _ => ?_
    dsimp only
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hbadW_bound : ∀ W : W_type, 4 * (BadW W).card ≤ q ^ (B * m_blk) := by
    intro W
    let i₀ : Fin B → Fin m_blk := fun j => Classical.choose (hα_ne (W j))
    have hi₀ : ∀ j : Fin B, α_fn (W j) (i₀ j) ≠ 0 :=
      fun j => Classical.choose_spec (hα_ne (W j))
    let ψ : Λ_type ≃ Λ_type :=
      { toFun := fun Λ j => linearFormEquiv (α_fn (W j)) (i₀ j) (hi₀ j) (Λ j)
        invFun := fun Λ' j => (linearFormEquiv (α_fn (W j)) (i₀ j) (hi₀ j)).symm (Λ' j)
        left_inv := fun Λ => by
          ext j i
          exact congrFun ((linearFormEquiv (α_fn (W j)) (i₀ j) (hi₀ j)).left_inv (Λ j)) i
        right_inv := fun Λ' => by
          ext j i
          exact congrFun ((linearFormEquiv (α_fn (W j)) (i₀ j) (hi₀ j)).right_inv (Λ' j)) i }
    let R_type := (j : Fin B) → {i : Fin m_blk // i ≠ i₀ j} → ZMod q
    let splitEquiv : Λ_type ≃ (Fin B → ZMod q) × R_type :=
      { toFun := fun Λ' => (fun j => Λ' j (i₀ j), fun j i => Λ' j i.1)
        invFun := fun p j i => if h : i = i₀ j then p.1 j else p.2 j ⟨i, h⟩
        left_inv := fun Λ' => by
          ext j i
          by_cases h : i = i₀ j
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨β, rest⟩ => by
          ext j
          · simp
          · next j i =>
            dsimp only
            rw [dif_neg i.2] }
    let eΛ : Λ_type ≃ (Fin B → ZMod q) × R_type := ψ.trans splitEquiv
    have heΛ :
        ∀ (Λ : Λ_type) (j : Fin B),
          (eΛ Λ).1 j = ∑ i : Fin m_blk, α_fn (W j) i * Λ j i := fun Λ j => by
      simp [eΛ, ψ, splitEquiv, linearFormEquiv]
    let Badβ : Finset (Fin B → ZMod q) :=
      Finset.univ.filter fun β => ¬ ∀ a : ZMod q, ∃ T : Finset (Fin B), (∑ j ∈ T, β j) = a
    have hBadW_eq :
        (BadW W).card = Badβ.card * Fintype.card R_type := by
      have h1 :
          (BadW W).card =
            (Finset.univ.filter fun p : (Fin B → ZMod q) × R_type => p.1 ∈ Badβ).card := by
        refine Finset.card_equiv eΛ fun Λ => ?_
        simp only [BadW, Finset.mem_filter, Finset.mem_univ, true_and, Badβ, heΛ]
      rw [h1]
      have hprod :
          (Finset.univ.filter fun p : (Fin B → ZMod q) × R_type => p.1 ∈ Badβ) =
            Badβ ×ˢ (Finset.univ : Finset R_type) := by
        ext ⟨β, rest⟩
        simp
      rw [hprod, Finset.card_product, Finset.card_univ]
    have hR_card : Fintype.card R_type = q ^ (B * (m_blk - 1)) := by
      dsimp only [R_type]
      rw [Fintype.card_pi]
      have hterm :
          ∀ j : Fin B, Fintype.card ({i : Fin m_blk // i ≠ i₀ j} → ZMod q) = q ^ (m_blk - 1) := by
        intro j
        rw [Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
          Fintype.card_fin]
      simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
        mul_comm (m_blk - 1) B]
    have hβ_bd := bad_beta_bound (q := q) (B := B) hq hB_lt
    have hexp : B + B * (m_blk - 1) = B * m_blk := by
      have : m_blk = 1 + (m_blk - 1) := by omega
      conv_rhs => rw [this, mul_add, mul_one]
    calc
      4 * (BadW W).card = (4 * Badβ.card) * q ^ (B * (m_blk - 1)) := by
          rw [hBadW_eq, hR_card]; ring
      _ ≤ q ^ B * q ^ (B * (m_blk - 1)) := Nat.mul_le_mul_right _ hβ_bd
      _ = q ^ (B * m_blk) := by rw [← pow_add, hexp]
  have hW_card : Fintype.card W_type = q ^ (B * m_blk * d') := by
    dsimp only [W_type]
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]
    congr 1
    ring
  have hnat_total :
      4 * (Finset.univ.filter fun X : Fin B → Fin m_blk → (Fin d' → ZMod q) × ZMod q =>
          ¬ ∀ a : ZMod q, ∃ T : Finset (Fin B),
              (∑ j ∈ T, ∑ i : Fin m_blk, α_fn (fun r => (X j r).1) i * (X j i).2) = a).card ≤
        (q ^ (d' + 1)) ^ (B * m_blk) := by
    calc
      4 * (Finset.univ.filter fun X : Fin B → Fin m_blk → (Fin d' → ZMod q) × ZMod q =>
          ¬ ∀ a : ZMod q, ∃ T : Finset (Fin B),
              (∑ j ∈ T, ∑ i : Fin m_blk, α_fn (fun r => (X j r).1) i * (X j i).2) = a).card
          = ∑ W : W_type, 4 * (BadW W).card := by rw [hbad_sum, Finset.mul_sum]
      _ ≤ ∑ _W : W_type, q ^ (B * m_blk) := Finset.sum_le_sum fun W _ => hbadW_bound W
      _ = Fintype.card W_type * q ^ (B * m_blk) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = q ^ (B * m_blk * d') * q ^ (B * m_blk) := by rw [hW_card]
      _ = (q ^ (d' + 1)) ^ (B * m_blk) := by
          rw [← pow_add, ← pow_mul]
          congr 1
          ring
  have hcast :
      (4 : ℝ) *
          ((Finset.univ.filter fun X : Fin B → Fin m_blk → (Fin d' → ZMod q) × ZMod q =>
              ¬ ∀ a : ZMod q, ∃ T : Finset (Fin B),
                  (∑ j ∈ T, ∑ i : Fin m_blk, α_fn (fun r => (X j r).1) i * (X j i).2) = a).card : ℝ) ≤
        ((q : ℝ) ^ (d' + 1)) ^ (B * m_blk) := by
    exact_mod_cast hnat_total
  have hpos : (0 : ℝ) < ((q : ℝ) ^ (d' + 1)) ^ (B * m_blk) := by
    have : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    positivity
  rw [div_le_div_iff₀ hpos (by norm_num)]
  linarith

/-! ## Section 4: Martingale Bound -/

open Classical in
def remAfter {S : Type*} {T : ℕ} (ok : Fin T → ℕ → S → Prop) [∀ j d, DecidablePred (ok j d)]
    (n : ℕ) (xs : Fin T → S) : ℕ → ℕ
  | 0 => n
  | j + 1 =>
      if h : j < T then
        let d := remAfter ok n xs j
        if d = 0 then 0 else if ok ⟨j, h⟩ d (xs ⟨j, h⟩) then d - 1 else d
      else remAfter ok n xs j

private def stepState {S : Type*} (ok1 : ℕ → S → Prop) [∀ d, DecidablePred (ok1 d)]
    (s : S) (st : ℕ × ℕ) : ℕ × ℕ :=
  if st.1 = 0 then (0, st.2 + 1)
  else if ok1 st.1 s then (st.1 - 1, st.2)
  else (st.1, st.2)

private def runState {S : Type*} :
    ∀ (r : ℕ) (ok : Fin r → ℕ → S → Prop) [∀ j d, DecidablePred (ok j d)],
      ℕ × ℕ → (Fin r → S) → ℕ × ℕ
  | 0, _, _, st₀, _ => st₀
  | r + 1, ok, _, st₀, xs =>
      runState r (fun j => ok j.succ) (stepState (ok 0) (xs 0) st₀) (Fin.tail xs)

private lemma remAfter_succ_eq_tail {S : Type*} {r : ℕ}
    (ok : Fin (r + 1) → ℕ → S → Prop) [∀ j d, DecidablePred (ok j d)]
    (d₀ : ℕ) (xs : Fin (r + 1) → S) :
    ∀ k ≤ r,
      remAfter (fun j => ok j.succ)
          (if d₀ = 0 then 0 else if ok 0 d₀ (xs 0) then d₀ - 1 else d₀)
          (Fin.tail xs) k =
        remAfter ok d₀ xs (k + 1) := by
  intro k hk
  induction k with
  | zero =>
    dsimp only [remAfter]
    rw [dif_pos (Nat.zero_lt_succ r)]
    have hz : (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) = 0 := rfl
    simp only [hz]
  | succ k ih =>
    have hk_lt : k < r := by omega
    have hk1_lt : k + 1 < r + 1 := by omega
    have ih' := ih (by omega)
    dsimp only [remAfter]
    rw [dif_pos hk_lt, dif_pos hk1_lt, ih']
    rfl

private lemma runState_fst_eq_remAfter {S : Type*} :
    ∀ (r : ℕ) (ok : Fin r → ℕ → S → Prop) [∀ j d, DecidablePred (ok j d)]
      (d₀ e₀ : ℕ) (xs : Fin r → S),
      (runState r ok (d₀, e₀) xs).1 = remAfter ok d₀ xs r
  | 0, ok, _, d₀, _e₀, _xs => by simp [runState, remAfter]
  | r + 1, ok, _, d₀, e₀, xs => by
    dsimp only [runState]
    rw [runState_fst_eq_remAfter r (fun j => ok j.succ)]
    have hstep :
        (stepState (ok 0) (xs 0) (d₀, e₀)).1 =
          if d₀ = 0 then 0 else if ok 0 d₀ (xs 0) then d₀ - 1 else d₀ := by
      dsimp only [stepState]
      split_ifs <;> rfl
    rw [hstep]
    exact remAfter_succ_eq_tail ok d₀ xs r (le_refl r)

private lemma runState_inv {S : Type*} :
    ∀ (r : ℕ) (ok : Fin r → ℕ → S → Prop) [∀ j d, DecidablePred (ok j d)]
      (st₀ : ℕ × ℕ), (st₀.1 ≠ 0 → st₀.2 = 0) → ∀ (xs : Fin r → S),
      (runState r ok st₀ xs).1 ≠ 0 → (runState r ok st₀ xs).2 = 0
  | 0, _, _, _st₀, hinv, _ => hinv
  | r + 1, ok, _, st₀, hinv, xs => by
    apply runState_inv r (fun j => ok j.succ) (stepState (ok 0) (xs 0) st₀)
    dsimp only [stepState]
    split_ifs with h0 hok
    · simp
    · intro _; exact hinv h0
    · intro _; exact hinv h0

private noncomputable def stateVal (st : ℕ × ℕ) : ℝ :=
  (2 : ℝ) ^ ((st.1 : ℤ) - (st.2 : ℤ))

private lemma stateVal_nonneg (st : ℕ × ℕ) : 0 ≤ stateVal st := by
  unfold stateVal
  positivity

private lemma stateVal_pos_ge_two {st : ℕ × ℕ} (hd : st.1 ≠ 0) (he : st.2 = 0) :
    (2 : ℝ) ≤ stateVal st := by
  unfold stateVal
  rw [he, Nat.cast_zero, sub_zero]
  have hd1 : (1 : ℤ) ≤ (st.1 : ℤ) := by omega
  calc
    (2 : ℝ) = (2 : ℝ) ^ (1 : ℤ) := by simp
    _ ≤ (2 : ℝ) ^ (st.1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hd1

private lemma stateVal_step_zero {S : Type*} (ok1 : ℕ → S → Prop) [∀ d, DecidablePred (ok1 d)]
    (s : S) (e : ℕ) :
    stateVal (stepState ok1 s (0, e)) = (1 / 2 : ℝ) * stateVal (0, e) := by
  dsimp only [stepState, stateVal]
  rw [if_pos rfl]
  simp only [Nat.cast_zero, zero_sub, Nat.cast_add, Nat.cast_one]
  rw [show -((e : ℤ) + 1) = -(e : ℤ) + (-1 : ℤ) by ring, zpow_add₀ (by norm_num)]
  norm_num [mul_comm]

private lemma stateVal_step_pos {S : Type*} (ok1 : ℕ → S → Prop) [∀ d, DecidablePred (ok1 d)]
    (s : S) {d : ℕ} (hd : 1 ≤ d) (e : ℕ) :
    stateVal (stepState ok1 s (d, e)) =
      (1 / 2 : ℝ) * stateVal (d, e) +
        (if ¬ ok1 d s then (1 / 2 : ℝ) * stateVal (d, e) else 0) := by
  dsimp only [stepState]
  have hd0 : d ≠ 0 := by omega
  rw [if_neg hd0]
  by_cases hok : ok1 d s
  · rw [if_pos hok, if_neg (not_not.2 hok), add_zero]
    dsimp only [stateVal]
    have hsub : ((d - 1 : ℕ) : ℤ) - (e : ℤ) = ((d : ℤ) - (e : ℤ)) + (-1 : ℤ) := by omega
    rw [hsub, zpow_add₀ (by norm_num)]
    norm_num [mul_comm]
  · rw [if_neg hok, if_pos hok]
    ring

private lemma runState_sum_bound {S : Type*} [Fintype S] (n : ℕ) :
    ∀ (r : ℕ) (ok : Fin r → ℕ → S → Prop) [∀ j d, DecidablePred (ok j d)],
      (∀ (j : Fin r) (d : ℕ), 1 ≤ d → d ≤ n →
        ((Finset.univ.filter fun s : S => ¬ ok j d s).card : ℝ) ≤
          (1 / 4 : ℝ) * (Fintype.card S : ℝ)) →
      ∀ (st₀ : ℕ × ℕ), st₀.1 ≤ n →
      (∑ xs : Fin r → S, stateVal (runState r ok st₀ xs)) ≤
        ((5 / 8 : ℝ) * (Fintype.card S : ℝ)) ^ r * stateVal st₀
  | 0, _, _, _, st₀, _ => by simp [runState]
  | r + 1, ok, _, hok, st₀, hd₀ => by
    have hsplit :
        (∑ xs : Fin (r + 1) → S, stateVal (runState (r + 1) ok st₀ xs)) =
          ∑ s : S, ∑ xs' : Fin r → S,
            stateVal (runState r (fun j => ok j.succ) (stepState (ok 0) s st₀) xs') := by
      have heq :=
        Equiv.sum_comp (Fin.consEquiv fun _ : Fin (r + 1) => S)
          (fun xs => stateVal (runState (r + 1) ok st₀ xs))
      rw [← heq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun xs' _ => ?_
      have h0 : ((Fin.consEquiv fun _ : Fin (r + 1) => S) (s, xs')) 0 = s := rfl
      have ht : Fin.tail ((Fin.consEquiv fun _ : Fin (r + 1) => S) (s, xs')) = xs' := rfl
      dsimp only [runState]
      rw [h0, ht]
    rw [hsplit]
    have hih :
        ∀ s : S,
          (∑ xs' : Fin r → S,
              stateVal (runState r (fun j => ok j.succ) (stepState (ok 0) s st₀) xs')) ≤
            ((5 / 8 : ℝ) * (Fintype.card S : ℝ)) ^ r * stateVal (stepState (ok 0) s st₀) := by
      intro s
      have hd1 : (stepState (ok 0) s st₀).1 ≤ n := by
        dsimp only [stepState]
        split_ifs <;> omega
      exact runState_sum_bound n r (fun j => ok j.succ)
        (fun j d h1 h2 => hok j.succ d h1 h2) (stepState (ok 0) s st₀) hd1
    have hstep1 :
        (∑ s : S, ∑ xs' : Fin r → S,
            stateVal (runState r (fun j => ok j.succ) (stepState (ok 0) s st₀) xs')) ≤
          ((5 / 8 : ℝ) * (Fintype.card S : ℝ)) ^ r *
            ∑ s : S, stateVal (stepState (ok 0) s st₀) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun s _ => hih s
    have hstep2 :
        (∑ s : S, stateVal (stepState (ok 0) s st₀)) ≤
          (5 / 8 : ℝ) * (Fintype.card S : ℝ) * stateVal st₀ := by
      rcases st₀ with ⟨d₀, e₀⟩
      by_cases hd : d₀ = 0
      · subst hd
        have hsum :
            (∑ s : S, stateVal (stepState (ok 0) s (0, e₀))) =
              (Fintype.card S : ℝ) * ((1 / 2 : ℝ) * stateVal (0, e₀)) := by
          simp_rw [stateVal_step_zero]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [hsum]
        have hnn : 0 ≤ (Fintype.card S : ℝ) * stateVal (0, e₀) :=
          mul_nonneg (Nat.cast_nonneg _) (stateVal_nonneg _)
        nlinarith
      · have hd1 : 1 ≤ d₀ := by omega
        have hsum :
            (∑ s : S, stateVal (stepState (ok 0) s (d₀, e₀))) =
              (Fintype.card S : ℝ) * ((1 / 2 : ℝ) * stateVal (d₀, e₀)) +
                ((Finset.univ.filter fun s : S => ¬ ok 0 d₀ s).card : ℝ) *
                  ((1 / 2 : ℝ) * stateVal (d₀, e₀)) := by
          simp_rw [stateVal_step_pos (ok 0) _ hd1 e₀]
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
        rw [hsum]
        have hbad := hok 0 d₀ hd1 hd₀
        have hv : 0 ≤ (1 / 2 : ℝ) * stateVal (d₀, e₀) :=
          mul_nonneg (by norm_num) (stateVal_nonneg _)
        have hmul :
            ((Finset.univ.filter fun s : S => ¬ ok 0 d₀ s).card : ℝ) *
                ((1 / 2 : ℝ) * stateVal (d₀, e₀)) ≤
              ((1 / 4 : ℝ) * (Fintype.card S : ℝ)) * ((1 / 2 : ℝ) * stateVal (d₀, e₀)) :=
          mul_le_mul_of_nonneg_right hbad hv
        linarith
    have hpow_nn : 0 ≤ ((5 / 8 : ℝ) * (Fintype.card S : ℝ)) ^ r := by positivity
    calc
      (∑ s : S, ∑ xs' : Fin r → S,
          stateVal (runState r (fun j => ok j.succ) (stepState (ok 0) s st₀) xs'))
          ≤ ((5 / 8 : ℝ) * (Fintype.card S : ℝ)) ^ r *
              ∑ s : S, stateVal (stepState (ok 0) s st₀) := hstep1
      _ ≤ ((5 / 8 : ℝ) * (Fintype.card S : ℝ)) ^ r *
            ((5 / 8 : ℝ) * (Fintype.card S : ℝ) * stateVal st₀) :=
          mul_le_mul_of_nonneg_left hstep2 hpow_nn
      _ = ((5 / 8 : ℝ) * (Fintype.card S : ℝ)) ^ (r + 1) * stateVal st₀ := by
          rw [pow_succ]; ring

open Classical in
theorem martingale_fail_bound {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (n : ℕ) (hn : 1 ≤ n) (ok : Fin (4 * n + 2) → ℕ → S → Prop) [∀ j d, DecidablePred (ok j d)]
    (hok : ∀ (j : Fin (4 * n + 2)) (d : ℕ), 1 ≤ d → d ≤ n →
      ((Finset.univ.filter fun s : S => ¬ ok j d s).card : ℝ) / (Fintype.card S : ℝ) ≤ (1 : ℝ) / 4) :
    ((Finset.univ.filter fun xs : Fin (4 * n + 2) → S => remAfter ok n xs (4 * n + 2) ≠ 0).card : ℝ) /
      (Fintype.card S : ℝ) ^ (4 * n + 2) ≤ (2 : ℝ) ^ (-(n : ℝ) - 1) := by
  have _ := hn
  have hS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := S)
  have hok' :
      ∀ (j : Fin (4 * n + 2)) (d : ℕ), 1 ≤ d → d ≤ n →
        ((Finset.univ.filter fun s : S => ¬ ok j d s).card : ℝ) ≤
          (1 / 4 : ℝ) * (Fintype.card S : ℝ) := by
    intro j d hd1 hdn
    exact (div_le_iff₀ hS_pos).1 (hok j d hd1 hdn)
  have hsum := runState_sum_bound (S := S) n (4 * n + 2) ok hok' (n, 0) (le_refl n)
  let Bad : Finset (Fin (4 * n + 2) → S) :=
    Finset.univ.filter fun xs => remAfter ok n xs (4 * n + 2) ≠ 0
  have hBad_val : ∀ xs ∈ Bad, (2 : ℝ) ≤ stateVal (runState (4 * n + 2) ok (n, 0) xs) := by
    intro xs hxs
    have hrem : remAfter ok n xs (4 * n + 2) ≠ 0 := (Finset.mem_filter.1 hxs).2
    have hfst : (runState (4 * n + 2) ok (n, 0) xs).1 ≠ 0 := by
      rwa [runState_fst_eq_remAfter]
    have hsnd : (runState (4 * n + 2) ok (n, 0) xs).2 = 0 :=
      runState_inv (4 * n + 2) ok (n, 0) (fun _ => rfl) xs hfst
    exact stateVal_pos_ge_two hfst hsnd
  have hBad_le :
      (Bad.card : ℝ) * (2 : ℝ) ≤
        ((5 / 8 : ℝ) * (Fintype.card S : ℝ)) ^ (4 * n + 2) * stateVal (n, 0) := by
    calc
      (Bad.card : ℝ) * (2 : ℝ) = ∑ _xs ∈ Bad, (2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ xs ∈ Bad, stateVal (runState (4 * n + 2) ok (n, 0) xs) := Finset.sum_le_sum hBad_val
      _ ≤ ∑ xs : Fin (4 * n + 2) → S, stateVal (runState (4 * n + 2) ok (n, 0) xs) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => stateVal_nonneg _
      _ ≤ ((5 / 8 : ℝ) * (Fintype.card S : ℝ)) ^ (4 * n + 2) * stateVal (n, 0) := hsum
  have h58 : (5 / 8 : ℝ) ^ (4 * n + 2) ≤ (2 : ℝ) ^ (-(2 * (n : ℝ) + 1)) := by
    have h4 : (5 / 8 : ℝ) ^ 4 ≤ (1 / 4 : ℝ) := by norm_num
    have h2 : (5 / 8 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) := by norm_num
    have hpow :
        (5 / 8 : ℝ) ^ (4 * n + 2) ≤ (1 / 4 : ℝ) ^ n * (1 / 2 : ℝ) := by
      rw [pow_add, pow_mul]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) h4 n) h2 (by positivity) (by positivity)
    have hrhs : (1 / 4 : ℝ) ^ n * (1 / 2 : ℝ) = (2 : ℝ) ^ (-(2 * (n : ℝ) + 1)) := by
      rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
        show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
        ← Real.rpow_natCast ((2 : ℝ) ^ (-2 : ℝ)) n, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1
      ring
    exact hpow.trans_eq hrhs
  have hst0 : stateVal (n, 0) = (2 : ℝ) ^ (n : ℝ) := by
    unfold stateVal
    rw [Nat.cast_zero, sub_zero, zpow_natCast, Real.rpow_natCast]
  have hdiv :
      (Bad.card : ℝ) / (Fintype.card S : ℝ) ^ (4 * n + 2) ≤
        (1 / 2 : ℝ) * (5 / 8 : ℝ) ^ (4 * n + 2) * (2 : ℝ) ^ (n : ℝ) := by
    have hS_pow_pos : (0 : ℝ) < (Fintype.card S : ℝ) ^ (4 * n + 2) := by positivity
    rw [div_le_iff₀ hS_pow_pos]
    rw [hst0, mul_pow] at hBad_le
    linarith
  have hcomb :
      (1 / 2 : ℝ) * (5 / 8 : ℝ) ^ (4 * n + 2) * (2 : ℝ) ^ (n : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) - 1) := by
    have hle1 :
        (1 / 2 : ℝ) * (5 / 8 : ℝ) ^ (4 * n + 2) * (2 : ℝ) ^ (n : ℝ) ≤
          (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * (n : ℝ) + 1)) * (2 : ℝ) ^ (n : ℝ) := by
      gcongr
    have heq :
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * (n : ℝ) + 1)) * (2 : ℝ) ^ (n : ℝ) =
          (2 : ℝ) ^ (-(n : ℝ) - 2) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
        ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1
      ring
    have hle2 : (2 : ℝ) ^ (-(n : ℝ) - 2) ≤ (2 : ℝ) ^ (-(n : ℝ) - 1) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith
    exact hle1.trans (heq.le.trans hle2)
  exact hdiv.trans hcomb

end T10Prob

namespace T10Signed

/-! ## 1. Modular Arithmetic, Vector Helpers, Echelon, Basis Transform & `findANontrivDep` -/

section Helpers

def addq (q a b : ℕ) : ℕ := if q == 0 then 0 else (a + b) % q
def mulq (q a b : ℕ) : ℕ := if q == 0 then 0 else (a * b) % q
def negq (q a : ℕ) : ℕ := if q == 0 then 0 else (q - a % q) % q
def subq (q a b : ℕ) : ℕ := addq q a (negq q b)
def invq (qRange : List ℕ) (q a : ℕ) : ℕ :=
  if q == 0 then 0 else qRange.findIdx (fun x => (a * x) % q == 1)

def axpy (q c : ℕ) (x y : List ℕ) : List ℕ :=
  (x.zip y).map (fun p => addq q p.1 (mulq q (negq q c) p.2))

def smul (q c : ℕ) (x : List ℕ) : List ℕ :=
  x.map (mulq q c)

def vadd (q : ℕ) (x y : List ℕ) : List ℕ :=
  (x.zip y).map (fun p => addq q p.1 p.2)

def vsub (q : ℕ) (x y : List ℕ) : List ℕ :=
  (x.zip y).map (fun p => subq q p.1 p.2)

def vzero (nRange : List ℕ) : List ℕ :=
  nRange.map (fun _ => 0)

def unitVec (nRange : List ℕ) (k : ℕ) : List ℕ :=
  nRange.map (fun j => if j == k then 1 else 0)

def vsum (q : ℕ) (nRange : List ℕ) (vs : List (List ℕ)) : List ℕ :=
  vs.foldl (vadd q) (vzero nRange)

def toV (q : ℕ) (x : List ℕ) : ℕ → ZMod q :=
  fun i => ((x.getD i 0 : ℕ) : ZMod q)

theorem addq_lt {q : ℕ} (hq : 0 < q) (a b : ℕ) : addq q a b < q := by
  simp [addq, hq.ne', Nat.mod_lt _ hq]

theorem mulq_lt {q : ℕ} (hq : 0 < q) (a b : ℕ) : mulq q a b < q := by
  simp [mulq, hq.ne', Nat.mod_lt _ hq]

theorem negq_lt {q : ℕ} (hq : 0 < q) (a : ℕ) : negq q a < q := by
  simp [negq, hq.ne', Nat.mod_lt _ hq]

theorem subq_lt {q : ℕ} (hq : 0 < q) (a b : ℕ) : subq q a b < q :=
  addq_lt hq _ _

theorem cast_addq {q : ℕ} (hq : q ≠ 0) (a b : ℕ) : ((addq q a b : ℕ) : ZMod q) = a + b := by
  simp [addq, hq, ZMod.natCast_mod]

theorem cast_mulq {q : ℕ} (hq : q ≠ 0) (a b : ℕ) : ((mulq q a b : ℕ) : ZMod q) = a * b := by
  simp [mulq, hq, ZMod.natCast_mod]

theorem cast_negq {q : ℕ} (hq : q ≠ 0) (a : ℕ) : ((negq q a : ℕ) : ZMod q) = -a := by
  have _ : NeZero q := ⟨hq⟩
  unfold negq
  simp only [hq, beq_iff_eq, ↓reduceIte, ZMod.natCast_mod]
  have h : a % q ≤ q := (Nat.mod_lt _ (Nat.pos_of_ne_zero hq)).le
  rw [Nat.cast_sub h, ZMod.natCast_self, ZMod.natCast_mod]
  ring

theorem cast_subq {q : ℕ} (hq : q ≠ 0) (a b : ℕ) : ((subq q a b : ℕ) : ZMod q) = a - b := by
  unfold subq
  rw [cast_addq hq, cast_negq hq]
  ring

theorem toV_zip_map {q : ℕ} (x y : List ℕ) (hl : x.length = y.length) (f : ℕ → ℕ → ℕ)
    (g : ZMod q → ZMod q → ZMod q) (hf : ∀ a b, ((f a b : ℕ) : ZMod q) = g a b) (hg : g 0 0 = 0) :
    toV q ((x.zip y).map (fun p => f p.1 p.2)) = fun i => g (toV q x i) (toV q y i) := by
  funext i
  unfold toV
  by_cases hi : i < x.length
  · have hi' : i < y.length := hl ▸ hi
    rw [List.getD_eq_getElem _ _ (by simp [hi, hi']), List.getD_eq_getElem _ _ hi,
      List.getD_eq_getElem _ _ hi']
    simp [hf]
  · have hi' : ¬ i < y.length := hl ▸ hi
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega),
      List.getD_eq_default _ _ (by omega)]
    simp [hg]

theorem toV_axpy {q : ℕ} (hq : q ≠ 0) (c : ℕ) (x y : List ℕ) (hl : x.length = y.length) :
    toV q (axpy q c x y) = toV q x - (c : ZMod q) • toV q y := by
  unfold axpy
  rw [toV_zip_map x y hl (fun a b => addq q a (mulq q (negq q c) b))
    (fun a b => a - (c : ZMod q) * b)
    (fun a b => by rw [cast_addq hq, cast_mulq hq, cast_negq hq]; ring) (by simp)]
  funext i; simp [smul_eq_mul]

theorem toV_smul {q : ℕ} (hq : q ≠ 0) (c : ℕ) (x : List ℕ) :
    toV q (smul q c x) = (c : ZMod q) • toV q x := by
  funext i
  have h0 : (0 : ℕ) = mulq q c 0 := by simp [mulq]
  simp only [toV, smul, Pi.smul_apply, smul_eq_mul]
  rw [h0, List.getD_map, ← h0, cast_mulq hq]

theorem toV_vadd {q : ℕ} (hq : q ≠ 0) (x y : List ℕ) (hl : x.length = y.length) :
    toV q (vadd q x y) = toV q x + toV q y := by
  unfold vadd
  exact toV_zip_map x y hl (addq q) (· + ·) (cast_addq hq) (by simp)

theorem toV_vzero (q : ℕ) (nRange : List ℕ) : toV q (vzero nRange) = 0 := by
  funext i
  unfold toV vzero
  by_cases hi : i < nRange.length
  · rw [List.getD_eq_getElem _ _ (by simp [hi])]; simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]; simp

theorem length_axpy (q c : ℕ) (x y : List ℕ) (h : x.length = y.length) :
    (axpy q c x y).length = x.length := by simp [axpy, h]

theorem length_smul (q c : ℕ) (x : List ℕ) : (smul q c x).length = x.length := by simp [smul]

theorem length_vadd (q : ℕ) (x y : List ℕ) (h : x.length = y.length) :
    (vadd q x y).length = x.length := by simp [vadd, h]

theorem length_vzero (nRange : List ℕ) : (vzero nRange).length = nRange.length := by simp [vzero]

theorem length_unitVec (nRange : List ℕ) (k : ℕ) : (unitVec nRange k).length = nRange.length := by
  simp [unitVec]

theorem axpy_lt {q : ℕ} (hq : 0 < q) (c : ℕ) (x y : List ℕ) :
    ∀ a ∈ axpy q c x y, a < q := by
  intro a ha
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 ha
  exact addq_lt hq _ _

theorem smul_lt {q : ℕ} (hq : 0 < q) (c : ℕ) (x : List ℕ) :
    ∀ a ∈ smul q c x, a < q := by
  intro a ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
  exact mulq_lt hq _ _

theorem vadd_lt {q : ℕ} (hq : 0 < q) (x y : List ℕ) :
    ∀ a ∈ vadd q x y, a < q := by
  intro a ha
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 ha
  exact addq_lt hq _ _

theorem vzero_lt {q : ℕ} (hq : 0 < q) (nRange : List ℕ) :
    ∀ a ∈ vzero nRange, a < q := by
  intro a ha
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
  exact hq

theorem unitVec_lt {q : ℕ} (hq : 2 ≤ q) (nRange : List ℕ) (k : ℕ) :
    ∀ a ∈ unitVec nRange k, a < q := by
  intro a ha
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha
  split_ifs <;> omega

theorem unitVec_getD (n k j : ℕ) (hj : j < n) :
    (unitVec (List.range n) k).getD j 0 = if j = k then 1 else 0 := by
  unfold unitVec
  rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
  simp

theorem vsum_spec {q n : ℕ} (hq : 0 < q) (vs : List (List ℕ))
    (hvs : ∀ v ∈ vs, v.length = n ∧ ∀ a ∈ v, a < q) :
    let res := vsum q (List.range n) vs
    res.length = n ∧ (∀ a ∈ res, a < q) ∧
    toV q res = (vs.map (toV q)).sum := by
  have hgen : ∀ (acc : List ℕ), acc.length = n → (∀ a ∈ acc, a < q) →
      let res := vs.foldl (vadd q) acc
      res.length = n ∧ (∀ a ∈ res, a < q) ∧
      toV q res = toV q acc + (vs.map (toV q)).sum := by
    induction vs with
    | nil =>
      intro acc hlen hlt
      refine ⟨hlen, hlt, ?_⟩
      simp
    | cons v vs ih =>
      intro acc hlen hlt
      have hv := hvs v List.mem_cons_self
      have h1len : (vadd q acc v).length = n := by
        rw [length_vadd _ _ _ (by rw [hlen, hv.1]), hlen]
      have h1lt : ∀ a ∈ vadd q acc v, a < q := vadd_lt hq _ _
      have hih := ih (fun v' hv' => hvs v' (List.mem_cons_of_mem _ hv')) (vadd q acc v) h1len h1lt
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      refine ⟨hih.1, hih.2.1, ?_⟩
      rw [hih.2.2, toV_vadd hq.ne' acc v (by rw [hlen, hv.1]), add_assoc]
  have h0 := hgen (vzero (List.range n)) (by simp [vzero]) (vzero_lt hq _)
  simpa [vsum, toV_vzero] using h0

theorem length_vzero_range (n : ℕ) : (vzero (List.range n)).length = n := by simp [vzero]

theorem findIdx_eq_of_nodup {l : List ℕ} (hl : l.Nodup) {r : ℕ} (hr : r < l.length) :
    l.findIdx (fun x => x == l.getD r 0) = r := by
  induction l generalizing r with
  | nil => simp at hr
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rcases r with _ | r
    · simp [List.findIdx_cons]
    · simp only [List.getD_cons_succ, List.findIdx_cons]
      have hmem : l.getD r 0 ∈ l := by
        rw [List.getD_eq_getElem l 0 (by simpa using hr)]
        exact List.getElem_mem _
      have hne : (a == l.getD r 0) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq; subst heq; exact hl.1 hmem
      rw [hne]
      simpa using Nat.succ_inj.2 (ih hl.2 (by simpa using hr))

theorem axpy_getD_zero {q : ℕ} (hq : 0 < q) (c : ℕ) (x y : List ℕ) (j : ℕ)
    (hx : j < x.length) (hy : j < y.length)
    (hx0 : x.getD j 0 < q) (hy0 : y.getD j 0 = 0) :
    (axpy q c x y).getD j 0 = x.getD j 0 := by
  have hj : j < (x.zip y).length := by rw [List.length_zip, lt_min_iff]; exact ⟨hx, hy⟩
  unfold axpy
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map, List.getElem_zip]
  simp only [addq, mulq, hq.ne', beq_iff_eq, ↓reduceIte]
  rw [← List.getD_eq_getElem _ 0 hy, hy0, Nat.mul_zero, Nat.zero_mod, Nat.add_zero,
      ← List.getD_eq_getElem _ 0 hx]
  exact Nat.mod_eq_of_lt hx0

end Helpers

/-! ## 2. Echelon Reduction, `findDep`, `extractBasis`, `applyInvBasis`, `findANontrivDep` -/

section Echelon

abbrev Row := ℕ × List ℕ × List ℕ

def redStep (q : ℕ) (xw : List ℕ × List ℕ) (r : Row) : List ℕ × List ℕ :=
  let c := xw.1.getD r.1 0
  (axpy q c xw.1 r.2.1, axpy q c xw.2 r.2.2)

def reduce (q : ℕ) (B : List Row) (xw : List ℕ × List ℕ) : List ℕ × List ℕ :=
  B.foldl (redStep q) xw

def pivotOf (q : ℕ) (x : List ℕ) : ℕ :=
  x.findIdx (fun a => if q == 0 then false else a % q != 0)

def Shape (d e : ℕ) (B : List Row) : Prop :=
  ∀ r ∈ B, r.2.1.length = d ∧ r.2.2.length = e ∧ r.1 < d

def EntriesLt (q : ℕ) (B : List Row) : Prop :=
  ∀ r ∈ B, (∀ a ∈ r.2.1, a < q) ∧ (∀ a ∈ r.2.2, a < q)

def Echelon (q : ℕ) : List Row → Prop
  | [] => True
  | r :: B => toV q r.2.1 r.1 = 1 ∧ (∀ r' ∈ B, toV q r'.2.1 r.1 = 0) ∧ Echelon q B

def vecs (q : ℕ) (B : List Row) : Set (ℕ → ZMod q) := {v | ∃ r ∈ B, v = toV q r.2.1}

def PayOK {q : ℕ} (L : (ℕ → ZMod q) →ₗ[ZMod q] (ℕ → ZMod q)) (B : List Row) : Prop :=
  ∀ r ∈ B, toV q r.2.1 = L (toV q r.2.2)

theorem vecs_cons (q : ℕ) (r : Row) (B : List Row) :
    vecs q (r :: B) = insert (toV q r.2.1) (vecs q B) := by
  ext v; simp [vecs, eq_comm]

theorem vecs_append (q : ℕ) (B₁ B₂ : List Row) :
    vecs q (B₁ ++ B₂) = vecs q B₁ ∪ vecs q B₂ := by
  ext v
  simp only [vecs, List.mem_append, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, hr | hr, rfl⟩
    · exact Or.inl ⟨r, hr, rfl⟩
    · exact Or.inr ⟨r, hr, rfl⟩
  · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact ⟨r, Or.inl hr, rfl⟩
    · exact ⟨r, Or.inr hr, rfl⟩

theorem length_redStep (q : ℕ) {d e : ℕ} (xw : List ℕ × List ℕ) (r : Row)
    (hx : xw.1.length = d) (hw : xw.2.length = e) (hr : r.2.1.length = d ∧ r.2.2.length = e) :
    (redStep q xw r).1.length = d ∧ (redStep q xw r).2.length = e := by
  simp only [redStep]
  exact ⟨by rw [length_axpy _ _ _ _ (by rw [hx, hr.1])]; exact hx,
    by rw [length_axpy _ _ _ _ (by rw [hw, hr.2])]; exact hw⟩

theorem length_reduce (q : ℕ) {d e : ℕ} (B : List Row) (hB : Shape d e B) (xw : List ℕ × List ℕ)
    (hx : xw.1.length = d) (hw : xw.2.length = e) :
    (reduce q B xw).1.length = d ∧ (reduce q B xw).2.length = e := by
  induction B generalizing xw with
  | nil => exact ⟨hx, hw⟩
  | cons r B ih =>
    have hr := hB r (List.mem_cons_self ..)
    have h1 := length_redStep q xw r hx hw ⟨hr.1, hr.2.1⟩
    exact ih (fun r' hr' => hB r' (List.mem_cons_of_mem _ hr')) _ h1.1 h1.2

theorem reduce_lt {q : ℕ} (hq : 0 < q) (B : List Row) (xw : List ℕ × List ℕ)
    (hxlt : ∀ a ∈ xw.1, a < q) (hwlt : ∀ a ∈ xw.2, a < q) :
    (∀ a ∈ (reduce q B xw).1, a < q) ∧ (∀ a ∈ (reduce q B xw).2, a < q) := by
  induction B generalizing xw with
  | nil => exact ⟨hxlt, hwlt⟩
  | cons r B ih =>
    simp only [reduce, List.foldl_cons]
    exact ih (redStep q xw r) (axpy_lt hq _ _ _) (axpy_lt hq _ _ _)

theorem reduce_pay_preserves {q : ℕ} (hq : 0 < q) {d e : ℕ} (B : List Row) (hB : Shape d e B)
    (j : ℕ) (hj : j < e) (hBj : ∀ r ∈ B, r.2.2.getD j 0 = 0)
    (xw : List ℕ × List ℕ) (hx : xw.1.length = d) (hw : xw.2.length = e)
    (hxwj : xw.2.getD j 0 < q) :
    (reduce q B xw).2.getD j 0 = xw.2.getD j 0 := by
  induction B generalizing xw with
  | nil => exact rfl
  | cons r B ih =>
    have hr := hB r (List.mem_cons_self ..)
    have h1 := length_redStep q xw r hx hw ⟨hr.1, hr.2.1⟩
    have hstep : (redStep q xw r).2.getD j 0 = xw.2.getD j 0 :=
      axpy_getD_zero hq _ xw.2 r.2.2 j (by omega) (by omega) hxwj (hBj r (List.mem_cons_self ..))
    have hlt : (redStep q xw r).2.getD j 0 < q := by rw [hstep]; exact hxwj
    have h2 := ih (fun r' hr' => hB r' (List.mem_cons_of_mem _ hr'))
      (fun r' hr' => hBj r' (List.mem_cons_of_mem _ hr')) _ h1.1 h1.2 hlt
    change (B.foldl (redStep q) (redStep q xw r)).2.getD j 0 = xw.2.getD j 0
    exact h2.trans hstep

theorem reduce_spec {q : ℕ} (hq : q ≠ 0) {d e : ℕ} (L : (ℕ → ZMod q) →ₗ[ZMod q] (ℕ → ZMod q))
    (B : List Row) (hB : Shape d e B) (hP : PayOK L B) (xw : List ℕ × List ℕ)
    (hx : xw.1.length = d) (hw : xw.2.length = e) :
    toV q xw.1 - toV q (reduce q B xw).1 ∈ Submodule.span (ZMod q) (vecs q B) ∧
      toV q (reduce q B xw).1 - L (toV q (reduce q B xw).2) = toV q xw.1 - L (toV q xw.2) := by
  induction B generalizing xw with
  | nil => simp [reduce]
  | cons r B ih =>
    have hr := hB r (List.mem_cons_self ..)
    have hl := length_redStep q xw r hx hw ⟨hr.1, hr.2.1⟩
    obtain ⟨h1, h2⟩ := ih (fun r' hr' => hB r' (List.mem_cons_of_mem _ hr'))
      (fun r' hr' => hP r' (List.mem_cons_of_mem _ hr')) (redStep q xw r) hl.1 hl.2
    have hstep1 : toV q (redStep q xw r).1 =
        toV q xw.1 - ((xw.1.getD r.1 0 : ℕ) : ZMod q) • toV q r.2.1 :=
      toV_axpy hq _ _ _ (by rw [hx, hr.1])
    have hstep2 : toV q (redStep q xw r).2 =
        toV q xw.2 - ((xw.1.getD r.1 0 : ℕ) : ZMod q) • toV q r.2.2 :=
      toV_axpy hq _ _ _ (by rw [hw, hr.2.1])
    have hPr := hP r (List.mem_cons_self ..)
    simp only [reduce, List.foldl_cons] at h1 h2 ⊢
    constructor
    · have : toV q xw.1 - toV q (List.foldl (redStep q) (redStep q xw r) B).1 =
          ((xw.1.getD r.1 0 : ℕ) : ZMod q) • toV q r.2.1 +
            (toV q (redStep q xw r).1 - toV q (List.foldl (redStep q) (redStep q xw r) B).1) := by
        rw [hstep1]; abel
      rw [this, vecs_cons]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))) ?_
      exact Submodule.span_mono (Set.subset_insert _ _) h1
    · rw [h2, hstep1, hstep2, map_sub, map_smul, ← hPr]; abel

theorem reduce_keeps_zero {q : ℕ} (hq : q ≠ 0) {d e : ℕ} (B : List Row) (hB : Shape d e B) (p : ℕ)
    (hz : ∀ r ∈ B, toV q r.2.1 p = 0) (xw : List ℕ × List ℕ)
    (hx : xw.1.length = d) (hw : xw.2.length = e) (h0 : toV q xw.1 p = 0) :
    toV q (reduce q B xw).1 p = 0 := by
  induction B generalizing xw with
  | nil => exact h0
  | cons r B ih =>
    have hr := hB r (List.mem_cons_self ..)
    have hl := length_redStep q xw r hx hw ⟨hr.1, hr.2.1⟩
    simp only [reduce, List.foldl_cons]
    apply ih (fun r' hr' => hB r' (List.mem_cons_of_mem _ hr'))
      (fun r' hr' => hz r' (List.mem_cons_of_mem _ hr')) _ hl.1 hl.2
    have : toV q (redStep q xw r).1 =
        toV q xw.1 - ((xw.1.getD r.1 0 : ℕ) : ZMod q) • toV q r.2.1 :=
      toV_axpy hq _ _ _ (by rw [hx, hr.1])
    rw [this]
    simp [h0, hz r (List.mem_cons_self ..)]

theorem reduce_pivots {q : ℕ} (hq : q ≠ 0) {d e : ℕ} (B : List Row) (hB : Shape d e B)
    (hE : Echelon q B) (xw : List ℕ × List ℕ) (hx : xw.1.length = d) (hw : xw.2.length = e) :
    ∀ r ∈ B, toV q (reduce q B xw).1 r.1 = 0 := by
  induction B generalizing xw with
  | nil => simp
  | cons r B ih =>
    obtain ⟨hone, hzero, hE'⟩ := hE
    have hr := hB r (List.mem_cons_self ..)
    have hl := length_redStep q xw r hx hw ⟨hr.1, hr.2.1⟩
    have hB' : Shape d e B := fun r' hr' => hB r' (List.mem_cons_of_mem _ hr')
    intro r' hr'
    simp only [reduce, List.foldl_cons]
    rcases List.mem_cons.1 hr' with rfl | hr'
    · apply reduce_keeps_zero hq B hB' r'.1 hzero _ hl.1 hl.2
      have : toV q (redStep q xw r').1 =
          toV q xw.1 - ((xw.1.getD r'.1 0 : ℕ) : ZMod q) • toV q r'.2.1 :=
        toV_axpy hq _ _ _ (by rw [hx, hr.1])
      rw [this]
      show toV q xw.1 r'.1 - ((xw.1.getD r'.1 0 : ℕ) : ZMod q) * toV q r'.2.1 r'.1 = 0
      rw [hone, mul_one]
      simp [toV]
    · exact ih hB' hE' _ hl.1 hl.2 r' hr'

theorem pivotOf_spec {q : ℕ} (hq : q ≠ 0) (x : List ℕ) (h : pivotOf q x < x.length) :
    ((x.getD (pivotOf q x) 0 : ℕ) : ZMod q) ≠ 0 := by
  have h2 : (x.getD (pivotOf q x) 0) % q ≠ 0 := by
    rw [List.getD_eq_getElem _ _ h]
    unfold pivotOf at h ⊢
    simpa [hq] using List.findIdx_getElem (w := h)
  intro h0
  apply h2
  rw [ZMod.natCast_eq_zero_iff] at h0
  exact Nat.mod_eq_zero_of_dvd h0

theorem pivotOf_none {q : ℕ} (hq : q ≠ 0) (x : List ℕ) (h : ¬ pivotOf q x < x.length) :
    toV q x = 0 := by
  funext i
  simp only [toV, Pi.zero_apply]
  by_cases hi : i < x.length
  · rw [List.getD_eq_getElem _ _ hi]
    have hlt : i < x.findIdx (fun a => if q == 0 then false else a % q != 0) := by
      unfold pivotOf at h; omega
    have := List.not_of_lt_findIdx hlt
    have h5 : x[i] % q = 0 := by simpa [hq] using this
    rw [ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero h5
  · rw [List.getD_eq_default _ _ (by omega)]; simp

theorem invq_spec {q : ℕ} [Fact q.Prime] (hq2 : 2 ≤ q) (a : ℕ) (ha : (a : ZMod q) ≠ 0) :
    ((invq (List.range q) q a : ℕ) : ZMod q) * a = 1 := by
  have hq0 : q ≠ 0 := by omega
  let x : ℕ := ((a : ZMod q)⁻¹).val
  have hx_lt : x < q := ZMod.val_lt _
  have hx_mul : (a : ZMod q) * (x : ZMod q) = 1 := by
    dsimp [x]
    rw [ZMod.natCast_zmod_val, mul_inv_cancel₀ ha]
  have hmem : ∃ y ∈ List.range q, ((a * y) % q == 1) = true := by
    refine ⟨x, List.mem_range.2 hx_lt, ?_⟩
    rw [beq_iff_eq]
    have hc : ((a * x : ℕ) : ZMod q) = (1 : ZMod q) := by simpa [Nat.cast_mul] using hx_mul
    have hval := congrArg ZMod.val hc
    rw [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < q)] at hval
    exact hval
  have hidx_lt : (List.range q).findIdx (fun y => (a * y) % q == 1) < (List.range q).length :=
    List.findIdx_lt_length.2 hmem
  have hget := List.findIdx_getElem (w := hidx_lt)
  simp only [beq_iff_eq, List.getElem_range] at hget
  unfold invq
  simp only [hq0, beq_iff_eq, ↓reduceIte]
  set r := (List.range q).findIdx (fun y => (a * y) % q == 1)
  rw [← Nat.cast_mul, mul_comm r a, ← ZMod.natCast_mod, hget, Nat.cast_one]

theorem echelon_append (q : ℕ) (B : List Row) (r : Row) (hE : Echelon q B)
    (h0 : ∀ r' ∈ B, toV q r.2.1 r'.1 = 0) (h1 : toV q r.2.1 r.1 = 1) :
    Echelon q (B ++ [r]) := by
  induction B with
  | nil => exact ⟨h1, by simp, trivial⟩
  | cons r' B ih =>
    obtain ⟨a, b, c⟩ := hE
    refine ⟨a, ?_, ih c (fun r'' hr'' => h0 r'' (List.mem_cons_of_mem _ hr''))⟩
    intro r'' hr''
    rcases List.mem_append.1 hr'' with h | h
    · exact b r'' h
    · simp only [List.mem_singleton] at h; subst h; exact h0 r' (List.mem_cons_self ..)

theorem echelon_head_one {q : ℕ} : ∀ {C : List Row}, Echelon q C → ∀ r ∈ C, toV q r.2.1 r.1 = 1
  | [], _, _, h => by simp at h
  | r :: C, ⟨h1, _, hC⟩, r', hr' => by
    rcases List.mem_cons.1 hr' with rfl | hr'
    · exact h1
    · exact echelon_head_one hC r' hr'

theorem echelon_pivots_nodup {q : ℕ} (hq : 2 ≤ q) {d e : ℕ} (B : List Row)
    (hB : Shape d e B) (hE : Echelon q B) : (B.map Prod.fst).Nodup ∧ B.length ≤ d := by
  have _ : NeZero q := ⟨by omega⟩
  have hnodup : ∀ C : List Row, Echelon q C → (C.map Prod.fst).Nodup := by
    intro C hC
    induction C with
    | nil => simp
    | cons r C ih =>
      obtain ⟨_, hzero, hC'⟩ := hC
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hC'⟩
      intro hmem
      obtain ⟨r', hr', hp⟩ := List.mem_map.1 hmem
      have hz := hzero r' hr'
      have h1 := echelon_head_one hC' r' hr'
      rw [hp, hz] at h1
      have hv := congrArg ZMod.val h1
      rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < q)] at hv
      omega
  have hnd := hnodup B hE
  refine ⟨hnd, ?_⟩
  have hsub : ∀ p ∈ B.map Prod.fst, p ∈ (Finset.range d : Finset ℕ) := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    exact Finset.mem_range.2 (hB r hr).2.2
  have hcard : (B.map Prod.fst).length ≤ (Finset.range d).card := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card (fun p hp => hsub p (List.mem_toFinset.1 hp))
  simpa using hcard

theorem span_echelon_eq_zero_of_pivots_zero {q : ℕ} (B : List Row) (hE : Echelon q B)
    (v : ℕ → ZMod q) (hv : v ∈ Submodule.span (ZMod q) (vecs q B))
    (hpiv : ∀ r ∈ B, v r.1 = 0) : v = 0 := by
  induction B generalizing v with
  | nil =>
    have hvecs : vecs q [] = ∅ := by ext x; simp [vecs]
    rw [hvecs, Submodule.span_empty] at hv
    exact (Submodule.mem_bot (ZMod q)).1 hv
  | cons r B ih =>
    obtain ⟨hone, hzero, hE'⟩ := hE
    rw [vecs_cons, Submodule.mem_span_insert] at hv
    obtain ⟨c, w, hw, hvw⟩ := hv
    have hw_piv : w r.1 = 0 := by
      let K : Submodule (ZMod q) (ℕ → ZMod q) :=
        { carrier := {f | f r.1 = 0}
          zero_mem' := rfl
          add_mem' := fun ha hb => by simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢; rw [ha, hb, add_zero]
          smul_mem' := fun s _ ha => by simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at ha ⊢; rw [ha, mul_zero] }
      have hsub : Submodule.span (ZMod q) (vecs q B) ≤ K :=
        Submodule.span_le.2 fun f hf => by
          obtain ⟨r', hr', rfl⟩ := hf
          exact hzero r' hr'
      exact hsub hw
    have hc : c = 0 := by
      have h0 := hpiv r List.mem_cons_self
      rw [hvw] at h0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hone, mul_one, hw_piv, add_zero] at h0
      exact h0
    have hvw' : v = w := by rw [hvw, hc, zero_smul, zero_add]
    rw [hvw']
    exact ih hE' w hw (fun r' hr' => by rw [← hvw']; exact hpiv r' (List.mem_cons_of_mem _ hr'))

theorem reduce_in_span_eq_zero {q : ℕ} (hq : q ≠ 0) {d e : ℕ} (B : List Row)
    (hB : Shape d e B) (hE : Echelon q B) (L : (ℕ → ZMod q) →ₗ[ZMod q] (ℕ → ZMod q))
    (hP : PayOK L B) (xw : List ℕ × List ℕ) (hx : xw.1.length = d) (hw : xw.2.length = e)
    (hspan : toV q xw.1 ∈ Submodule.span (ZMod q) (vecs q B)) :
    toV q (reduce q B xw).1 = 0 := by
  have h1 := (reduce_spec hq L B hB hP xw hx hw).1
  have hred_span : toV q (reduce q B xw).1 ∈ Submodule.span (ZMod q) (vecs q B) := by
    have hsub := Submodule.sub_mem _ hspan h1
    simpa using hsub
  exact span_echelon_eq_zero_of_pivots_zero B hE _ hred_span (reduce_pivots hq B hB hE xw hx hw)

/-! ### `findDep` -/

abbrev DepState := List Row × Bool × List ℕ

def okDep (q e d : ℕ) (st : DepState) : Bool :=
  (st.1.length ≤ d) &&
  st.1.all (fun row =>
    row.1 ≤ d && row.2.1.length ≤ d && row.2.2.length ≤ e &&
    row.2.1.all (· ≤ q) && row.2.2.all (· ≤ q)) &&
  (st.2.2.length ≤ e) && st.2.2.all (· ≤ q)

def depStep (eRange qRange : List ℕ) (q d : ℕ) (W_list : List (List ℕ))
    (st : DepState) (k : ℕ) : DepState :=
  let next :=
    if st.2.1 then st
    else
      let e_k := eRange.map (fun j => if j == k then 1 else 0)
      let W_k := W_list.getD k []
      let r := reduce q st.1 (W_k, e_k)
      let p := pivotOf q r.1
      if p < r.1.length then
        let c := invq qRange q (r.1.getD p 0)
        (st.1 ++ [(p, smul q c r.1, smul q c r.2)], false, [])
      else
        ([], true, r.2)
  if okDep q W_list.length d next then next else ([], false, [])

def findDep (allRange qRange : List ℕ) (q : ℕ) (W_list : List (List ℕ)) : List ℕ :=
  let eRange := allRange.take W_list.length
  let d := (W_list.getD 0 []).length
  (eRange.foldl (depStep eRange qRange q d W_list) ([], false, [])).2.2

noncomputable def W_linearMap (q e : ℕ) (W_list : List (List ℕ)) :
    (ℕ → ZMod q) →ₗ[ZMod q] (ℕ → ZMod q) where
  toFun c j := ∑ k ∈ Finset.range e, c k * toV q (W_list.getD k []) j
  map_add' c₁ c₂ := by
    funext j
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' s c := by
    funext j
    simp [Finset.mul_sum, smul_eq_mul, mul_assoc]

theorem W_linearMap_basis {q e : ℕ} (W_list : List (List ℕ)) (k : ℕ) (hk : k < e) :
    let e_k := (List.range e).map (fun j => if j == k then 1 else 0)
    W_linearMap q e W_list (toV q e_k) = toV q (W_list.getD k []) := by
  intro e_k
  funext j
  change ∑ i ∈ Finset.range e, toV q e_k i * toV q (W_list.getD i []) j =
    toV q (W_list.getD k []) j
  have hterm : ∀ i ∈ Finset.range e, toV q e_k i = if i = k then (1 : ZMod q) else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    dsimp only [toV, e_k]
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl (fun i hi => by rw [hterm i hi])]
  simp [hk]

def DepInv (q d e : ℕ) (W_list : List (List ℕ)) (k : ℕ) (st : DepState) : Prop :=
  if st.2.1 then
    st.1 = [] ∧ st.2.2.length = e ∧ (∀ a ∈ st.2.2, a < q) ∧
    W_linearMap q e W_list (toV q st.2.2) = 0 ∧
    (∃ k₀ < k, st.2.2.getD k₀ 0 = 1)
  else
    st.1.length = k ∧ Shape d e st.1 ∧ Echelon q st.1 ∧ EntriesLt q st.1 ∧
    PayOK (W_linearMap q e W_list) st.1 ∧
    (∀ r ∈ st.1, ∀ j, k ≤ j → r.2.2.getD j 0 = 0) ∧ st.2.2 = []

theorem depStep_preserves {q d e : ℕ} [Fact q.Prime] (hq : 3 ≤ q)
    (W_list : List (List ℕ)) (hWlen : W_list.length = e)
    (hW : ∀ k < e, (W_list.getD k []).length = d ∧ ∀ a ∈ W_list.getD k [], a < q)
    (k : ℕ) (hk : k < e) (st : DepState) (hst : DepInv q d e W_list k st) :
    DepInv q d e W_list (k + 1) (depStep (List.range e) (List.range q) q d W_list st k) := by
  have hq0 : q ≠ 0 := by omega
  have hqpos : 0 < q := by omega
  have hq2 : 2 ≤ q := by omega
  unfold depStep
  cases hdone : st.2.1
  · simp only [DepInv, hdone] at hst
    rcases hst with ⟨hstlen, hsh, hech, hent, hpay, hbef, _⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    set e_k := (List.range e).map (fun j => if j == k then 1 else 0)
    set W_k := W_list.getD k []
    set r := reduce q st.1 (W_k, e_k)
    have hWk := hW k hk
    have he_k_len : e_k.length = e := by simp [e_k]
    have he_k_lt : ∀ a ∈ e_k, a < q := by
      intro a ha
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha
      split_ifs <;> omega
    have hrlen := length_reduce q st.1 hsh (W_k, e_k) hWk.1 he_k_len
    have hrlt := reduce_lt hqpos st.1 (W_k, e_k) hWk.2 he_k_lt
    obtain ⟨_, hspec2⟩ := reduce_spec hq0 (W_linearMap q e W_list) st.1 hsh hpay
      (W_k, e_k) hWk.1 he_k_len
    have hWk_pay : toV q W_k = W_linearMap q e W_list (toV q e_k) :=
      (W_linearMap_basis W_list k hk).symm
    have hr_pay : toV q r.1 = W_linearMap q e W_list (toV q r.2) := by
      rw [hWk_pay, sub_self] at hspec2
      exact sub_eq_zero.1 hspec2
    have hpiv := reduce_pivots hq0 st.1 hsh hech (W_k, e_k) hWk.1 he_k_len
    by_cases hp : pivotOf q r.1 < r.1.length
    · set p := pivotOf q r.1
      set c := invq (List.range q) q (r.1.getD p 0)
      have hne := pivotOf_spec hq0 r.1 hp
      have hc : ((c : ℕ) : ZMod q) * ((r.1.getD p 0 : ℕ) : ZMod q) = 1 := invq_spec hq2 _ hne
      have hv : toV q (smul q c r.1) = (c : ZMod q) • toV q r.1 := toV_smul hq0 _ _
      have hu : toV q (smul q c r.2) = (c : ZMod q) • toV q r.2 := toV_smul hq0 _ _
      set newRow : Row := (p, smul q c r.1, smul q c r.2)
      have hsh' : Shape d e (st.1 ++ [newRow]) := by
        intro row hrow
        rcases List.mem_append.1 hrow with h | h
        · exact hsh row h
        · simp only [List.mem_singleton] at h; subst h
          exact ⟨by rw [length_smul, hrlen.1], by rw [length_smul, hrlen.2], by rw [← hrlen.1]; exact hp⟩
      have hech' : Echelon q (st.1 ++ [newRow]) :=
        echelon_append q st.1 newRow hech (fun r' hr' => by
          have hr'0 : toV q r.1 r'.1 = 0 := hpiv r' hr'
          simp only [newRow]; rw [hv]; simp [hr'0])
          (by simp only [newRow]; rw [hv]; simp only [Pi.smul_apply, smul_eq_mul]; exact hc)
      have hnodup := echelon_pivots_nodup hq2 (st.1 ++ [newRow]) hsh' hech'
      have hent' : EntriesLt q (st.1 ++ [newRow]) := by
        intro row hrow
        rcases List.mem_append.1 hrow with h | h
        · exact hent row h
        · simp only [List.mem_singleton] at h; subst h
          exact ⟨smul_lt hqpos _ _, smul_lt hqpos _ _⟩
      have hok : okDep q W_list.length d (st.1 ++ [newRow], false, []) = true := by
        unfold okDep
        rw [hWlen]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]
        refine ⟨hnodup.2, fun row hrow => ?_, by simp, by simp⟩
        have hs := hsh' row hrow
        have he := hent' row hrow
        exact ⟨hs.2.2.le, hs.1.le, hs.2.1.le, fun a ha => (he.1 a ha).le,
          fun a ha => (he.2 a ha).le⟩
      simp only [hp, ↓reduceIte, hok]
      refine ⟨by simp [hstlen], hsh', hech', hent', ?_, ?_, rfl⟩
      · intro row hrow
        rcases List.mem_append.1 hrow with h | h
        · exact hpay row h
        · simp only [List.mem_singleton] at h; subst h
          simp only [newRow, hv, hu, map_smul, hr_pay]
      · intro row hrow j hj
        rcases List.mem_append.1 hrow with h | h
        · exact hbef row h j (by omega)
        · simp only [List.mem_singleton] at h; subst h
          have hr2len : r.2.length = e := hrlen.2
          by_cases hje : j < e
          · have hekj : e_k.getD j 0 = 0 := by
              dsimp only [e_k]
              rw [List.getD_eq_getElem _ _ (by simp [hje]), List.getElem_map, List.getElem_range]
              simp [show (j == k) = false by rw [beq_eq_false_iff_ne]; omega]
            have hekj_lt : e_k.getD j 0 < q := by omega
            have hr2_zero : r.2.getD j 0 = 0 := by
              have hpr := reduce_pay_preserves hqpos st.1 hsh j hje
                (fun r' hr' => hbef r' hr' j (by omega)) (W_k, e_k) hWk.1 he_k_len hekj_lt
              rw [hpr, hekj]
            rw [List.getD_eq_getElem _ _ (by simp [newRow, length_smul, hr2len, hje])]
            simp only [newRow, smul, List.getElem_map, mulq, hq0, beq_iff_eq, ↓reduceIte]
            rw [← List.getD_eq_getElem _ 0 (by rw [hr2len]; exact hje), hr2_zero, Nat.mul_zero, Nat.zero_mod]
          · rw [List.getD_eq_default _ _ (by simp [newRow, length_smul]; omega)]
    · have hz := pivotOf_none hq0 r.1 hp
      have hLr2 : W_linearMap q e W_list (toV q r.2) = 0 := by rw [← hr_pay, hz]
      have hk0 : r.2.getD k 0 = 1 := by
        have hekk : e_k.getD k 0 = 1 := by
          dsimp only [e_k]
          rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, List.getElem_range]
          simp
        have hpr := reduce_pay_preserves hqpos st.1 hsh k hk
          (fun r' hr' => hbef r' hr' k le_rfl) (W_k, e_k) hWk.1 he_k_len (by show e_k.getD k 0 < q; omega)
        rw [hpr, hekk]
      have hr2len : r.2.length = e := hrlen.2
      have hok : okDep q W_list.length d ([], true, r.2) = true := by
        unfold okDep
        rw [hWlen]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_nil, Nat.zero_le,
          List.all_nil, and_self, List.all_eq_true, true_and]
        exact ⟨hr2len.le, fun a ha => (hrlt.2 a ha).le⟩
      simp only [hp, ↓reduceIte, hok]
      rw [DepInv, if_pos rfl]
      exact ⟨rfl, hr2len, hrlt.2, hLr2, ⟨k, by omega, hk0⟩⟩
  · simp only [DepInv, hdone] at hst
    rcases hst with ⟨h1, hlen, hlt, hW0, hk0⟩
    have hok : okDep q W_list.length d st = true := by
      unfold okDep
      rw [hWlen, h1]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_nil, Nat.zero_le,
        List.all_nil, and_self, List.all_eq_true, true_and]
      exact ⟨hlen.le, fun a ha => (hlt a ha).le⟩
    simp only [↓reduceIte, hok]
    rw [DepInv, if_pos hdone]
    exact ⟨h1, hlen, hlt, hW0, hk0.imp fun k₀ ⟨hkl, hkeq⟩ => ⟨by omega, hkeq⟩⟩

theorem findDep_spec {q d e L : ℕ} [Fact q.Prime] (hq : 3 ≤ q) (_hqL : q ≤ L) (heL : e ≤ L)
    (hde : d < e) (W_list : List (List ℕ)) (hWlen : W_list.length = e)
    (hW : ∀ k < e, (W_list.getD k []).length = d ∧ ∀ a ∈ W_list.getD k [], a < q) :
    let dep := findDep (List.range L) (List.range q) q W_list
    dep.length = e ∧ (∀ a ∈ dep, a < q) ∧
    (∀ j < d, ∑ k ∈ Finset.range e, ((dep.getD k 0 : ℕ) : ZMod q) * toV q (W_list.getD k []) j = 0) ∧
    (∃ k₀ < e, dep.getD k₀ 0 = 1) := by
  have heRange : (List.range L).take W_list.length = List.range e := by
    rw [hWlen, List.take_range, min_eq_left heL]
  have hd_eq : (W_list.getD 0 []).length = d := (hW 0 (by omega)).1
  have hprefix : ∀ t ≤ e,
      DepInv q d e W_list t ((List.range t).foldl (depStep (List.range e) (List.range q) q d W_list) ([], false, [])) := by
    intro t ht
    induction t with
    | zero => simp [DepInv, Shape, Echelon, EntriesLt, PayOK]
    | succ t ih =>
      rw [List.range_succ, List.foldl_concat]
      exact depStep_preserves hq W_list hWlen hW t (by omega) _ (ih (by omega))
  have hfinal := hprefix e le_rfl
  set st := (List.range e).foldl (depStep (List.range e) (List.range q) q d W_list) ([], false, [])
  have hdone : st.2.1 = true := by
    by_contra hf
    have hf' : st.2.1 = false := Bool.eq_false_iff.2 hf
    simp only [DepInv, hf', Bool.false_eq_true, ↓reduceIte] at hfinal
    have hle := (echelon_pivots_nodup (by omega : 2 ≤ q) st.1 hfinal.2.1 hfinal.2.2.1).2
    omega
  simp only [DepInv, hdone, ↓reduceIte] at hfinal
  rcases hfinal with ⟨_, hlen, hlt, hW0, k₀, hk0_lt, hk0_eq⟩
  have hdep : findDep (List.range L) (List.range q) q W_list = st.2.2 := by
    unfold findDep
    rw [heRange, hd_eq]
  rw [hdep]
  refine ⟨hlen, hlt, ?_, k₀, hk0_lt, hk0_eq⟩
  intro j _
  exact congrFun hW0 j

/-! ### `extractBasis` and `applyInvBasis` -/

abbrev ExtractState := List Row × List ℕ

def okExtract (q n M : ℕ) (st : ExtractState) : Bool :=
  (st.1.length ≤ n) && (st.2.length ≤ n) &&
  st.1.all (fun row =>
    row.1 ≤ n && row.2.1.length ≤ n && row.2.2.length ≤ n &&
    row.2.1.all (· ≤ q) && row.2.2.all (· ≤ q)) &&
  st.2.all (· ≤ M)

def extractBasisStep (qRange nRange : List ℕ) (q n : ℕ) (basIn : List (List ℕ))
    (st : ExtractState) (i : ℕ) : ExtractState :=
  let next :=
    if n ≤ st.1.length then st
    else
      let v := basIn.getD i []
      let e_r := nRange.map (fun j => if j == st.1.length then 1 else 0)
      let r := reduce q st.1 (v, e_r)
      let p := pivotOf q r.1
      if p < r.1.length then
        let c := invq qRange q (r.1.getD p 0)
        (st.1 ++ [(p, smul q c r.1, smul q c r.2)], st.2 ++ [i])
      else st
  if okExtract q n basIn.length next then next else ([], [])

def extractBasis (allRange qRange nRange : List ℕ) (q n : ℕ) (basIn : List (List ℕ)) :
    ExtractState :=
  (allRange.take basIn.length).foldl (extractBasisStep qRange nRange q n basIn) ([], [])

def applyInvBasis (nRange : List ℕ) (q : ℕ) (E_bas : List Row) (v : List ℕ) : List ℕ :=
  let red := reduce q E_bas (v, vzero nRange)
  nRange.map (fun r => negq q (red.2.getD r 0))

noncomputable def basMap (q : ℕ) (basIn : List (List ℕ)) (basIdx : List ℕ) :
    (ℕ → ZMod q) →ₗ[ZMod q] (ℕ → ZMod q) where
  toFun c j := ∑ r ∈ Finset.range basIdx.length, c r * toV q (basIn.getD (basIdx.getD r 0) []) j
  map_add' c₁ c₂ := by
    funext j
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' s c := by
    funext j
    simp [Finset.mul_sum, smul_eq_mul, mul_assoc]

theorem basMap_append_of_zero {q : ℕ} (basIn : List (List ℕ)) (basIdx : List ℕ) (i : ℕ)
    (c : ℕ → ZMod q) (hc : ∀ j, basIdx.length ≤ j → c j = 0) :
    basMap q basIn (basIdx ++ [i]) c = basMap q basIn basIdx c := by
  funext j
  simp only [basMap, LinearMap.coe_mk, AddHom.coe_mk, List.length_append, List.length_singleton]
  rw [Finset.sum_range_succ, hc basIdx.length le_rfl, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_range] at hr
  have hg : (basIdx ++ [i]).getD r 0 = basIdx.getD r 0 := by
    rw [List.getD_eq_getElem (basIdx ++ [i]) 0 (by simp; omega),
      List.getElem_append_left hr, ← List.getD_eq_getElem basIdx 0 hr]
  rw [hg]

theorem basMap_unitVec_append {q n : ℕ} (basIn : List (List ℕ)) (basIdx : List ℕ) (i : ℕ)
    (hlen : basIdx.length < n) :
    let e_r := unitVec (List.range n) basIdx.length
    basMap q basIn (basIdx ++ [i]) (toV q e_r) = toV q (basIn.getD i []) := by
  intro e_r
  funext j
  simp only [basMap, LinearMap.coe_mk, AddHom.coe_mk, List.length_append, List.length_singleton]
  have hterm : ∀ r ∈ Finset.range (basIdx.length + 1),
      toV q e_r r * toV q (basIn.getD ((basIdx ++ [i]).getD r 0) []) j =
      if r = basIdx.length then toV q (basIn.getD i []) j else 0 := by
    intro r hr
    rw [Finset.mem_range] at hr
    have hrn : r < n := by omega
    have hval : toV q e_r r = if r = basIdx.length then (1 : ZMod q) else 0 := by
      unfold toV
      rw [show e_r = unitVec (List.range n) basIdx.length from rfl, unitVec_getD n basIdx.length r hrn]
      split_ifs <;> simp
    rw [hval]
    split_ifs with heq
    · subst heq
      have hg : (basIdx ++ [i]).getD basIdx.length 0 = i := by
        rw [List.getD_eq_getElem (basIdx ++ [i]) 0 (by simp), List.getElem_append_right le_rfl]
        simp
      rw [one_mul, hg]
    · rw [zero_mul]
  rw [Finset.sum_congr rfl hterm]
  simp

def ExtractInv (q n : ℕ) (basIn : List (List ℕ)) (k : ℕ) (st : ExtractState) : Prop :=
  st.1.length = st.2.length ∧ st.1.length ≤ n ∧ Shape n n st.1 ∧ Echelon q st.1 ∧ EntriesLt q st.1 ∧
  PayOK (basMap q basIn st.2) st.1 ∧
  (∀ r ∈ st.1, ∀ j, st.2.length ≤ j → r.2.2.getD j 0 = 0) ∧
  st.2.Nodup ∧ (∀ idx ∈ st.2, idx < k) ∧
  Submodule.span (ZMod q) (vecs q st.1) =
    Submodule.span (ZMod q) {v | ∃ idx < k, v = toV q (basIn.getD idx [])}

theorem extractBasisStep_preserves {q n m : ℕ} [Fact q.Prime] (hq : 2 ≤ q)
    (basIn : List (List ℕ)) (hblen : basIn.length = m)
    (hb : ∀ idx < m, (basIn.getD idx []).length = n ∧ ∀ a ∈ basIn.getD idx [], a < q)
    (i : ℕ) (hi : i < m) (st : ExtractState) (hst : ExtractInv q n basIn i st) :
    ExtractInv q n basIn (i + 1) (extractBasisStep (List.range q) (List.range n) q n basIn st i) := by
  have hq0 : q ≠ 0 := by omega
  have hqpos : 0 < q := by omega
  rcases hst with ⟨hlen_eq, hle_n, hsh, hech, hent, hpay, hzero_tail, hnd, hlt_i, hspan⟩
  unfold extractBasisStep
  have hset_succ : {w : ℕ → ZMod q | ∃ idx < i + 1, w = toV q (basIn.getD idx [])} =
      insert (toV q (basIn.getD i [])) {w | ∃ idx < i, w = toV q (basIn.getD idx [])} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · rintro ⟨idx, hidx, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hidx with h | rfl
      · exact Or.inr ⟨idx, h, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨idx, hidx, rfl⟩)
      · exact ⟨i, Nat.lt_succ_self i, rfl⟩
      · exact ⟨idx, Nat.lt_succ_of_lt hidx, rfl⟩
  have hok_st : okExtract q n basIn.length st = true := by
    unfold okExtract
    rw [hblen]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]
    refine ⟨hle_n, by rw [← hlen_eq]; exact hle_n, fun row hrow => ?_, fun idx hidx => ?_⟩
    · have hs := hsh row hrow
      have he := hent row hrow
      exact ⟨hs.2.2.le, hs.1.le, hs.2.1.le, fun a ha => (he.1 a ha).le,
        fun a ha => (he.2 a ha).le⟩
    · exact (hlt_i idx hidx).le.trans hi.le
  by_cases hfull : n ≤ st.1.length
  · have hst_eq : st.1.length = n := by omega
    rw [if_pos hfull, if_pos hok_st]
    have hvi : toV q (basIn.getD i []) ∈ Submodule.span (ZMod q) (vecs q st.1) := by
      let v := basIn.getD i []
      have hvi_len : v.length = n := (hb i hi).1
      set red := reduce q st.1 (v, vzero (List.range n))
      have hred_len := length_reduce q st.1 hsh (v, vzero (List.range n)) hvi_len (length_vzero_range n)
      have hpiv := reduce_pivots hq0 st.1 hsh hech (v, vzero (List.range n)) hvi_len (length_vzero_range n)
      have hnd_piv := (echelon_pivots_nodup hq st.1 hsh hech).1
      have hpiv_all : ∀ j < n, toV q red.1 j = 0 := by
        intro j hj
        have hmem_piv : j ∈ st.1.map Prod.fst := by
          have hsub : (st.1.map Prod.fst).toFinset ⊆ Finset.range n := fun p hp =>
            Finset.mem_range.2 (by
              obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hp)
              exact (hsh r hr).2.2)
          have hcard : (st.1.map Prod.fst).toFinset.card = (Finset.range n).card := by
            rw [List.toFinset_card_of_nodup hnd_piv, List.length_map, hst_eq, Finset.card_range]
          have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard])
          have hjmem : j ∈ (st.1.map Prod.fst).toFinset := by rw [heq]; exact Finset.mem_range.2 hj
          exact List.mem_toFinset.1 hjmem
        obtain ⟨r, hr, hrj⟩ := List.mem_map.1 hmem_piv
        rw [← hrj]
        exact hpiv r hr
      have hred_zero : toV q red.1 = 0 := by
        funext j
        by_cases hj : j < n
        · exact hpiv_all j hj
        · rw [toV, List.getD_eq_default red.1 0 (by rw [hred_len.1]; omega), Nat.cast_zero]; rfl
      have hsp1 := (reduce_spec hq0 (basMap q basIn st.2) st.1 hsh hpay
        (v, vzero (List.range n)) hvi_len (length_vzero_range n)).1
      rw [hred_zero, sub_zero] at hsp1
      exact hsp1
    refine ⟨hlen_eq, hle_n, hsh, hech, hent, hpay, hzero_tail, hnd,
      fun idx hidx => (hlt_i idx hidx).trans (Nat.lt_succ_self _), ?_⟩
    rw [hset_succ, Submodule.span_insert_eq_span (by rw [← hspan]; exact hvi), hspan]
  · have hlt_n : st.1.length < n := by omega
    simp only [hfull, ↓reduceIte]
    set v := basIn.getD i []
    set e_r := (List.range n).map (fun j => if j == st.1.length then 1 else 0)
    set r := reduce q st.1 (v, e_r)
    have hvi := hb i hi
    have he_r_eq : e_r = unitVec (List.range n) st.1.length := rfl
    have he_r_len : e_r.length = n := by simp [e_r]
    have he_r_lt : ∀ a ∈ e_r, a < q := unitVec_lt hq (List.range n) _
    have hrlen := length_reduce q st.1 hsh (v, e_r) hvi.1 he_r_len
    have hrlt := reduce_lt hqpos st.1 (v, e_r) hvi.2 he_r_lt
    obtain ⟨hspec1, hspec2⟩ := reduce_spec hq0 (basMap q basIn st.2) st.1 hsh hpay
      (v, e_r) hvi.1 he_r_len
    have hpiv := reduce_pivots hq0 st.1 hsh hech (v, e_r) hvi.1 he_r_len
    by_cases hp : pivotOf q r.1 < r.1.length
    · set p := pivotOf q r.1
      set c := invq (List.range q) q (r.1.getD p 0)
      have hne := pivotOf_spec hq0 r.1 hp
      have hc : ((c : ℕ) : ZMod q) * ((r.1.getD p 0 : ℕ) : ZMod q) = 1 := invq_spec hq _ hne
      have hv : toV q (smul q c r.1) = (c : ZMod q) • toV q r.1 := toV_smul hq0 _ _
      have hu : toV q (smul q c r.2) = (c : ZMod q) • toV q r.2 := toV_smul hq0 _ _
      set newRow : Row := (p, smul q c r.1, smul q c r.2)
      have hsh' : Shape n n (st.1 ++ [newRow]) := by
        intro row hrow
        rcases List.mem_append.1 hrow with h | h
        · exact hsh row h
        · simp only [List.mem_singleton] at h; subst h
          exact ⟨by rw [length_smul, hrlen.1], by rw [length_smul, hrlen.2], by rw [← hrlen.1]; exact hp⟩
      have hech' : Echelon q (st.1 ++ [newRow]) :=
        echelon_append q st.1 newRow hech (fun r' hr' => by
          have hr'0 : toV q r.1 r'.1 = 0 := hpiv r' hr'
          simp only [newRow]; rw [hv]; simp [hr'0])
          (by simp only [newRow]; rw [hv]; simp only [Pi.smul_apply, smul_eq_mul]; exact hc)
      have hnodup := echelon_pivots_nodup hq (st.1 ++ [newRow]) hsh' hech'
      have hent' : EntriesLt q (st.1 ++ [newRow]) := by
        intro row hrow
        rcases List.mem_append.1 hrow with h | h
        · exact hent row h
        · simp only [List.mem_singleton] at h; subst h
          exact ⟨smul_lt hqpos _ _, smul_lt hqpos _ _⟩
      have hok : okExtract q n basIn.length (st.1 ++ [newRow], st.2 ++ [i]) = true := by
        unfold okExtract
        rw [hblen]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_append,
          List.length_singleton, and_assoc]
        have hlen1 : st.1.length + 1 ≤ n := by simpa [List.length_append] using hnodup.2
        refine ⟨hlen1, by omega, fun row hrow => ?_, fun idx hidx => ?_⟩
        · have hs := hsh' row hrow
          have he := hent' row hrow
          exact ⟨hs.2.2.le, hs.1.le, hs.2.1.le, fun a ha => (he.1 a ha).le,
            fun a ha => (he.2 a ha).le⟩
        · rcases List.mem_append.1 hidx with h | h
          · exact (hlt_i idx h).le.trans hi.le
          · simp only [List.mem_singleton] at h; subst h; omega
      simp only [hp, ↓reduceIte, hok]
      have hzero_tail' : ∀ row ∈ st.1 ++ [newRow], ∀ j, (st.2 ++ [i]).length ≤ j →
          row.2.2.getD j 0 = 0 := by
        intro row hrow j hj
        simp only [List.length_append, List.length_singleton] at hj
        rcases List.mem_append.1 hrow with h | h
        · exact hzero_tail row h j (by omega)
        · simp only [List.mem_singleton] at h; subst h
          by_cases hjn : j < n
          · have her_j : e_r.getD j 0 = 0 := by
              rw [he_r_eq, unitVec_getD n st.1.length j hjn, if_neg (by omega)]
            have her_lt : e_r.getD j 0 < q := by omega
            have hr2_zero : r.2.getD j 0 = 0 := by
              have hpr := reduce_pay_preserves hqpos st.1 hsh j hjn
                (fun r' hr' => hzero_tail r' hr' j (by omega)) (v, e_r) hvi.1 he_r_len her_lt
              rw [hpr, her_j]
            rw [List.getD_eq_getElem newRow.2.2 0 (by simp only [newRow, length_smul]; rw [hrlen.2]; exact hjn)]
            simp only [newRow, smul, List.getElem_map, mulq, hq0, beq_iff_eq, ↓reduceIte]
            rw [← List.getD_eq_getElem r.2 0 (by rw [hrlen.2]; exact hjn), hr2_zero,
              Nat.mul_zero, Nat.zero_mod]
          · rw [List.getD_eq_default newRow.2.2 0 (by simp only [newRow, length_smul]; rw [hrlen.2]; omega)]
      have hpay' : PayOK (basMap q basIn (st.2 ++ [i])) (st.1 ++ [newRow]) := by
        intro row hrow
        rcases List.mem_append.1 hrow with h | h
        · rw [hpay row h]
          exact (basMap_append_of_zero basIn st.2 i _ (fun j hj => by
            rw [toV, hzero_tail row h j hj, Nat.cast_zero])).symm
        · simp only [List.mem_singleton] at h; subst h
          have hspec2' : toV q r.1 - basMap q basIn (st.2 ++ [i]) (toV q r.2) =
              toV q v - basMap q basIn (st.2 ++ [i]) (toV q e_r) := by
            have he_r_supp : ∀ j, st.2.length ≤ j → toV q r.2 j - toV q e_r j = 0 := by
              intro j hj
              by_cases hjn : j < n
              · have her_lt : e_r.getD j 0 < q := by
                  rw [he_r_eq, unitVec_getD n st.1.length j hjn]
                  split_ifs <;> omega
                have h1 : r.2.getD j 0 = e_r.getD j 0 :=
                  reduce_pay_preserves hqpos st.1 hsh j hjn
                    (fun r' hr' => hzero_tail r' hr' j (by omega)) (v, e_r) hvi.1 he_r_len her_lt
                simp only [toV, h1, sub_self]
              · rw [toV, toV, List.getD_eq_default r.2 0 (by rw [hrlen.2]; omega),
                  List.getD_eq_default e_r 0 (by rw [he_r_len]; omega), sub_self]
            have hdiff : basMap q basIn (st.2 ++ [i]) (toV q r.2 - toV q e_r) =
                basMap q basIn st.2 (toV q r.2 - toV q e_r) :=
              basMap_append_of_zero basIn st.2 i _ (fun j hj => by
                simpa using he_r_supp j hj)
            have hsub_eq : basMap q basIn (st.2 ++ [i]) (toV q r.2) -
                basMap q basIn (st.2 ++ [i]) (toV q e_r) =
                basMap q basIn st.2 (toV q r.2) - basMap q basIn st.2 (toV q e_r) := by
              rw [← map_sub, hdiff, map_sub]
            linear_combination hspec2 - hsub_eq
          have hb_uv : basMap q basIn (st.2 ++ [i]) (toV q e_r) = toV q v := by
            rw [he_r_eq, hlen_eq]
            exact basMap_unitVec_append basIn st.2 i (by omega)
          rw [hb_uv, sub_self] at hspec2'
          have hr_pay : toV q r.1 = basMap q basIn (st.2 ++ [i]) (toV q r.2) := sub_eq_zero.1 hspec2'
          simp only [newRow, hv, hu, map_smul, hr_pay]
      have hspan' : Submodule.span (ZMod q) (vecs q (st.1 ++ [newRow])) =
          Submodule.span (ZMod q) {w | ∃ idx < i + 1, w = toV q (basIn.getD idx [])} := by
        have hvecs_nr : vecs q [newRow] = {toV q (smul q c r.1)} := by
          ext w; simp [vecs, newRow]
        rw [vecs_append, Submodule.span_union, hvecs_nr, hset_succ, Set.insert_eq,
          Submodule.span_union, ← hspan, sup_comm (a := Submodule.span (ZMod q) {toV q v})]
        have hc0 : (c : ZMod q) ≠ 0 := by
          intro hc0
          rw [hc0, zero_mul] at hc
          have h10 : (1 : ZMod q) = 0 := hc.symm
          have _ : NeZero q := ⟨hq0⟩
          have hv1 := congrArg ZMod.val h10
          rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt (by omega : 1 < q)] at hv1
          omega
        have hv_eq : Submodule.span (ZMod q) (vecs q st.1) ⊔ Submodule.span (ZMod q) {toV q (smul q c r.1)} =
            Submodule.span (ZMod q) (vecs q st.1) ⊔ Submodule.span (ZMod q) {toV q r.1} := by
          congr 1
          rw [hv]
          apply le_antisymm
          · rw [Submodule.span_le, Set.singleton_subset_iff]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
          · refine Submodule.span_le.2 fun w hw => ?_
            rw [Set.mem_singleton_iff] at hw
            subst hw
            have hmem : (c : ZMod q)⁻¹ • ((c : ZMod q) • toV q r.1) ∈
                Submodule.span (ZMod q) {(c : ZMod q) • toV q r.1} :=
              Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
            rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at hmem
        rw [hv_eq, ← Submodule.span_union, ← Submodule.span_union]
        apply le_antisymm
        · rw [Submodule.span_le]
          intro w hw
          rcases hw with hw | hw
          · exact Submodule.subset_span (Set.mem_union_left _ hw)
          · simp only [Set.mem_singleton_iff] at hw; subst hw
            have := Submodule.sub_mem _ (Submodule.subset_span (Set.mem_union_right _ (Set.mem_singleton (toV q v))))
              (Submodule.span_mono Set.subset_union_left hspec1)
            simpa using this
        · rw [Submodule.span_le]
          intro w hw
          rcases hw with hw | hw
          · exact Submodule.subset_span (Set.mem_union_left _ hw)
          · simp only [Set.mem_singleton_iff] at hw; subst hw
            have hmem := Submodule.add_mem _ (Submodule.span_mono Set.subset_union_left hspec1)
              (Submodule.subset_span (Set.mem_union_right _ (Set.mem_singleton (toV q r.1))))
            change toV q v - toV q r.1 + toV q r.1 ∈ _ at hmem
            rwa [sub_add_cancel] at hmem
      refine ⟨by simp [hlen_eq], hnodup.2, hsh', hech', hent', hpay', hzero_tail', ?_, ?_, hspan'⟩
      · rw [List.nodup_append]
        refine ⟨hnd, List.nodup_singleton _, fun a ha b hb => ?_⟩
        simp only [List.mem_singleton] at hb; subst hb
        have := hlt_i a ha
        omega
      · intro idx hidx
        rcases List.mem_append.1 hidx with h | h
        · exact (hlt_i idx h).trans (Nat.lt_succ_self _)
        · simp only [List.mem_singleton] at h; subst h; omega
    · simp only [hp, ↓reduceIte, hok_st]
      have hz := pivotOf_none hq0 r.1 hp
      rw [hz, sub_zero] at hspec1
      refine ⟨hlen_eq, hle_n, hsh, hech, hent, hpay, hzero_tail, hnd,
        fun idx hidx => (hlt_i idx hidx).trans (Nat.lt_succ_self _), ?_⟩
      rw [hset_succ, Submodule.span_insert_eq_span (by rw [← hspan]; exact hspec1), hspan]

theorem extractBasis_inv {q n m L : ℕ} [Fact q.Prime] (hq : 2 ≤ q) (hmL : m ≤ L)
    (basIn : List (List ℕ)) (hblen : basIn.length = m)
    (hb : ∀ idx < m, (basIn.getD idx []).length = n ∧ ∀ a ∈ basIn.getD idx [], a < q) :
    ExtractInv q n basIn m (extractBasis (List.range L) (List.range q) (List.range n) q n basIn) := by
  have hmRange : (List.range L).take basIn.length = List.range m := by
    rw [hblen, List.take_range, min_eq_left hmL]
  have hprefix : ∀ t ≤ m,
      ExtractInv q n basIn t ((List.range t).foldl (extractBasisStep (List.range q) (List.range n) q n basIn) ([], [])) := by
    intro t ht
    induction t with
    | zero =>
      simp only [List.range_zero, List.foldl_nil]
      refine ⟨rfl, Nat.zero_le n, fun _ h => by simp at h, trivial, fun _ h => by simp at h,
        fun _ h => by simp at h, fun _ h => by simp at h, List.nodup_nil, fun _ h => by simp at h, ?_⟩
      have h1 : vecs q [] = ∅ := by ext x; simp [vecs]
      have h2 : {v : ℕ → ZMod q | ∃ idx < 0, v = toV q (basIn.getD idx [])} = ∅ := by ext x; simp
      rw [h1, h2]
    | succ t ih =>
      rw [List.range_succ, List.foldl_concat]
      exact extractBasisStep_preserves hq basIn hblen hb t (by omega) _ (ih (by omega))
  unfold extractBasis
  rw [hmRange]
  exact hprefix m le_rfl

def toFinV {q : ℕ} (n : ℕ) (v : List ℕ) : Fin n → ZMod q :=
  fun j => ((v.getD j.1 0 : ℕ) : ZMod q)

def ofFinV {q : ℕ} (n : ℕ) (u : Fin n → ZMod q) : ℕ → ZMod q :=
  fun j => if hj : j < n then u ⟨j, hj⟩ else 0

theorem toV_of_fin {q n : ℕ} (v : List ℕ) :
    (fun j : Fin n => toV q v j.1) = toFinV n v := rfl

theorem extractBasis_full_red_zero {q n : ℕ} (hq : 2 ≤ q) (B : List Row)
    (hsh : Shape n n B) (hech : Echelon q B) (hlen : B.length = n)
    (vList : List ℕ) (hvlen : vList.length = n) :
    toV q (reduce q B (vList, vzero (List.range n))).1 = 0 := by
  have hq0 : q ≠ 0 := by omega
  set red := reduce q B (vList, vzero (List.range n))
  have hred_len := length_reduce q B hsh (vList, vzero (List.range n)) hvlen (length_vzero_range n)
  have hpiv := reduce_pivots hq0 B hsh hech (vList, vzero (List.range n)) hvlen (length_vzero_range n)
  have hnd_piv := (echelon_pivots_nodup hq B hsh hech).1
  funext j
  by_cases hj : j < n
  · have hsub : (B.map Prod.fst).toFinset ⊆ Finset.range n := fun p hp =>
      Finset.mem_range.2 (by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hp)
        exact (hsh r hr).2.2)
    have hcard : (B.map Prod.fst).toFinset.card = (Finset.range n).card := by
      rw [List.toFinset_card_of_nodup hnd_piv, List.length_map, hlen, Finset.card_range]
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard])
    have hjmem : j ∈ (B.map Prod.fst).toFinset := by rw [heq]; exact Finset.mem_range.2 hj
    obtain ⟨r, hr, hrj⟩ := List.mem_map.1 (List.mem_toFinset.1 hjmem)
    rw [← hrj]
    exact hpiv r hr
  · rw [toV, List.getD_eq_default red.1 0 (by rw [hred_len.1]; omega), Nat.cast_zero]; rfl

private theorem finrank_map_span_vecs_le {q n : ℕ} [Fact q.Prime]
    (f : (ℕ → ZMod q) →ₗ[ZMod q] (Fin n → ZMod q)) (rows : List Row) :
    Module.finrank (ZMod q) (Submodule.map f (Submodule.span (ZMod q) (vecs q rows))) ≤ rows.length := by
  classical
  induction rows with
  | nil =>
    have h0 : vecs q [] = ∅ := by ext v; simp [vecs]
    rw [h0, Submodule.span_empty, Submodule.map_bot, finrank_bot, List.length_nil]
  | cons r rows ih =>
    rw [vecs_cons, Set.insert_eq, Submodule.span_union, Submodule.map_sup, Submodule.map_span,
      Set.image_singleton, List.length_cons]
    have h1 : Module.finrank (ZMod q) (Submodule.span (ZMod q) {f (toV q r.2.1)}) ≤ 1 := by
      have hc := finrank_span_le_card (R := ZMod q) ({f (toV q r.2.1)} : Set (Fin n → ZMod q))
      simpa using hc
    have h2 := Submodule.finrank_add_le_finrank_add_finrank
      (Submodule.span (ZMod q) {f (toV q r.2.1)})
      (Submodule.map f (Submodule.span (ZMod q) (vecs q rows)))
    omega

theorem extractBasis_ok {q n m L : ℕ} [Fact q.Prime] (hq : 2 ≤ q) (hmL : m ≤ L)
    (H : Fin m → Fin n → ZMod q) :
    let basIn := (List.finRange m).map (fun i => (List.finRange n).map (fun j => (H i j).val))
    (extractBasis (List.range L) (List.range q) (List.range n) q n basIn).2.length = n ↔
      Submodule.span (ZMod q) (Set.range H) = ⊤ := by
  classical
  have hq0 : q ≠ 0 := by omega
  have _ : NeZero q := ⟨hq0⟩
  intro basIn
  have hblen : basIn.length = m := by simp [basIn]
  have hb : ∀ idx < m, (basIn.getD idx []).length = n ∧ ∀ a ∈ basIn.getD idx [], a < q := by
    intro idx hidx
    have hget : basIn.getD idx [] = (List.finRange n).map (fun j => (H ⟨idx, hidx⟩ j).val) := by
      rw [List.getD_eq_getElem basIn [] (by rw [hblen]; exact hidx)]
      simp only [basIn, List.getElem_map, List.getElem_finRange]
      rfl
    rw [hget]
    refine ⟨by simp, fun a ha => ?_⟩
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha
    exact ZMod.val_lt _
  have hinv := extractBasis_inv hq hmL basIn hblen hb
  rcases hinv with ⟨hlen_eq, _, hsh, hech, _, hpay, _, _, _, hspan⟩
  set res := extractBasis (List.range L) (List.range q) (List.range n) q n basIn
  let resMap : (ℕ → ZMod q) →ₗ[ZMod q] (Fin n → ZMod q) :=
    { toFun := fun f j => f j.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hresMap_range : Set.range (fun idx : Fin m => toV q (basIn.getD idx.1 [])) =
      {v | ∃ idx < m, v = toV q (basIn.getD idx [])} := by
    ext v
    constructor
    · rintro ⟨idx, rfl⟩; exact ⟨idx.1, idx.2, rfl⟩
    · rintro ⟨idx, hidx, rfl⟩; exact ⟨⟨idx, hidx⟩, rfl⟩
  have hresMap_H : ∀ idx : Fin m, resMap (toV q (basIn.getD idx.1 [])) = H idx := by
    intro idx
    funext j
    have hget : basIn.getD idx.1 [] = (List.finRange n).map (fun j => (H idx j).val) := by
      rw [List.getD_eq_getElem basIn [] (by rw [hblen]; exact idx.2)]
      simp only [basIn, List.getElem_map, List.getElem_finRange]
      rfl
    simp only [resMap, LinearMap.coe_mk, AddHom.coe_mk, toV, hget]
    rw [List.getD_eq_getElem _ 0 (by simp [j.2]), List.getElem_map, List.getElem_finRange,
      ZMod.natCast_zmod_val]
    exact congrArg (H idx) (Fin.ext rfl)
  have hspan_fin : Submodule.span (ZMod q) (Set.range H) =
      Submodule.map resMap (Submodule.span (ZMod q) (vecs q res.1)) := by
    rw [hspan, ← hresMap_range, Submodule.map_span]
    congr 1
    ext u
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    constructor <;> rintro ⟨idx, rfl⟩ <;> exact ⟨idx, (hresMap_H idx).symm ▸ rfl⟩
  constructor
  · intro hlen_n
    rw [eq_top_iff]
    intro u _
    let vList := (List.finRange n).map (fun j => (u j).val)
    have hvList_len : vList.length = n := by simp [vList]
    have hred_zero := extractBasis_full_red_zero hq res.1 hsh hech (by omega) vList hvList_len
    have hsp1 := (reduce_spec hq0 (basMap q basIn res.2) res.1 hsh hpay
      (vList, vzero (List.range n)) hvList_len (length_vzero_range n)).1
    rw [hred_zero, sub_zero] at hsp1
    rw [hspan_fin]
    refine ⟨toV q vList, hsp1, ?_⟩
    funext j
    simp only [resMap, LinearMap.coe_mk, AddHom.coe_mk, toV, vList]
    rw [List.getD_eq_getElem _ 0 (by simp [j.2]), List.getElem_map, List.getElem_finRange,
      ZMod.natCast_zmod_val]
    exact congrArg u (Fin.ext rfl)
  · intro htop
    by_contra hne
    have hlt : res.1.length < n := by omega
    have htop_rank : Module.finrank (ZMod q) (Submodule.span (ZMod q) (Set.range H)) = n := by
      rw [htop, finrank_top, Module.finrank_fin_fun]
    have hle_rank := finrank_map_span_vecs_le resMap res.1
    rw [← hspan_fin, htop_rank] at hle_rank
    omega

noncomputable def basMapFin {q n m L : ℕ} (H : Fin m → Fin n → ZMod q) :
    (Fin n → ZMod q) →ₗ[ZMod q] (Fin n → ZMod q) :=
  let basIn := (List.finRange m).map (fun i => (List.finRange n).map (fun j => (H i j).val))
  let res := extractBasis (List.range L) (List.range q) (List.range n) q n basIn
  { toFun := fun w j => ∑ r : Fin n, w r * (if h : res.2.getD r.1 0 < m then H ⟨res.2.getD r.1 0, h⟩ j else 0)
    map_add' := fun w₁ w₂ => by
      funext j
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> ring
    map_smul' := fun s w => by
      funext j
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> ring }

private theorem basMapFin_surjective {q n m L : ℕ} [Fact q.Prime] (hq : 2 ≤ q) (hmL : m ≤ L)
    (H : Fin m → Fin n → ZMod q)
    (htop : Submodule.span (ZMod q) (Set.range H) = ⊤) :
    Function.Surjective (basMapFin (q := q) (L := L) H) := by
  let basIn := (List.finRange m).map (fun i => (List.finRange n).map (fun j => (H i j).val))
  let res := extractBasis (List.range L) (List.range q) (List.range n) q n basIn
  have hblen : basIn.length = m := by simp [basIn]
  have hb : ∀ idx < m, (basIn.getD idx []).length = n ∧ ∀ a ∈ basIn.getD idx [], a < q := by
    intro idx hidx
    have hget : basIn.getD idx [] = (List.finRange n).map (fun j => (H ⟨idx, hidx⟩ j).val) := by
      rw [List.getD_eq_getElem basIn [] (by rw [hblen]; exact hidx)]
      simp only [basIn, List.getElem_map, List.getElem_finRange]
      rfl
    rw [hget]
    refine ⟨by simp, fun a ha => ?_⟩
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha
    exact ZMod.val_lt _
  have hinv := extractBasis_inv hq hmL basIn hblen hb
  rcases hinv with ⟨hlen_eq, _, hsh, hech, _, hpay, _, _, hlt_m, _⟩
  have hlen_n : res.2.length = n := (extractBasis_ok hq hmL H).2 htop
  have hlen_1 : res.1.length = n := hlen_eq.trans hlen_n
  intro u
  let vList := (List.finRange n).map (fun j => (u j).val)
  let wList := applyInvBasis (List.range n) q res.1 vList
  refine ⟨toFinV n wList, ?_⟩
  have hq0 : q ≠ 0 := by omega
  have _ : NeZero q := ⟨hq0⟩
  have hvList_len : vList.length = n := by simp [vList]
  set red := reduce q res.1 (vList, vzero (List.range n))
  have hred_len := length_reduce q res.1 hsh (vList, vzero (List.range n)) hvList_len (length_vzero_range n)
  have hred_zero := extractBasis_full_red_zero hq res.1 hsh hech hlen_1 vList hvList_len
  have hsp2 := (reduce_spec hq0 (basMap q basIn res.2) res.1 hsh hpay
    (vList, vzero (List.range n)) hvList_len (length_vzero_range n)).2
  rw [hred_zero, toV_vzero, map_zero, sub_zero, zero_sub] at hsp2
  have hneg_map : toV q wList = - toV q red.2 := by
    funext r
    by_cases hr : r < n
    · simp only [wList, applyInvBasis, toV]
      rw [List.getD_eq_getElem _ 0 (by simp [hr]), List.getElem_map, List.getElem_range]
      exact cast_negq hq0 _
    · rw [Pi.neg_apply, toV, toV,
        List.getD_eq_default wList 0 (by simp [wList, applyInvBasis]; omega),
        List.getD_eq_default red.2 0 (by rw [hred_len.2]; omega),
        Nat.cast_zero, neg_zero]
  have hbas_eq : basMap q basIn res.2 (toV q wList) = toV q vList := by
    rw [hneg_map, map_neg, hsp2]
  funext j
  have hfj := congrFun hbas_eq j.1
  simp only [basMap, LinearMap.coe_mk, AddHom.coe_mk, hlen_n] at hfj
  have hlhs : basMapFin (q := q) (L := L) H (toFinV n wList) j =
      ∑ r ∈ Finset.range n, toV q wList r * toV q (basIn.getD (res.2.getD r 0) []) j.1 := by
    simp only [basMapFin, LinearMap.coe_mk, AddHom.coe_mk, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hidx_m : res.2.getD r.1 0 < m := by
      apply hlt_m
      rw [List.getD_eq_getElem res.2 0 (by rw [hlen_n]; exact r.2)]
      exact List.getElem_mem _
    have hget : basIn.getD (res.2.getD r.1 0) [] =
        (List.finRange n).map (fun j' => (H ⟨res.2.getD r.1 0, hidx_m⟩ j').val) := by
      rw [List.getD_eq_getElem basIn [] (by rw [hblen]; exact hidx_m)]
      simp only [basIn, List.getElem_map, List.getElem_finRange]
      rfl
    have htoV : toV q (basIn.getD (res.2.getD r.1 0) []) j.1 = H ⟨res.2.getD r.1 0, hidx_m⟩ j := by
      simp only [toV, hget]
      rw [List.getD_eq_getElem _ 0 (by simp [j.2]), List.getElem_map, List.getElem_finRange,
        ZMod.natCast_zmod_val]
      exact congrArg (H ⟨res.2.getD r.1 0, hidx_m⟩) (Fin.ext rfl)
    rw [dif_pos (by exact hidx_m), htoV]
    rfl
  rw [hlhs, hfj]
  simp only [toV, vList]
  rw [List.getD_eq_getElem _ 0 (by simp [j.2]), List.getElem_map, List.getElem_finRange,
    ZMod.natCast_zmod_val]
  exact congrArg u (Fin.ext rfl)

noncomputable def basEquiv {q n m L : ℕ} [Fact q.Prime] (hq : 2 ≤ q) (hmL : m ≤ L)
    (H : Fin m → Fin n → ZMod q)
    (htop : Submodule.span (ZMod q) (Set.range H) = ⊤) :
    (Fin n → ZMod q) ≃ₗ[ZMod q] (Fin n → ZMod q) :=
  LinearEquiv.ofBijective (basMapFin (q := q) (L := L) H)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (rfl : Module.finrank (ZMod q) (Fin n → ZMod q) = _)).2
      (basMapFin_surjective hq hmL H htop),
      basMapFin_surjective hq hmL H htop⟩

theorem applyInvBasis_equiv {q n m L : ℕ} [Fact q.Prime] (hq : 2 ≤ q) (hmL : m ≤ L)
    (H : Fin m → Fin n → ZMod q)
    (htop : Submodule.span (ZMod q) (Set.range H) = ⊤)
    (vList : List ℕ) (hvlen : vList.length = n) :
    let basIn := (List.finRange m).map (fun i => (List.finRange n).map (fun j => (H i j).val))
    let E_bas := (extractBasis (List.range L) (List.range q) (List.range n) q n basIn).1
    let res := applyInvBasis (List.range n) q E_bas vList
    res.length = n ∧ (∀ a ∈ res, a < q) ∧
    toFinV n res = (basEquiv hq hmL H htop).symm (toFinV n vList) := by
  have hq0 : q ≠ 0 := by omega
  have hqpos : 0 < q := by omega
  have _ : NeZero q := ⟨hq0⟩
  intro basIn E_bas res
  have hblen : basIn.length = m := by simp [basIn]
  have hb : ∀ idx < m, (basIn.getD idx []).length = n ∧ ∀ a ∈ basIn.getD idx [], a < q := by
    intro idx hidx
    have hget : basIn.getD idx [] = (List.finRange n).map (fun j => (H ⟨idx, hidx⟩ j).val) := by
      rw [List.getD_eq_getElem basIn [] (by rw [hblen]; exact hidx)]
      simp only [basIn, List.getElem_map, List.getElem_finRange]
      rfl
    rw [hget]
    refine ⟨by simp, fun a ha => ?_⟩
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha
    exact ZMod.val_lt _
  have hinv := extractBasis_inv hq hmL basIn hblen hb
  rcases hinv with ⟨hlen_eq, _, hsh, hech, _, hpay, _, _, hlt_m, _⟩
  set ex := extractBasis (List.range L) (List.range q) (List.range n) q n basIn
  have hlen_n : ex.2.length = n := (extractBasis_ok hq hmL H).2 htop
  have hlen_1 : E_bas.length = n := hlen_eq.trans hlen_n
  refine ⟨by simp [res, applyInvBasis], fun a ha => ?_, ?_⟩
  · simp only [res, applyInvBasis, List.mem_map] at ha
    obtain ⟨r, _, rfl⟩ := ha
    exact negq_lt hqpos _
  · apply (basEquiv hq hmL H htop).injective
    rw [LinearEquiv.apply_symm_apply]
    set red := reduce q E_bas (vList, vzero (List.range n))
    have hred_len := length_reduce q E_bas hsh (vList, vzero (List.range n)) hvlen (length_vzero_range n)
    have hred_zero := extractBasis_full_red_zero hq E_bas hsh hech hlen_1 vList hvlen
    have hsp2 := (reduce_spec hq0 (basMap q basIn ex.2) E_bas hsh hpay
      (vList, vzero (List.range n)) hvlen (length_vzero_range n)).2
    rw [hred_zero, toV_vzero, map_zero, sub_zero, zero_sub] at hsp2
    have hneg_map : toV q res = - toV q red.2 := by
      funext r
      by_cases hr : r < n
      · simp only [res, applyInvBasis, toV]
        rw [List.getD_eq_getElem _ 0 (by simp [hr]), List.getElem_map, List.getElem_range]
        exact cast_negq hq0 _
      · rw [Pi.neg_apply, toV, toV,
          List.getD_eq_default res 0 (by simp [res, applyInvBasis]; omega),
          List.getD_eq_default red.2 0 (by rw [hred_len.2]; omega),
          Nat.cast_zero, neg_zero]
    have hbas_eq : basMap q basIn ex.2 (toV q res) = toV q vList := by
      rw [hneg_map, map_neg, hsp2]
    funext j
    have hfj := congrFun hbas_eq j.1
    simp only [basMap, LinearMap.coe_mk, AddHom.coe_mk, hlen_n] at hfj
    have hlhs : (basEquiv hq hmL H htop) (toFinV n res) j =
        ∑ r ∈ Finset.range n, toV q res r * toV q (basIn.getD (ex.2.getD r 0) []) j.1 := by
      change basMapFin (q := q) (L := L) H (toFinV n res) j = _
      simp only [basMapFin, LinearMap.coe_mk, AddHom.coe_mk, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hidx_m : ex.2.getD r.1 0 < m := by
        apply hlt_m
        rw [List.getD_eq_getElem ex.2 0 (by rw [hlen_n]; exact r.2)]
        exact List.getElem_mem _
      have hget : basIn.getD (ex.2.getD r.1 0) [] =
          (List.finRange n).map (fun j' => (H ⟨ex.2.getD r.1 0, hidx_m⟩ j').val) := by
        rw [List.getD_eq_getElem basIn [] (by rw [hblen]; exact hidx_m)]
        simp only [basIn, List.getElem_map, List.getElem_finRange]
        rfl
      have htoV : toV q (basIn.getD (ex.2.getD r.1 0) []) j.1 = H ⟨ex.2.getD r.1 0, hidx_m⟩ j := by
        simp only [toV, hget]
        rw [List.getD_eq_getElem _ 0 (by simp [j.2]), List.getElem_map, List.getElem_finRange,
          ZMod.natCast_zmod_val]
        exact congrArg (H ⟨ex.2.getD r.1 0, hidx_m⟩) (Fin.ext rfl)
      rw [dif_pos (by exact hidx_m), htoV]
      rfl
    rw [hlhs, hfj]
    rfl

/-! ### `findANontrivDep` (Lemma 4.3, `r = 1`) -/

abbrev DepBasisState := List Row × List ℕ

def okFindBasis (q D E : ℕ) (st : DepBasisState) : Bool :=
  (st.1.length ≤ D) &&
  st.1.all (fun row =>
    row.1 ≤ D && row.2.1.length ≤ D && row.2.2.length ≤ E &&
    row.2.1.all (· ≤ q) && row.2.2.all (· ≤ q)) &&
  (st.2.length ≤ E) && st.2.all (· ≤ E)

def depBasisStep (allRange qRange : List ℕ) (q D : ℕ) (V : List (List ℕ))
    (st : DepBasisState) (idx : ℕ) : DepBasisState :=
  let eRange := allRange.take V.length
  let e_idx := eRange.map (fun j => if j == idx then 1 else 0)
  let v_idx := V.getD idx []
  let r := reduce q st.1 (v_idx, e_idx)
  let p := pivotOf q r.1
  let next :=
    if p < r.1.length then
      let c := invq qRange q (r.1.getD p 0)
      (st.1 ++ [(p, smul q c r.1, smul q c r.2)], st.2)
    else
      (st.1, st.2 ++ [idx])
  if okFindBasis q D V.length next then next else ([], [])

def findANontrivDep (allRange qRange : List ℕ) (q D : ℕ) (V : List (List ℕ)) (reps : List ℕ) : List ℕ :=
  let eRange := allRange.take V.length
  let dRange := allRange.take D
  let kRange := allRange.take reps.length
  let st := eRange.foldl (depBasisStep allRange qRange q D V) ([], [])
  let E_bas := st.1
  let ext := st.2.take reps.length
  let u := kRange.foldl (fun acc r =>
    vadd q acc (smul q (reps.getD r 0) (V.getD (ext.getD r 0) []))) (vzero dRange)
  let alphaInit := eRange.map (fun j =>
    let pos := ext.findIdx (fun x => x == j)
    if pos < ext.length then reps.getD pos 0 else 0)
  (reduce q E_bas (u, alphaInit)).2

def FindBasisInv (q D E : ℕ) (V : List (List ℕ)) (t : ℕ) (st : DepBasisState) : Prop :=
  st.1.length + st.2.length = t ∧
  Shape D E st.1 ∧ Echelon q st.1 ∧ EntriesLt q st.1 ∧
  PayOK (W_linearMap q E V) st.1 ∧
  st.2.Nodup ∧ (∀ j ∈ st.2, j < t) ∧
  (∀ r ∈ st.1, ∀ j ∈ st.2, r.2.2.getD j 0 = 0) ∧
  (∀ r ∈ st.1, ∀ j, t ≤ j → r.2.2.getD j 0 = 0) ∧
  (∀ j ∈ st.2, toV q (V.getD j []) ∈ Submodule.span (ZMod q) (vecs q st.1))

theorem depBasisStep_preserves {q D E L : ℕ} [Fact q.Prime] (hq : 2 ≤ q) (hqL : q ≤ L) (hEL : E ≤ L)
    (V : List (List ℕ)) (hVlen : V.length = E)
    (hV : ∀ idx < E, (V.getD idx []).length = D ∧ ∀ a ∈ V.getD idx [], a < q)
    (idx : ℕ) (hidx : idx < E) (st : DepBasisState) (hst : FindBasisInv q D E V idx st) :
    FindBasisInv q D E V (idx + 1) (depBasisStep (List.range L) (List.range q) q D V st idx) := by
  have hq0 : q ≠ 0 := by omega
  have hqpos : 0 < q := by omega
  rcases hst with ⟨hcard, hsh, hech, hent, hpay, hnd, hlt_idx, hzero_ext, hzero_tail, hspan_ext⟩
  have heRange : (List.range L).take V.length = List.range E := by
    rw [hVlen, List.take_range, min_eq_left hEL]
  have hqRange : (List.range L).take q = List.range q := by
    rw [List.take_range, min_eq_left hqL]
  set e_idx := (List.range E).map (fun j => if j == idx then 1 else 0)
  set v_idx := V.getD idx []
  set r := reduce q st.1 (v_idx, e_idx)
  have hv := hV idx hidx
  have he_idx_eq : e_idx = unitVec (List.range E) idx := rfl
  have he_len : e_idx.length = E := by simp [e_idx]
  have he_lt : ∀ a ∈ e_idx, a < q := unitVec_lt hq (List.range E) _
  have hrlen := length_reduce q st.1 hsh (v_idx, e_idx) hv.1 he_len
  have hrlt := reduce_lt hqpos st.1 (v_idx, e_idx) hv.2 he_lt
  obtain ⟨hspec1, hspec2⟩ := reduce_spec hq0 (W_linearMap q E V) st.1 hsh hpay
    (v_idx, e_idx) hv.1 he_len
  have hv_pay : toV q v_idx = W_linearMap q E V (toV q e_idx) :=
    (W_linearMap_basis V idx hidx).symm
  have hr_pay : toV q r.1 = W_linearMap q E V (toV q r.2) := by
    rw [hv_pay, sub_self] at hspec2
    exact sub_eq_zero.1 hspec2
  have hpiv := reduce_pivots hq0 st.1 hsh hech (v_idx, e_idx) hv.1 he_len
  by_cases hp : pivotOf q r.1 < r.1.length
  · set p := pivotOf q r.1
    set c := invq (List.range q) q (r.1.getD p 0)
    have hne := pivotOf_spec hq0 r.1 hp
    have hc : ((c : ℕ) : ZMod q) * ((r.1.getD p 0 : ℕ) : ZMod q) = 1 := invq_spec hq _ hne
    have hv1 : toV q (smul q c r.1) = (c : ZMod q) • toV q r.1 := toV_smul hq0 _ _
    have hu1 : toV q (smul q c r.2) = (c : ZMod q) • toV q r.2 := toV_smul hq0 _ _
    set newRow : Row := (p, smul q c r.1, smul q c r.2)
    have hsh' : Shape D E (st.1 ++ [newRow]) := by
      intro row hrow
      rcases List.mem_append.1 hrow with h | h
      · exact hsh row h
      · simp only [List.mem_singleton] at h; subst h
        exact ⟨by rw [length_smul, hrlen.1], by rw [length_smul, hrlen.2], by rw [← hrlen.1]; exact hp⟩
    have hech' : Echelon q (st.1 ++ [newRow]) :=
      echelon_append q st.1 newRow hech (fun r' hr' => by
        have hr'0 : toV q r.1 r'.1 = 0 := hpiv r' hr'
        simp only [newRow]; rw [hv1]; simp [hr'0])
        (by simp only [newRow]; rw [hv1]; simp only [Pi.smul_apply, smul_eq_mul]; exact hc)
    have hnodup := echelon_pivots_nodup hq (st.1 ++ [newRow]) hsh' hech'
    have hent' : EntriesLt q (st.1 ++ [newRow]) := by
      intro row hrow
      rcases List.mem_append.1 hrow with h | h
      · exact hent row h
      · simp only [List.mem_singleton] at h; subst h
        exact ⟨smul_lt hqpos _ _, smul_lt hqpos _ _⟩
    have hok : okFindBasis q D V.length (st.1 ++ [newRow], st.2) = true := by
      unfold okFindBasis
      rw [hVlen]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]
      refine ⟨hnodup.2, fun row hrow => ?_, ?_, fun j hj => (hlt_idx j hj).le.trans hidx.le⟩
      · have hs := hsh' row hrow
        have he := hent' row hrow
        exact ⟨hs.2.2.le, hs.1.le, hs.2.1.le, fun a ha => (he.1 a ha).le,
          fun a ha => (he.2 a ha).le⟩
      · have : st.2.length ≤ idx := by omega
        omega
    have hstep : depBasisStep (List.range L) (List.range q) q D V st idx = (st.1 ++ [newRow], st.2) := by
      unfold depBasisStep
      rw [heRange]
      have hite : (if p < r.1.length then (st.1 ++ [newRow], st.2) else (st.1, st.2 ++ [idx])) =
          (st.1 ++ [newRow], st.2) := if_pos hp
      change (if okFindBasis q D V.length
          (if p < r.1.length then (st.1 ++ [newRow], st.2) else (st.1, st.2 ++ [idx]))
        then if p < r.1.length then (st.1 ++ [newRow], st.2) else (st.1, st.2 ++ [idx])
        else ([], [])) = (st.1 ++ [newRow], st.2)
      rw [hite]
      exact if_pos hok
    rw [hstep]
    have hzero_ext' : ∀ row ∈ st.1 ++ [newRow], ∀ j ∈ st.2, row.2.2.getD j 0 = 0 := by
      intro row hrow j hj
      rcases List.mem_append.1 hrow with h | h
      · exact hzero_ext row h j hj
      · simp only [List.mem_singleton] at h; subst h
        have hjE : j < E := (hlt_idx j hj).trans hidx
        have he_j : e_idx.getD j 0 = 0 := by
          rw [he_idx_eq, unitVec_getD E idx j hjE, if_neg (by have := hlt_idx j hj; omega)]
        have he_j_lt : e_idx.getD j 0 < q := by rw [he_j]; exact hqpos
        have hr2_zero : r.2.getD j 0 = 0 := by
          have hpr := reduce_pay_preserves hqpos st.1 hsh j hjE
            (fun r' hr' => hzero_ext r' hr' j hj) (v_idx, e_idx) hv.1 he_len he_j_lt
          rw [hpr, he_j]
        rw [List.getD_eq_getElem newRow.2.2 0 (by simp only [newRow, length_smul]; rw [hrlen.2]; exact hjE)]
        simp only [newRow, smul, List.getElem_map, mulq, hq0, beq_iff_eq, ↓reduceIte]
        rw [← List.getD_eq_getElem r.2 0 (by rw [hrlen.2]; exact hjE), hr2_zero, Nat.mul_zero, Nat.zero_mod]
    have hzero_tail' : ∀ row ∈ st.1 ++ [newRow], ∀ j, idx + 1 ≤ j → row.2.2.getD j 0 = 0 := by
      intro row hrow j hj
      rcases List.mem_append.1 hrow with h | h
      · exact hzero_tail row h j (by omega)
      · simp only [List.mem_singleton] at h; subst h
        by_cases hjE : j < E
        · have he_j : e_idx.getD j 0 = 0 := by
            rw [he_idx_eq, unitVec_getD E idx j hjE, if_neg (by omega)]
          have he_j_lt : e_idx.getD j 0 < q := by rw [he_j]; exact hqpos
          have hr2_zero : r.2.getD j 0 = 0 := by
            have hpr := reduce_pay_preserves hqpos st.1 hsh j hjE
              (fun r' hr' => hzero_tail r' hr' j (by omega)) (v_idx, e_idx) hv.1 he_len he_j_lt
            rw [hpr, he_j]
          rw [List.getD_eq_getElem newRow.2.2 0 (by simp only [newRow, length_smul]; rw [hrlen.2]; exact hjE)]
          simp only [newRow, smul, List.getElem_map, mulq, hq0, beq_iff_eq, ↓reduceIte]
          rw [← List.getD_eq_getElem r.2 0 (by rw [hrlen.2]; exact hjE), hr2_zero, Nat.mul_zero, Nat.zero_mod]
        · rw [List.getD_eq_default newRow.2.2 0 (by simp only [newRow, length_smul]; rw [hrlen.2]; omega)]
    refine ⟨by simp only [List.length_append, List.length_singleton]; omega, hsh', hech', hent', ?_, hnd,
      fun j hj => (hlt_idx j hj).trans (Nat.lt_succ_self _), hzero_ext', hzero_tail', ?_⟩
    · intro row hrow
      rcases List.mem_append.1 hrow with h | h
      · exact hpay row h
      · simp only [List.mem_singleton] at h; subst h
        simp only [newRow, hv1, hu1, map_smul, hr_pay]
    · intro j hj
      exact Submodule.span_mono (fun w hw => by
        obtain ⟨r', hr', rfl⟩ := hw
        exact ⟨r', List.mem_append_left _ hr', rfl⟩)
        (hspan_ext j hj)
  · have hnodup_st := echelon_pivots_nodup hq st.1 hsh hech
    have hok : okFindBasis q D V.length (st.1, st.2 ++ [idx]) = true := by
      unfold okFindBasis
      rw [hVlen]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_append,
        List.length_singleton, and_assoc]
      refine ⟨hnodup_st.2, fun row hrow => ?_, by omega, fun j hj => ?_⟩
      · have hs := hsh row hrow
        have he := hent row hrow
        exact ⟨hs.2.2.le, hs.1.le, hs.2.1.le, fun a ha => (he.1 a ha).le,
          fun a ha => (he.2 a ha).le⟩
      · rcases List.mem_append.1 hj with h | h
        · exact (hlt_idx j h).le.trans hidx.le
        · simp only [List.mem_singleton] at h; subst h; exact hidx.le
    have hstep : depBasisStep (List.range L) (List.range q) q D V st idx = (st.1, st.2 ++ [idx]) := by
      unfold depBasisStep
      rw [heRange]
      set p := pivotOf q r.1
      have hite : (if p < r.1.length then (st.1 ++ [(p, smul q (invq (List.range q) q (r.1.getD p 0)) r.1,
          smul q (invq (List.range q) q (r.1.getD p 0)) r.2)], st.2) else (st.1, st.2 ++ [idx])) =
          (st.1, st.2 ++ [idx]) := if_neg hp
      change (if okFindBasis q D V.length
          (if p < r.1.length then (st.1 ++ [(p, smul q (invq (List.range q) q (r.1.getD p 0)) r.1,
            smul q (invq (List.range q) q (r.1.getD p 0)) r.2)], st.2) else (st.1, st.2 ++ [idx]))
        then if p < r.1.length then (st.1 ++ [(p, smul q (invq (List.range q) q (r.1.getD p 0)) r.1,
            smul q (invq (List.range q) q (r.1.getD p 0)) r.2)], st.2) else (st.1, st.2 ++ [idx])
        else ([], [])) = (st.1, st.2 ++ [idx])
      rw [hite]
      exact if_pos hok
    rw [hstep]
    have hz := pivotOf_none hq0 r.1 hp
    rw [hz, sub_zero] at hspec1
    refine ⟨by simp only [List.length_append, List.length_singleton]; omega, hsh, hech, hent, hpay, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      exact ⟨hnd, List.nodup_singleton _, fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb; have := hlt_idx a ha; omega⟩
    · intro j hj
      rcases List.mem_append.1 hj with h | h
      · exact (hlt_idx j h).trans (Nat.lt_succ_self _)
      · simp only [List.mem_singleton] at h; subst h; exact Nat.lt_succ_self _
    · intro row hrow j hj
      rcases List.mem_append.1 hj with h | h
      · exact hzero_ext row hrow j h
      · simp only [List.mem_singleton] at h; subst h; exact hzero_tail row hrow j le_rfl
    · intro row hrow j hj
      exact hzero_tail row hrow j (by omega)
    · intro j hj
      rcases List.mem_append.1 hj with h | h
      · exact hspan_ext j h
      · simp only [List.mem_singleton] at h; subst h; exact hspec1

theorem findANontrivDep_spec {q D E k L : ℕ} [Fact q.Prime] (hq : 2 ≤ q)
    (hqL : q ≤ L) (hEL : E ≤ L) (hDk : D + k ≤ E)
    (V : List (List ℕ)) (hVlen : V.length = E)
    (hV : ∀ idx < E, (V.getD idx []).length = D ∧ ∀ a ∈ V.getD idx [], a < q)
    (reps : List ℕ) (hreps_len : reps.length = k) (hreps_lt : ∀ r ∈ reps, r < q) :
    let alpha := findANontrivDep (List.range L) (List.range q) q D V reps
    alpha.length = E ∧ (∀ a ∈ alpha, a < q) ∧
    (∀ j < D, ∑ idx ∈ Finset.range E, ((alpha.getD idx 0 : ℕ) : ZMod q) * toV q (V.getD idx []) j = 0) ∧
    (∃ ext : List ℕ, ext.length = k ∧ ext.Nodup ∧ (∀ idx ∈ ext, idx < E) ∧
      ∀ r < k, alpha.getD (ext.getD r 0) 0 = reps.getD r 0) := by
  have hq0 : q ≠ 0 := by omega
  have hqpos : 0 < q := by omega
  have hDL : D ≤ L := by omega
  have hkL : k ≤ L := by omega
  have heRange : (List.range L).take V.length = List.range E := by
    rw [hVlen, List.take_range, min_eq_left hEL]
  have hdRange : (List.range L).take D = List.range D := by
    rw [List.take_range, min_eq_left hDL]
  have hkRange : (List.range L).take reps.length = List.range k := by
    rw [hreps_len, List.take_range, min_eq_left hkL]
  have hprefix : ∀ t ≤ E,
      FindBasisInv q D E V t ((List.range t).foldl (depBasisStep (List.range L) (List.range q) q D V) ([], [])) := by
    intro t ht
    induction t with
    | zero =>
      exact ⟨rfl, fun _ h => by simp at h, trivial, fun _ h => by simp at h,
        fun _ h => by simp at h, List.nodup_nil, fun _ h => by simp at h,
        fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩
    | succ t ih =>
      rw [List.range_succ, List.foldl_concat]
      exact depBasisStep_preserves hq hqL hEL V hVlen hV t (by omega) _ (ih (by omega))
  have hfinal := hprefix E le_rfl
  set st := (List.range E).foldl (depBasisStep (List.range L) (List.range q) q D V) ([], [])
  rcases hfinal with ⟨hcard, hsh, hech, hent, hpay, hnd, hlt_E, hzero_ext, _, hspan_ext⟩
  have hEbas_le : st.1.length ≤ D := (echelon_pivots_nodup hq st.1 hsh hech).2
  have hext_len_ge : k ≤ st.2.length := by omega
  set ext := st.2.take reps.length
  have hext_len : ext.length = k := by simp [ext, hreps_len, hext_len_ge]
  have hext_nd : ext.Nodup := hnd.sublist (List.take_sublist _ _)
  have hext_lt : ∀ idx ∈ ext, idx < E := fun idx hidx =>
    hlt_E idx (List.mem_of_mem_take hidx)
  set u := (List.range k).foldl (fun acc r =>
    vadd q acc (smul q (reps.getD r 0) (V.getD (ext.getD r 0) []))) (vzero (List.range D))
  have hu_spec : u.length = D ∧ (∀ a ∈ u, a < q) ∧
      toV q u = ∑ r ∈ Finset.range k, ((reps.getD r 0 : ℕ) : ZMod q) • toV q (V.getD (ext.getD r 0) []) := by
    have hgen : ∀ t ≤ k,
        let ut := (List.range t).foldl (fun acc r =>
          vadd q acc (smul q (reps.getD r 0) (V.getD (ext.getD r 0) []))) (vzero (List.range D))
        ut.length = D ∧ (∀ a ∈ ut, a < q) ∧
        toV q ut = ∑ r ∈ Finset.range t, ((reps.getD r 0 : ℕ) : ZMod q) • toV q (V.getD (ext.getD r 0) []) := by
      intro t ht
      induction t with
      | zero =>
        refine ⟨length_vzero_range D, vzero_lt hqpos _, ?_⟩
        simp [toV_vzero]
      | succ t ih =>
        obtain ⟨ih_len, ih_lt, ih_toV⟩ := ih (by omega)
        rw [List.range_succ, List.foldl_concat, Finset.sum_range_succ]
        set ut := (List.range t).foldl (fun acc r =>
          vadd q acc (smul q (reps.getD r 0) (V.getD (ext.getD r 0) []))) (vzero (List.range D))
        have hext_t : ext.getD t 0 < E := by
          apply hext_lt
          rw [List.getD_eq_getElem ext 0 (by rw [hext_len]; omega)]
          exact List.getElem_mem _
        have hVt := hV (ext.getD t 0) hext_t
        have hsm_len : (smul q (reps.getD t 0) (V.getD (ext.getD t 0) [])).length = D := by
          rw [length_smul, hVt.1]
        refine ⟨by rw [length_vadd _ _ _ (by rw [ih_len, hsm_len]), ih_len],
          vadd_lt hqpos _ _, ?_⟩
        rw [toV_vadd hq0 _ _ (by rw [ih_len, hsm_len]), ih_toV, toV_smul hq0]
    exact hgen k le_rfl
  set alphaInit := (List.range E).map (fun j =>
    let pos := ext.findIdx (fun x => x == j)
    if pos < ext.length then reps.getD pos 0 else 0)
  have haInit_len : alphaInit.length = E := by simp [alphaInit]
  have haInit_lt : ∀ a ∈ alphaInit, a < q := by
    intro a ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha
    dsimp only
    split_ifs with hp
    · apply hreps_lt
      rw [List.getD_eq_getElem reps 0 (by rw [hreps_len, ← hext_len]; exact hp)]
      exact List.getElem_mem _
    · exact hqpos
  have haInit_ext : ∀ r < k, alphaInit.getD (ext.getD r 0) 0 = reps.getD r 0 := by
    intro r hr
    have hxr_lt : ext.getD r 0 < E := by
      apply hext_lt
      rw [List.getD_eq_getElem ext 0 (by rw [hext_len]; exact hr)]
      exact List.getElem_mem _
    have hpos : ext.findIdx (fun x => x == ext.getD r 0) = r :=
      findIdx_eq_of_nodup hext_nd (by rw [hext_len]; exact hr)
    rw [List.getD_eq_getElem alphaInit 0 (by rw [haInit_len]; exact hxr_lt)]
    simp only [alphaInit, List.getElem_map, List.getElem_range]
    rw [hpos, hext_len, if_pos hr]
  have haInit_nonext : ∀ j < E, j ∉ ext → alphaInit.getD j 0 = 0 := by
    intro j hj hnot
    have hpos : ext.findIdx (fun x => x == j) = ext.length := by
      rw [List.findIdx_eq_length]
      intro x hx
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro heq; subst heq; exact hnot hx
    rw [List.getD_eq_getElem alphaInit 0 (by rw [haInit_len]; exact hj)]
    simp only [alphaInit, List.getElem_map, List.getElem_range]
    rw [hpos, if_neg (lt_irrefl _)]
  have hL_aInit : W_linearMap q E V (toV q alphaInit) = toV q u := by
    rw [hu_spec.2.2]
    funext j
    simp only [W_linearMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hsplit : ∑ idx ∈ Finset.range E, toV q alphaInit idx * toV q (V.getD idx []) j =
        ∑ idx ∈ ext.toFinset, toV q alphaInit idx * toV q (V.getD idx []) j := by
      rw [← Finset.sum_subset (fun idx hidx => Finset.mem_range.2 (hext_lt idx (List.mem_toFinset.1 hidx)))]
      intro idx hidx hnot
      rw [Finset.mem_range] at hidx
      rw [List.mem_toFinset] at hnot
      rw [toV, haInit_nonext idx hidx hnot, Nat.cast_zero, zero_mul]
    rw [hsplit]
    symm
    refine Finset.sum_bij (fun r _ => ext.getD r 0) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_range] at hr
      rw [List.mem_toFinset, List.getD_eq_getElem ext 0 (by rw [hext_len]; exact hr)]
      exact List.getElem_mem _
    · intro r₁ hr₁ r₂ hr₂ heq
      rw [Finset.mem_range] at hr₁ hr₂
      rw [List.getD_eq_getElem ext 0 (by rw [hext_len]; exact hr₁),
        List.getD_eq_getElem ext 0 (by rw [hext_len]; exact hr₂)] at heq
      exact (List.Nodup.getElem_inj_iff hext_nd).1 heq
    · intro idx hidx
      rw [List.mem_toFinset] at hidx
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 hidx
      refine ⟨r, Finset.mem_range.2 (by rw [← hext_len]; exact hr), ?_⟩
      exact List.getD_eq_getElem ext 0 hr
    · intro r hr
      rw [Finset.mem_range] at hr
      dsimp only [toV]
      rw [haInit_ext r hr]
  have hu_span : toV q u ∈ Submodule.span (ZMod q) (vecs q st.1) := by
    rw [hu_spec.2.2]
    refine Submodule.sum_mem _ fun r hr => Submodule.smul_mem _ _ ?_
    rw [Finset.mem_range] at hr
    apply hspan_ext
    rw [List.getD_eq_getElem ext 0 (by rw [hext_len]; exact hr)]
    exact List.mem_of_mem_take (List.getElem_mem _)
  set red := reduce q st.1 (u, alphaInit)
  have hred_len := length_reduce q st.1 hsh (u, alphaInit) hu_spec.1 haInit_len
  have hred_lt := reduce_lt hqpos st.1 (u, alphaInit) hu_spec.2.1 haInit_lt
  have hred1_zero : toV q red.1 = 0 :=
    reduce_in_span_eq_zero hq0 st.1 hsh hech (W_linearMap q E V) hpay (u, alphaInit)
      hu_spec.1 haInit_len hu_span
  have hred2_zero : W_linearMap q E V (toV q red.2) = 0 := by
    have h2 := (reduce_spec hq0 (W_linearMap q E V) st.1 hsh hpay (u, alphaInit) hu_spec.1 haInit_len).2
    rw [hred1_zero, hL_aInit, sub_self, zero_sub, neg_eq_zero] at h2
    exact h2
  have halpha_eq : findANontrivDep (List.range L) (List.range q) q D V reps = red.2 := by
    unfold findANontrivDep
    rw [heRange, hdRange, hkRange]
  rw [halpha_eq]
  refine ⟨hred_len.2, hred_lt.2, fun j _ => congrFun hred2_zero j, ext, hext_len, hext_nd, hext_lt, ?_⟩
  intro r hr
  have hxr_lt : ext.getD r 0 < E := by
    apply hext_lt
    rw [List.getD_eq_getElem ext 0 (by rw [hext_len]; exact hr)]
    exact List.getElem_mem _
  have hxr_mem : ext.getD r 0 ∈ st.2 := by
    rw [List.getD_eq_getElem ext 0 (by rw [hext_len]; exact hr)]
    exact List.mem_of_mem_take (List.getElem_mem _)
  have ha_lt : alphaInit.getD (ext.getD r 0) 0 < q := by
    rw [haInit_ext r hr]
    apply hreps_lt
    rw [List.getD_eq_getElem reps 0 (by rw [hreps_len]; exact hr)]
    exact List.getElem_mem _
  have hpres := reduce_pay_preserves hqpos st.1 hsh (ext.getD r 0) hxr_lt
    (fun row hrow => hzero_ext row hrow _ hxr_mem) (u, alphaInit) hu_spec.1 haInit_len ha_lt
  rw [hpres, haInit_ext r hr]

end Echelon

/-! ## 3. `q = 3` Solver (`solveQ3`) -/

section SolveQ3

def solveQ3 (allRange qRange nRange : List ℕ) (n : ℕ) (H : List (List ℕ)) : List ℕ :=
  let np1 := n + 1
  let bRange := allRange.take np1
  let blocks := bRange.map (fun b =>
    let W := bRange.map (fun i => H.getD (b * np1 + i) [])
    let dep := findDep allRange qRange 3 W
    let P := (bRange.filter (fun i => dep.getD i 0 == 1)).map (fun i => b * np1 + i)
    let N := (bRange.filter (fun i => dep.getD i 0 == 2)).map (fun i => b * np1 + i)
    (P, N))
  let emptyP := blocks.findIdx (fun pn => pn.1.isEmpty)
  if emptyP < blocks.length then
    (blocks.getD emptyP ([], [])).2
  else
    let emptyN := blocks.findIdx (fun pn => pn.2.isEmpty)
    if emptyN < blocks.length then
      (blocks.getD emptyN ([], [])).1
    else
      let U := blocks.map (fun pn => vsum 3 nRange (pn.1.map (fun idx => H.getD idx [])))
      let beta := findDep allRange qRange 3 U
      bRange.flatMap (fun b =>
        let pn := blocks.getD b ([], [])
        let c := beta.getD b 0
        if c == 1 then pn.1
        else if c == 2 then pn.1 ++ pn.2
        else [])

theorem solveQ3_correct {n m L : ℕ} (_hn : 1 ≤ n) (hm : (n + 1) ^ 2 ≤ m)
    (hmL : m ≤ L) (h3L : 3 ≤ L) (h : Fin m → Fin n → ZMod 3) :
    let H := (List.finRange m).map (fun i => (List.finRange n).map (fun j => (h i j).val))
    let sel := solveQ3 (List.range L) (List.range 3) (List.range n) n H
    sel.Nodup ∧ (∀ i ∈ sel, i < m) ∧ sel ≠ [] ∧
    (∀ j : Fin n, ∑ i ∈ sel.toFinset, (if hi : i < m then h ⟨i, hi⟩ j else 0) = 0) := by
  intro H sel
  have h3prime : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hnp1_sq : (n + 1) * (n + 1) ≤ m := by rw [← sq]; exact hm
  have hnp1L : n + 1 ≤ L := by
    have : n + 1 ≤ (n + 1) * (n + 1) := Nat.le_mul_self _
    omega
  have hnL : n ≤ L := by omega
  have hbRange : (List.range L).take (n + 1) = List.range (n + 1) := by
    rw [List.take_range, min_eq_left hnp1L]
  have hnRange : (List.range L).take n = List.range n := by
    rw [List.take_range, min_eq_left hnL]
  have hH_spec : ∀ idx < m, (H.getD idx []).length = n ∧ ∀ a ∈ H.getD idx [], a < 3 := by
    intro idx hidx
    have hget : H.getD idx [] = (List.finRange n).map (fun j => (h ⟨idx, hidx⟩ j).val) := by
      rw [List.getD_eq_getElem H [] (by simp [H, hidx])]
      simp only [H, List.getElem_map, List.getElem_finRange]
      rfl
    rw [hget]
    refine ⟨by simp, fun a ha => ?_⟩
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha
    exact ZMod.val_lt _
  have hH_toV : ∀ idx (hidx : idx < m) (j : Fin n),
      toV 3 (H.getD idx []) j.1 = h ⟨idx, hidx⟩ j := by
    intro idx hidx j
    have hget : H.getD idx [] = (List.finRange n).map (fun j' => (h ⟨idx, hidx⟩ j').val) := by
      rw [List.getD_eq_getElem H [] (by simp [H, hidx])]
      simp only [H, List.getElem_map, List.getElem_finRange]
      rfl
    simp only [toV, hget]
    rw [List.getD_eq_getElem _ 0 (by simp [j.2]), List.getElem_map, List.getElem_finRange,
      ZMod.natCast_zmod_val]
    exact congrArg (h ⟨idx, hidx⟩) (Fin.ext rfl)
  let blocks := (List.range (n + 1)).map (fun b =>
    let W := (List.range (n + 1)).map (fun i => H.getD (b * (n + 1) + i) [])
    let dep := findDep (List.range L) (List.range 3) 3 W
    let P := ((List.range (n + 1)).filter (fun i => dep.getD i 0 == 1)).map (fun i => b * (n + 1) + i)
    let N := ((List.range (n + 1)).filter (fun i => dep.getD i 0 == 2)).map (fun i => b * (n + 1) + i)
    (P, N))
  have hblocks_len : blocks.length = n + 1 := by simp [blocks]
  have hblk_spec : ∀ b < n + 1,
      let pn := blocks.getD b ([], [])
      pn.1.Nodup ∧ pn.2.Nodup ∧ List.Disjoint pn.1 pn.2 ∧
      (∀ x ∈ pn.1, b * (n + 1) ≤ x ∧ x < (b + 1) * (n + 1)) ∧
      (∀ x ∈ pn.2, b * (n + 1) ≤ x ∧ x < (b + 1) * (n + 1)) ∧
      (pn.1 ≠ [] ∨ pn.2 ≠ []) ∧
      (∀ j : Fin n,
        ∑ x ∈ pn.1.toFinset, (if hx : x < m then h ⟨x, hx⟩ j else 0) +
        (2 : ZMod 3) * ∑ x ∈ pn.2.toFinset, (if hx : x < m then h ⟨x, hx⟩ j else 0) = 0) := by
    intro b hb
    set W := (List.range (n + 1)).map (fun i => H.getD (b * (n + 1) + i) [])
    set dep := findDep (List.range L) (List.range 3) 3 W
    have hWlen : W.length = n + 1 := by simp [W]
    have hWspec : ∀ i < n + 1, (W.getD i []).length = n ∧ ∀ a ∈ W.getD i [], a < 3 := by
      intro i hi
      have hidx : b * (n + 1) + i < m := by
        calc b * (n + 1) + i < b * (n + 1) + (n + 1) := by omega
          _ = (b + 1) * (n + 1) := by ring
          _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right _ hb
          _ ≤ m := hnp1_sq
      have hWi : W.getD i [] = H.getD (b * (n + 1) + i) [] := by
        rw [List.getD_eq_getElem W [] (by rw [hWlen]; exact hi)]
        simp only [W, List.getElem_map, List.getElem_range]
      rw [hWi]
      exact hH_spec _ hidx
    have hfd := findDep_spec (by omega : 3 ≤ 3) h3L hnp1L (by omega : n < n + 1) W hWlen hWspec
    rcases hfd with ⟨hdeplen, hdeplt, hdep_sum, k₀, hk0_lt, hk0_eq⟩
    change dep.getD k₀ 0 = 1 at hk0_eq
    have hpn_eq : blocks.getD b ([], []) =
        (((List.range (n + 1)).filter (fun i => dep.getD i 0 == 1)).map (fun i => b * (n + 1) + i),
         ((List.range (n + 1)).filter (fun i => dep.getD i 0 == 2)).map (fun i => b * (n + 1) + i)) := by
      rw [List.getD_eq_getElem blocks ([], []) (by rw [hblocks_len]; exact hb)]
      simp only [blocks, List.getElem_map, List.getElem_range]
      rfl
    rw [hpn_eq]
    set P := ((List.range (n + 1)).filter (fun i => dep.getD i 0 == 1)).map (fun i => b * (n + 1) + i)
    set N := ((List.range (n + 1)).filter (fun i => dep.getD i 0 == 2)).map (fun i => b * (n + 1) + i)
    have hPnd : P.Nodup :=
      (List.nodup_range.filter _).map (fun x y hxy => Nat.add_left_cancel hxy)
    have hNnd : N.Nodup :=
      (List.nodup_range.filter _).map (fun x y hxy => Nat.add_left_cancel hxy)
    have hDisj : List.Disjoint P N := by
      intro x hxP hxN
      obtain ⟨i₁, hi₁, rfl⟩ := List.mem_map.1 hxP
      obtain ⟨i₂, hi₂, heq⟩ := List.mem_map.1 hxN
      have h12 : i₁ = i₂ := Nat.add_left_cancel heq.symm
      subst h12
      rw [List.mem_filter, beq_iff_eq] at hi₁ hi₂
      omega
    have hPbd : ∀ x ∈ P, b * (n + 1) ≤ x ∧ x < (b + 1) * (n + 1) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      rw [List.mem_filter, List.mem_range] at hi
      exact ⟨by omega, by rw [Nat.succ_mul]; omega⟩
    have hNbd : ∀ x ∈ N, b * (n + 1) ≤ x ∧ x < (b + 1) * (n + 1) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      rw [List.mem_filter, List.mem_range] at hi
      exact ⟨by omega, by rw [Nat.succ_mul]; omega⟩
    have hne : P ≠ [] ∨ N ≠ [] := by
      left
      apply List.ne_nil_of_mem (a := b * (n + 1) + k₀)
      exact List.mem_map.2 ⟨k₀, List.mem_filter.2 ⟨List.mem_range.2 hk0_lt, by rw [hk0_eq]; decide⟩, rfl⟩
    have hsum : ∀ j : Fin n,
        ∑ x ∈ P.toFinset, (if hx : x < m then h ⟨x, hx⟩ j else 0) +
        (2 : ZMod 3) * ∑ x ∈ N.toFinset, (if hx : x < m then h ⟨x, hx⟩ j else 0) = 0 := by
      intro j
      have hsum_P : ∑ x ∈ P.toFinset, (if hx : x < m then h ⟨x, hx⟩ j else 0) =
          ∑ i ∈ ((List.range (n + 1)).filter (fun i => dep.getD i 0 == 1)).toFinset,
            toV 3 (W.getD i []) j.1 := by
        refine Finset.sum_bij (fun x _ => x - b * (n + 1)) ?_ ?_ ?_ ?_
        · intro x hx
          rw [List.mem_toFinset] at hx ⊢
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
          simpa using hi
        · intro x₁ hx₁ x₂ hx₂ heq
          rw [List.mem_toFinset] at hx₁ hx₂
          have h1 := (hPbd x₁ hx₁).1
          have h2 := (hPbd x₂ hx₂).1
          omega
        · intro i hi
          rw [List.mem_toFinset] at hi
          refine ⟨b * (n + 1) + i, List.mem_toFinset.2 (List.mem_map.2 ⟨i, hi, rfl⟩), by omega⟩
        · intro x hx
          rw [List.mem_toFinset] at hx
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
          rw [List.mem_filter, List.mem_range] at hi
          have hxm : b * (n + 1) + i < m := by
            calc b * (n + 1) + i < b * (n + 1) + (n + 1) := by omega
              _ = (b + 1) * (n + 1) := by ring
              _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right _ hb
              _ ≤ m := hnp1_sq
          have hWi : W.getD i [] = H.getD (b * (n + 1) + i) [] := by
            rw [List.getD_eq_getElem W [] (by rw [hWlen]; exact hi.1)]
            simp only [W, List.getElem_map, List.getElem_range]
          simp only [hxm, ↓reduceDIte, Nat.add_sub_cancel_left, hWi]
          exact (hH_toV _ hxm j).symm
      have hsum_N : ∑ x ∈ N.toFinset, (if hx : x < m then h ⟨x, hx⟩ j else 0) =
          ∑ i ∈ ((List.range (n + 1)).filter (fun i => dep.getD i 0 == 2)).toFinset,
            toV 3 (W.getD i []) j.1 := by
        refine Finset.sum_bij (fun x _ => x - b * (n + 1)) ?_ ?_ ?_ ?_
        · intro x hx
          rw [List.mem_toFinset] at hx ⊢
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
          simpa using hi
        · intro x₁ hx₁ x₂ hx₂ heq
          rw [List.mem_toFinset] at hx₁ hx₂
          have h1 := (hNbd x₁ hx₁).1
          have h2 := (hNbd x₂ hx₂).1
          omega
        · intro i hi
          rw [List.mem_toFinset] at hi
          refine ⟨b * (n + 1) + i, List.mem_toFinset.2 (List.mem_map.2 ⟨i, hi, rfl⟩), by omega⟩
        · intro x hx
          rw [List.mem_toFinset] at hx
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
          rw [List.mem_filter, List.mem_range] at hi
          have hxm : b * (n + 1) + i < m := by
            calc b * (n + 1) + i < b * (n + 1) + (n + 1) := by omega
              _ = (b + 1) * (n + 1) := by ring
              _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right _ hb
              _ ≤ m := hnp1_sq
          have hWi : W.getD i [] = H.getD (b * (n + 1) + i) [] := by
            rw [List.getD_eq_getElem W [] (by rw [hWlen]; exact hi.1)]
            simp only [W, List.getElem_map, List.getElem_range]
          simp only [hxm, ↓reduceDIte, Nat.add_sub_cancel_left, hWi]
          exact (hH_toV _ hxm j).symm
      rw [hsum_P, hsum_N]
      have hds := hdep_sum j.1 j.2
      rw [← hds]
      have hsplit_sum :
          ∑ i ∈ Finset.range (n + 1), ((dep.getD i 0 : ℕ) : ZMod 3) * toV 3 (W.getD i []) j.1 =
          ∑ i ∈ ((List.range (n + 1)).filter (fun i => dep.getD i 0 == 1)).toFinset,
            toV 3 (W.getD i []) j.1 +
          (2 : ZMod 3) * ∑ i ∈ ((List.range (n + 1)).filter (fun i => dep.getD i 0 == 2)).toFinset,
            toV 3 (W.getD i []) j.1 := by
        rw [Finset.mul_sum]
        have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun i => dep.getD i 0 = 1)
          (fun i => ((dep.getD i 0 : ℕ) : ZMod 3) * toV 3 (W.getD i []) j.1)).symm
        rw [hpart]
        have h1 : ∑ i ∈ (Finset.range (n + 1)).filter (fun i => dep.getD i 0 = 1),
            ((dep.getD i 0 : ℕ) : ZMod 3) * toV 3 (W.getD i []) j.1 =
            ∑ i ∈ ((List.range (n + 1)).filter (fun i => dep.getD i 0 == 1)).toFinset,
              toV 3 (W.getD i []) j.1 := by
          refine Finset.sum_congr (by ext i; simp [beq_iff_eq]) fun i hi => ?_
          rw [List.mem_toFinset, List.mem_filter, beq_iff_eq] at hi
          rw [hi.2, Nat.cast_one, one_mul]
        have h2 : ∑ i ∈ (Finset.range (n + 1)).filter (fun i => ¬ dep.getD i 0 = 1),
            ((dep.getD i 0 : ℕ) : ZMod 3) * toV 3 (W.getD i []) j.1 =
            ∑ i ∈ ((List.range (n + 1)).filter (fun i => dep.getD i 0 == 2)).toFinset,
              (2 : ZMod 3) * toV 3 (W.getD i []) j.1 := by
          have hsub : ((List.range (n + 1)).filter (fun i => dep.getD i 0 == 2)).toFinset ⊆
              (Finset.range (n + 1)).filter (fun i => ¬ dep.getD i 0 = 1) := by
            intro i hi
            simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq,
              Finset.mem_filter, Finset.mem_range] at hi ⊢
            exact ⟨hi.1, by omega⟩
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun i hi => ?_
            simp only [List.mem_toFinset, List.mem_filter, beq_iff_eq] at hi
            rw [hi.2]; rfl
          · intro i hi hnot
            simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset,
              List.mem_filter, List.mem_range, beq_iff_eq, not_and] at hi hnot
            have hlt3 : dep.getD i 0 < 3 := by
              rw [List.getD_eq_getElem dep 0 (by rw [hdeplen]; exact hi.1)]
              exact hdeplt _ (List.getElem_mem _)
            have hne2 : dep.getD i 0 ≠ 2 := hnot hi.1
            have h0 : dep.getD i 0 = 0 := by omega
            rw [h0, Nat.cast_zero, zero_mul]
        rw [h1, h2]
      exact hsplit_sum.symm
    exact ⟨hPnd, hNnd, hDisj, hPbd, hNbd, hne, hsum⟩
  have hsel_eq : sel =
      let emptyP := blocks.findIdx (fun pn => pn.1.isEmpty)
      if emptyP < blocks.length then
        (blocks.getD emptyP ([], [])).2
      else
        let emptyN := blocks.findIdx (fun pn => pn.2.isEmpty)
        if emptyN < blocks.length then
          (blocks.getD emptyN ([], [])).1
        else
          let U := blocks.map (fun pn => vsum 3 (List.range n) (pn.1.map (fun idx => H.getD idx [])))
          let beta := findDep (List.range L) (List.range 3) 3 U
          (List.range (n + 1)).flatMap (fun b =>
            let pn := blocks.getD b ([], [])
            let c := beta.getD b 0
            if c == 1 then pn.1
            else if c == 2 then pn.1 ++ pn.2
            else []) := by
    dsimp only [sel]
    unfold solveQ3
    dsimp only
    rw [hbRange]
  rw [hsel_eq]
  dsimp only
  split_ifs with hPemp hNemp
  · have hb_lt : blocks.findIdx (fun pn => pn.1.isEmpty) < n + 1 := by rwa [← hblocks_len]
    have hs := hblk_spec _ hb_lt
    have hemp : (blocks.getD (blocks.findIdx (fun pn => pn.1.isEmpty)) ([], [])).1 = [] := by
      have hg := List.findIdx_getElem (w := hPemp)
      rw [List.getD_eq_getElem blocks ([], []) hPemp]
      simpa using hg
    refine ⟨hs.2.1, fun x hx => ?_, ?_, fun j => ?_⟩
    · have hbd := hs.2.2.2.2.1 x hx
      calc x < (blocks.findIdx (fun pn => pn.1.isEmpty) + 1) * (n + 1) := hbd.2
        _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right _ hb_lt
        _ ≤ m := hnp1_sq
    · rcases hs.2.2.2.2.2.1 with h | h
      · exact absurd hemp h
      · exact h
    · have hsum := hs.2.2.2.2.2.2 j
      rw [hemp, List.toFinset_nil, Finset.sum_empty, zero_add] at hsum
      have h2ne : (2 : ZMod 3) ≠ 0 := by
        intro heq
        have h2c : ((2 : ℕ) : ZMod 3) = ((0 : ℕ) : ZMod 3) := by simpa using heq
        have hv := congrArg ZMod.val h2c
        rw [ZMod.val_natCast_of_lt (by omega : 2 < 3), ZMod.val_natCast_of_lt (by omega : 0 < 3)] at hv
        omega
      exact (mul_eq_zero.1 hsum).resolve_left h2ne
  · have hb_lt : blocks.findIdx (fun pn => pn.2.isEmpty) < n + 1 := by rwa [← hblocks_len]
    have hs := hblk_spec _ hb_lt
    have hemp : (blocks.getD (blocks.findIdx (fun pn => pn.2.isEmpty)) ([], [])).2 = [] := by
      have hg := List.findIdx_getElem (w := hNemp)
      rw [List.getD_eq_getElem blocks ([], []) hNemp]
      simpa using hg
    refine ⟨hs.1, fun x hx => ?_, ?_, fun j => ?_⟩
    · have hbd := hs.2.2.2.1 x hx
      calc x < (blocks.findIdx (fun pn => pn.2.isEmpty) + 1) * (n + 1) := hbd.2
        _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right _ hb_lt
        _ ≤ m := hnp1_sq
    · rcases hs.2.2.2.2.2.1 with h | h
      · exact h
      · exact absurd hemp h
    · have hsum := hs.2.2.2.2.2.2 j
      rw [hemp, List.toFinset_nil, Finset.sum_empty, mul_zero, add_zero] at hsum
      exact hsum
  · have hPne : ∀ b < n + 1, (blocks.getD b ([], [])).1 ≠ [] := by
      intro b hb hemp
      have hlt : b < blocks.length := by rw [hblocks_len]; exact hb
      have hex : ∃ pn ∈ blocks, pn.1.isEmpty = true :=
        ⟨blocks[b], List.getElem_mem hlt, by rw [← List.getD_eq_getElem blocks ([], []) hlt, hemp]; rfl⟩
      have hfind := List.findIdx_lt_length.2 hex
      omega
    set U := blocks.map (fun pn => vsum 3 (List.range n) (pn.1.map (fun idx => H.getD idx [])))
    set beta := findDep (List.range L) (List.range 3) 3 U
    have hUlen : U.length = n + 1 := by simp [U, hblocks_len]
    have hUspec : ∀ b < n + 1, (U.getD b []).length = n ∧ (∀ a ∈ U.getD b [], a < 3) ∧
        (∀ j : Fin n, toV 3 (U.getD b []) j.1 =
          ∑ x ∈ (blocks.getD b ([], [])).1.toFinset, (if hx : x < m then h ⟨x, hx⟩ j else 0)) := by
      intro b hb
      have hs := hblk_spec b hb
      have hUb : U.getD b [] = vsum 3 (List.range n)
          ((blocks.getD b ([], [])).1.map (fun idx => H.getD idx [])) := by
        rw [List.getD_eq_getElem U [] (by rw [hUlen]; exact hb)]
        simp only [U, List.getElem_map, List.getD_eq_getElem blocks ([], []) (by rw [hblocks_len]; exact hb)]
      rw [hUb]
      have hvs : ∀ v ∈ (blocks.getD b ([], [])).1.map (fun idx => H.getD idx []),
          v.length = n ∧ ∀ a ∈ v, a < 3 := by
        intro v hv
        obtain ⟨idx, hidx, rfl⟩ := List.mem_map.1 hv
        have hidx_m : idx < m := by
          have := (hs.2.2.2.1 idx hidx).2
          calc idx < (b + 1) * (n + 1) := this
            _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right _ hb
            _ ≤ m := hnp1_sq
        exact hH_spec idx hidx_m
      have hvs_spec := vsum_spec (by omega : 0 < 3) _ hvs
      refine ⟨hvs_spec.1, hvs_spec.2.1, fun j => ?_⟩
      have hj := congrFun hvs_spec.2.2 j.1
      rw [hj, List.map_map]
      have hnd := hs.1
      have hsub := hs.2.2.2.1
      generalize (blocks.getD b ([], [])).1 = pb at hnd hsub ⊢
      clear * - hnd hsub hH_toV hb hnp1_sq
      induction pb with
      | nil => simp
      | cons x xs ih =>
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.sum_cons, Pi.add_apply, List.toFinset_cons,
          Finset.sum_insert (by simpa using hnd.1)]
        have hxm : x < m := calc x < (b + 1) * (n + 1) := (hsub x List.mem_cons_self).2
          _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right _ hb
          _ ≤ m := hnp1_sq
        simp only [Function.comp_apply, hxm, ↓reduceDIte]
        rw [hH_toV x hxm j]
        congr 1
        exact ih hnd.2 (fun y hy => hsub y (List.mem_cons_of_mem _ hy))
    have hfd := findDep_spec (by omega : 3 ≤ 3) h3L hnp1L (by omega : n < n + 1) U hUlen
      (fun b hb => ⟨(hUspec b hb).1, (hUspec b hb).2.1⟩)
    rcases hfd with ⟨hbetalen, hbetalt, hbeta_sum, b₀, hb0_lt, hb0_eq⟩
    change beta.getD b₀ 0 = 1 at hb0_eq
    set f : ℕ → List ℕ := fun b =>
      let pn := blocks.getD b ([], [])
      let c := beta.getD b 0
      if c == 1 then pn.1 else if c == 2 then pn.1 ++ pn.2 else []
    have hpiece_nd : ∀ b ∈ List.range (n + 1), (f b).Nodup := by
      intro b hb
      rw [List.mem_range] at hb
      have hs := hblk_spec b hb
      dsimp only [f]
      split_ifs
      · exact hs.1
      · rw [List.nodup_append]; exact ⟨hs.1, hs.2.1, fun a ha b' hb' heq => hs.2.2.1 ha (heq ▸ hb')⟩
      · exact List.nodup_nil
    have hpiece_bd : ∀ b < n + 1, ∀ x ∈ f b, b * (n + 1) ≤ x ∧ x < (b + 1) * (n + 1) := by
      intro b hb x hx
      have hs := hblk_spec b hb
      dsimp only [f] at hx
      split_ifs at hx
      · exact hs.2.2.2.1 x hx
      · rcases List.mem_append.1 hx with h | h
        · exact hs.2.2.2.1 x h
        · exact hs.2.2.2.2.1 x h
      · simp at hx
    have hnd_all : ((List.range (n + 1)).flatMap f).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨hpiece_nd, List.nodup_range.imp_of_mem fun {b₁ b₂} hb₁ hb₂ hne x hx₁ hx₂ => ?_⟩
      rw [List.mem_range] at hb₁ hb₂
      have h1 := hpiece_bd _ hb₁ x hx₁
      have h2 := hpiece_bd _ hb₂ x hx₂
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : (b₁ + 1) * (n + 1) ≤ b₂ * (n + 1) := Nat.mul_le_mul_right _ hlt
        omega
      · have : (b₂ + 1) * (n + 1) ≤ b₁ * (n + 1) := Nat.mul_le_mul_right _ hlt
        omega
    refine ⟨hnd_all, fun x hx => ?_, ?_, fun j => ?_⟩
    · obtain ⟨b, hb, hxf⟩ := List.mem_flatMap.1 hx
      rw [List.mem_range] at hb
      have hbd := hpiece_bd b hb x hxf
      calc x < (b + 1) * (n + 1) := hbd.2
        _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right _ hb
        _ ≤ m := hnp1_sq
    · obtain ⟨x0, hx0⟩ := List.exists_mem_of_ne_nil _ (hPne b₀ hb0_lt)
      apply List.ne_nil_of_mem (a := x0)
      rw [List.mem_flatMap]
      refine ⟨b₀, List.mem_range.2 hb0_lt, ?_⟩
      dsimp only [f]
      rw [if_pos (by rw [hb0_eq]; decide)]
      exact hx0
    · have htoF : ((List.range (n + 1)).flatMap f).toFinset =
          (Finset.range (n + 1)).biUnion (fun b => (f b).toFinset) := by
        ext x; simp [List.mem_flatMap]
      rw [htoF, Finset.sum_biUnion]
      · have hterm : ∀ b ∈ Finset.range (n + 1),
            ∑ x ∈ (f b).toFinset, (if hx : x < m then h ⟨x, hx⟩ j else 0) =
            ((beta.getD b 0 : ℕ) : ZMod 3) * toV 3 (U.getD b []) j.1 := by
          intro b hb
          rw [Finset.mem_range] at hb
          have hs := hblk_spec b hb
          have hu := (hUspec b hb).2.2 j
          dsimp only [f]
          have hblt : beta.getD b 0 < 3 := by
            rw [List.getD_eq_getElem beta 0 (by rw [hbetalen]; exact hb)]
            exact hbetalt _ (List.getElem_mem _)
          by_cases hc1 : beta.getD b 0 = 1
          · rw [if_pos (by rw [hc1]; decide), hc1, Nat.cast_one, one_mul, hu]
          · by_cases hc2 : beta.getD b 0 = 2
            · rw [if_neg (by rw [beq_iff_eq]; exact hc1), if_pos (by rw [hc2]; decide),
                hc2, Nat.cast_ofNat]
              rw [List.toFinset_append, Finset.sum_union (by
                rw [Finset.disjoint_left]
                intro x hx1 hx2
                rw [List.mem_toFinset] at hx1 hx2
                exact hs.2.2.1 hx1 hx2)]
              have hPN := hs.2.2.2.2.2.2 j
              have hPsum : ∑ x ∈ (blocks.getD b ([], [])).1.toFinset, (if hx : x < m then h ⟨x, hx⟩ j else 0) =
                  toV 3 (U.getD b []) j.1 := hu.symm
              have hNsum : ∑ x ∈ (blocks.getD b ([], [])).2.toFinset, (if hx : x < m then h ⟨x, hx⟩ j else 0) =
                  toV 3 (U.getD b []) j.1 := by
                have h4 : (2 : ZMod 3) * 2 = 1 := by
                  apply ZMod.val_injective
                  change (((2 * 2 : ℕ) : ZMod 3)).val = (((1 : ℕ) : ZMod 3)).val
                  rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega : 1 < 3)]
                have h30 : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
                have h5 : (2 : ZMod 3) * (toV 3 (U.getD b []) j.1) +
                    (2 : ZMod 3) * (2 : ZMod 3) * ∑ x ∈ (blocks.getD b ([], [])).2.toFinset,
                    (if hx : x < m then h ⟨x, hx⟩ j else 0) = 0 := by
                  rw [hPsum] at hPN
                  linear_combination (2 : ZMod 3) * hPN
                rw [h4, one_mul] at h5
                linear_combination h5 - (toV 3 (U.getD b []) j.1) * h30
              rw [hPsum, hNsum]
              ring
            · have hc0 : beta.getD b 0 = 0 := by omega
              rw [if_neg (by rw [beq_iff_eq]; exact hc1), if_neg (by rw [beq_iff_eq]; exact hc2),
                hc0, Nat.cast_zero, zero_mul, List.toFinset_nil, Finset.sum_empty]
        rw [Finset.sum_congr rfl hterm]
        exact hbeta_sum j.1 j.2
      · intro b₁ hb₁ b₂ hb₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rw [Finset.coe_range, Set.mem_Iio] at hb₁ hb₂
        rw [List.mem_toFinset] at hx₁ hx₂
        have h1 := hpiece_bd b₁ hb₁ x hx₁
        have h2 := hpiece_bd b₂ hb₂ x hx₂
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have : (b₁ + 1) * (n + 1) ≤ b₂ * (n + 1) := Nat.mul_le_mul_right _ hlt
          omega
        · have : (b₂ + 1) * (n + 1) ≤ b₁ * (n + 1) := Nat.mul_le_mul_right _ hlt
          omega

end SolveQ3

/-! ## 4. Proposition 5.3 DP (`subsetSumDP`) -/

section SubsetSumDP

def okDP (q m : ℕ) (dp : List (Bool × List ℕ)) : Bool :=
  (dp.length ≤ q) && dp.all (fun e => e.2.length ≤ m && e.2.all (· ≤ m))

def dpStep (qRange : List ℕ) (q m : ℕ) (dp : List (Bool × List ℕ)) (jb : ℕ × ℕ) :
    List (Bool × List ℕ) :=
  let j := jb.1
  let beta := jb.2
  let next := qRange.map (fun r =>
    let cur := dp.getD r (false, [])
    if cur.1 then cur
    else
      let prevIdx := if q == 0 then 0 else (r + q - beta % q) % q
      let prev := dp.getD prevIdx (false, [])
      if prev.1 then (true, prev.2 ++ [j])
      else (false, []))
  if okDP q m next then next else []

def subsetSumDP (qRange : List ℕ) (q : ℕ) (betas : List ℕ) : List (Bool × List ℕ) :=
  let dp0 := qRange.map (fun r => (r == 0, []))
  ((List.range betas.length).zip betas).foldl (dpStep qRange q betas.length) dp0

def DPInv (q _m t : ℕ) (betas : List ℕ) (dp : List (Bool × List ℕ)) : Prop :=
  dp.length = q ∧
  dp.getD 0 (false, []) = (true, []) ∧
  (∀ r < q, (dp.getD r (false, [])).1 = true →
    (dp.getD r (false, [])).2.Nodup ∧
    (dp.getD r (false, [])).2.Sublist (List.range t) ∧
    (((dp.getD r (false, [])).2.map (fun idx => (betas.getD idx 0 : ZMod q))).sum = (r : ZMod q))) ∧
  (∀ r < q, (dp.getD r (false, [])).1 = true ↔
    ∃ T : Finset (Fin t), ∑ j ∈ T, (betas.getD j.1 0 : ZMod q) = (r : ZMod q))

theorem dpStep_preserves {q : ℕ} (hq : 0 < q) (betas : List ℕ) (t : ℕ) (ht : t < betas.length)
    (dp : List (Bool × List ℕ)) (hinv : DPInv q betas.length t betas dp) :
    DPInv q betas.length (t + 1) betas (dpStep (List.range q) q betas.length dp (t, betas[t])) := by
  have hq0 : q ≠ 0 := hq.ne'
  have _ : NeZero q := ⟨hq0⟩
  rcases hinv with ⟨hlen, hzero, hsound, hcomp⟩
  set beta := betas[t]
  set rawNext := (List.range q).map (fun r =>
    let cur := dp.getD r (false, [])
    if cur.1 then cur
    else
      let prevIdx := if q == 0 then 0 else (r + q - beta % q) % q
      let prev := dp.getD prevIdx (false, [])
      if prev.1 then (true, prev.2 ++ [t])
      else (false, []))
  have hraw_len : rawNext.length = q := by simp [rawNext]
  have hraw_get : ∀ r < q, rawNext.getD r (false, []) =
      let cur := dp.getD r (false, [])
      if cur.1 then cur
      else
        let prevIdx := (r + q - beta % q) % q
        let prev := dp.getD prevIdx (false, [])
        if prev.1 then (true, prev.2 ++ [t])
        else (false, []) := by
    intro r hr
    dsimp only [rawNext]
    rw [List.getD_eq_getElem rawNext (false, []) (by simp [rawNext, hr]),
      List.getElem_map, List.getElem_range]
    simp [hq0]
  have hprev_lt : ∀ r, (r + q - beta % q) % q < q := fun r => Nat.mod_lt _ hq
  have hprev_cast : ∀ r : ℕ, (((r + q - beta % q) % q : ℕ) : ZMod q) + (beta : ZMod q) = (r : ZMod q) := by
    intro r
    have hmod : beta % q < q := Nat.mod_lt _ hq
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, ZMod.natCast_mod]
    ring
  have hsound_raw : ∀ r < q, (rawNext.getD r (false, [])).1 = true →
      (rawNext.getD r (false, [])).2.Nodup ∧
      (rawNext.getD r (false, [])).2.Sublist (List.range (t + 1)) ∧
      ((rawNext.getD r (false, [])).2.map (fun idx => (betas.getD idx 0 : ZMod q))).sum = (r : ZMod q) := by
    intro r hr htrue
    rw [hraw_get r hr] at htrue ⊢
    dsimp only at htrue ⊢
    by_cases hcur : (dp.getD r (false, [])).1 = true
    · simp only [hcur, ↓reduceIte]
      have hs := hsound r hr hcur
      exact ⟨hs.1, hs.2.1.trans (by rw [List.range_succ]; exact List.sublist_append_left _ _), hs.2.2⟩
    · rw [if_neg hcur] at htrue ⊢
      set prevIdx := (r + q - beta % q) % q
      by_cases hprev : (dp.getD prevIdx (false, [])).1 = true
      · rw [if_pos hprev]
        have hs := hsound prevIdx (hprev_lt r) hprev
        have hnot_mem : t ∉ (dp.getD prevIdx (false, [])).2 := by
          intro hm
          have hmem_r := hs.2.1.subset hm
          rw [List.mem_range] at hmem_r
          omega
        refine ⟨?_, ?_, ?_⟩
        · rw [List.nodup_append]
          exact ⟨hs.1, List.nodup_singleton _, fun a ha b hb => by
            simp only [List.mem_singleton] at hb; subst hb; intro heq; subst heq; exact hnot_mem ha⟩
        · rw [List.range_succ]
          exact hs.2.1.append (List.Sublist.refl [t])
        · simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
            List.getD_eq_getElem betas 0 ht]
          rw [hs.2.2]
          exact hprev_cast r
      · rw [if_neg hprev] at htrue
        simp at htrue
  have hok : okDP q betas.length rawNext = true := by
    unfold okDP
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨hraw_len.le, fun e he => ?_⟩
    obtain ⟨r, hr, hre⟩ := List.mem_iff_getElem.1 he
    have hrq : r < q := by rw [← hraw_len]; exact hr
    have he_eq : e = rawNext.getD r (false, []) := by
      rw [← hre, List.getD_eq_getElem rawNext (false, []) hr]
    rw [he_eq]
    by_cases htrue : (rawNext.getD r (false, [])).1 = true
    · have hs := hsound_raw r hrq htrue
      have hlen_le : (rawNext.getD r (false, [])).2.length ≤ betas.length := by
        have h1 : (rawNext.getD r (false, [])).2.length ≤ (List.range (t + 1)).length := hs.2.1.length_le
        rw [List.length_range] at h1
        omega
      refine ⟨hlen_le, fun idx hidx => ?_⟩
      have hmem := hs.2.1.subset hidx
      rw [List.mem_range] at hmem
      omega
    · rw [hraw_get r hrq] at htrue ⊢
      dsimp only at htrue ⊢
      by_cases hcur : (dp.getD r (false, [])).1 = true
      · rw [if_pos hcur] at htrue; exact absurd hcur htrue
      · rw [if_neg hcur] at htrue ⊢
        set prevIdx := (r + q - beta % q) % q
        by_cases hprev : (dp.getD prevIdx (false, [])).1 = true
        · rw [if_pos hprev] at htrue; simp at htrue
        · rw [if_neg hprev]; simp
  have hstep_eq : dpStep (List.range q) q betas.length dp (t, betas[t]) = rawNext := by
    unfold dpStep
    exact if_pos hok
  rw [hstep_eq]
  refine ⟨hraw_len, ?_, hsound_raw, ?_⟩
  · rw [hraw_get 0 hq, hzero]
    simp
  · intro r hr
    rw [hraw_get r hr]
    dsimp only
    set prevIdx := (r + q - beta % q) % q
    have hdp_eq : (if (dp.getD r (false, [])).1 = true then dp.getD r (false, [])
        else if (dp.getD prevIdx (false, [])).1 = true then (true, (dp.getD prevIdx (false, [])).2 ++ [t])
        else (false, [])).1 = true ↔
        (dp.getD r (false, [])).1 = true ∨ (dp.getD prevIdx (false, [])).1 = true := by
      by_cases h1 : (dp.getD r (false, [])).1 = true
      · rw [if_pos h1, h1]
        exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
      · rw [if_neg h1]
        by_cases h2 : (dp.getD prevIdx (false, [])).1 = true
        · rw [if_pos h2]
          exact ⟨fun _ => Or.inr h2, fun _ => rfl⟩
        · rw [if_neg h2]
          exact ⟨fun hf => absurd hf (by decide), fun h => by rcases h with h | h <;> contradiction⟩
    rw [hdp_eq, hcomp r hr, hcomp prevIdx (hprev_lt r)]
    let castEmb : Fin t ↪ Fin (t + 1) := ⟨Fin.castSucc, Fin.castSucc_injective t⟩
    constructor
    · rintro (⟨T, hT⟩ | ⟨T, hT⟩)
      · refine ⟨T.map castEmb, ?_⟩
        rw [Finset.sum_map]
        exact hT
      · refine ⟨insert (Fin.last t) (T.map castEmb), ?_⟩
        rw [Finset.sum_insert (by simp [castEmb, Finset.mem_map]), Finset.sum_map]
        have hlast : (betas.getD (Fin.last t).1 0 : ZMod q) = (beta : ZMod q) := by
          simp only [Fin.val_last]
          rw [List.getD_eq_getElem betas 0 ht]
        simp only [castEmb, Function.Embedding.coeFn_mk, Fin.val_castSucc]
        rw [hlast, hT, add_comm, hprev_cast r]
    · rintro ⟨T, hT⟩
      by_cases hlast : Fin.last t ∈ T
      · right
        let T' : Finset (Fin t) := (T.erase (Fin.last t)).preimage Fin.castSucc
          (fun a _ b _ h => Fin.castSucc_injective t h)
        refine ⟨T', ?_⟩
        have hmap : T'.map castEmb = T.erase (Fin.last t) := by
          ext x
          simp only [T', castEmb, Function.Embedding.coeFn_mk, Finset.mem_map]
          constructor
          · rintro ⟨a, ha, rfl⟩
            exact Finset.mem_preimage.1 ha
          · intro hx
            have hne := (Finset.mem_erase.1 hx).1
            have hxlt : x.1 < t := by have := x.2; have := Fin.ext_iff.not.1 hne; simp at this; omega
            exact ⟨⟨x.1, hxlt⟩, Finset.mem_preimage.2 hx, rfl⟩
        have hsum_er : ∑ j ∈ T.erase (Fin.last t), (betas.getD j.1 0 : ZMod q) +
            (betas.getD (Fin.last t).1 0 : ZMod q) = (r : ZMod q) := by
          rw [← hT]
          exact Finset.sum_erase_add T _ hlast
        have hbeta : (betas.getD (Fin.last t).1 0 : ZMod q) = (beta : ZMod q) := by
          simp only [Fin.val_last]
          rw [List.getD_eq_getElem betas 0 ht]
        have hsum_map : ∑ j ∈ T', (betas.getD j.1 0 : ZMod q) =
            ∑ j ∈ T'.map castEmb, (betas.getD j.1 0 : ZMod q) := by
          rw [Finset.sum_map]
          rfl
        have hsum_T' : ∑ j ∈ T', (betas.getD j.1 0 : ZMod q) + (beta : ZMod q) = (r : ZMod q) := by
          rw [hsum_map, hmap, ← hbeta]
          exact hsum_er
        linear_combination hsum_T' - hprev_cast r
      · left
        let T' : Finset (Fin t) := T.preimage Fin.castSucc
          (fun a _ b _ h => Fin.castSucc_injective t h)
        refine ⟨T', ?_⟩
        have hmap : T'.map castEmb = T := by
          ext x
          simp only [T', castEmb, Function.Embedding.coeFn_mk, Finset.mem_map]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact Finset.mem_preimage.1 ha
          · intro hx
            have hxlt : x.1 < t := by
              have := x.2
              have hne : x ≠ Fin.last t := fun heq => hlast (heq ▸ hx)
              have hval := Fin.ext_iff.not.1 hne
              simp at hval; omega
            exact ⟨⟨x.1, hxlt⟩, Finset.mem_preimage.2 hx, rfl⟩
        rw [← hT, ← hmap, Finset.sum_map]
        rfl

theorem subsetSumDP_inv {q : ℕ} (hq : 0 < q) (betas : List ℕ) :
    DPInv q betas.length betas.length betas (subsetSumDP (List.range q) q betas) := by
  have hprefix : ∀ t ≤ betas.length,
      DPInv q betas.length t betas
        (((List.range t).zip (betas.take t)).foldl (dpStep (List.range q) q betas.length)
          ((List.range q).map (fun r => (r == 0, [])))) := by
    intro t ht
    induction t with
    | zero =>
      simp only [List.range_zero, List.take_zero, List.zip_nil_left, List.foldl_nil]
      refine ⟨by simp, ?_, ?_, ?_⟩
      · rw [List.getD_eq_getElem _ _ (by simp [hq]), List.getElem_map, List.getElem_range]
        simp
      · intro r hr htrue
        rw [List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_map, List.getElem_range] at htrue ⊢
        simp only [beq_iff_eq] at htrue
        subst htrue
        simp
      · intro r hr
        rw [List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_map, List.getElem_range]
        simp only [beq_iff_eq]
        constructor
        · rintro rfl; exact ⟨∅, by simp⟩
        · rintro ⟨T, hT⟩
          have hT0 : T = ∅ := Finset.eq_empty_of_forall_notMem (fun x => x.elim0)
          subst hT0
          simp only [Finset.sum_empty] at hT
          have _ : NeZero q := ⟨hq.ne'⟩
          have hv := congrArg ZMod.val hT
          rw [ZMod.val_zero, ZMod.val_natCast_of_lt hr] at hv
          exact hv.symm
    | succ t ih =>
      have hzip : (List.range (t + 1)).zip (betas.take (t + 1)) =
          (List.range t).zip (betas.take t) ++ [(t, betas[t])] := by
        rw [List.range_succ, List.take_succ_eq_append_getElem (by omega)]
        rw [List.zip_append (by simp; omega)]
        simp
      rw [hzip, List.foldl_concat]
      exact dpStep_preserves hq betas t (by omega) _ (ih (by omega))
  have hfinal := hprefix betas.length le_rfl
  rw [List.take_length] at hfinal
  exact hfinal

theorem subsetSumDP_sound {q : ℕ} (hq : 0 < q) (betas : List ℕ) :
    let dp := subsetSumDP (List.range q) q betas
    dp.length = q ∧ dp.getD 0 (false, []) = (true, []) ∧
    (∀ r < q, (dp.getD r (false, [])).1 = true →
      (dp.getD r (false, [])).2.Nodup ∧
      (dp.getD r (false, [])).2.Sublist (List.range betas.length) ∧
      ((dp.getD r (false, [])).2.map (fun j => (betas.getD j 0 : ZMod q))).sum = (r : ZMod q)) := by
  have h := subsetSumDP_inv hq betas
  exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem subsetSumDP_complete {q : ℕ} (hq : 0 < q) (betas : List ℕ) :
    let dp := subsetSumDP (List.range q) q betas
    ∀ r < q, (dp.getD r (false, [])).1 = true ↔
      ∃ T : Finset (Fin betas.length), ∑ j ∈ T, (betas.getD j.1 0 : ZMod q) = (r : ZMod q) :=
  (subsetSumDP_inv hq betas).2.2.2

end SubsetSumDP

/-! ## 5. Theorem 5.2 / `[KOW26]` Theorem 4.11 (`signedZeroSum`) -/

section SignedZeroSum

/-! ### Partition of `{1, ..., (q-1)/2}` and `classify` / `aReps` -/

def classifyHalf (q y : ℕ) : ℕ :=
  if y ≤ 1 then 0
  else
    let half := (q - 1) / 2
    let p := (q + 3) / 4 - 1
    let extra := half - 1 - p
    let z := y - 2
    if z < 2 * extra then 1 + z / 2
    else 1 + extra + (z - 2 * extra)

def classify (q val : ℕ) : ℕ × ℕ :=
  if q == 0 then (0, 1)
  else
    let v := val % q
    if v ≤ (q - 1) / 2 then (classifyHalf q v, 1)
    else (classifyHalf q (q - v), negq q 1)

def aReps (qRange : List ℕ) (q : ℕ) : List ℕ :=
  let half := (q - 1) / 2
  let p := (q + 3) / 4 - 1
  let extra := half - 1 - p
  1 :: ((qRange.take p).map (fun r => if r < extra then 2 + 2 * r else 2 + extra + r))

private theorem prime_odd_of_ge_five {q : ℕ} [Fact q.Prime] (hq : 5 ≤ q) : q % 2 = 1 := by
  have hp : q.Prime := Fact.out
  rcases hp.eq_two_or_odd with rfl | hodd
  · omega
  · exact hodd

theorem k_ge_two {q : ℕ} (hq : 5 ≤ q) : 2 ≤ (q + 3) / 4 := by omega

theorem two_k_le_q {q : ℕ} [Fact q.Prime] (hq : 5 ≤ q) : 2 * ((q + 3) / 4) ≤ q := by
  have hodd := prime_odd_of_ge_five hq
  omega

theorem half_le_two_k_sub_one {q : ℕ} [Fact q.Prime] (hq : 5 ≤ q) :
    (q - 1) / 2 ≤ 2 * ((q + 3) / 4) - 1 := by
  have hodd := prime_odd_of_ge_five hq
  omega

private theorem half_decomp {q : ℕ} [Fact q.Prime] (hq : 5 ≤ q) :
    let half := (q - 1) / 2
    let k := (q + 3) / 4
    let p := k - 1
    let extra := half - 1 - p
    2 * half + 1 = q ∧ 1 ≤ p ∧ extra ≤ p ∧ half = 1 + p + extra ∧ 2 ≤ half := by
  have hodd := prime_odd_of_ge_five hq
  dsimp only
  omega

theorem aReps_length {q L : ℕ} [Fact q.Prime] (hq : 5 ≤ q) (hqL : q ≤ L) :
    (aReps (List.range L) q).length = (q + 3) / 4 := by
  have hde := half_decomp hq
  have hpL : (q + 3) / 4 - 1 ≤ L := by omega
  unfold aReps
  simp [hpL]
  omega

theorem aReps_getD {q L r : ℕ} [Fact q.Prime] (hq : 5 ≤ q) (hqL : q ≤ L)
    (hr : r < (q + 3) / 4) :
    (aReps (List.range L) q).getD r 0 =
      if r == 0 then 1
      else
        let half := (q - 1) / 2
        let p := (q + 3) / 4 - 1
        let extra := half - 1 - p
        if r - 1 < extra then 2 + 2 * (r - 1) else 2 + extra + (r - 1) := by
  have hde := half_decomp hq
  have hpL : (q + 3) / 4 - 1 ≤ L := by omega
  rcases r with _ | r
  · simp [aReps]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, beq_iff_eq, ↓reduceIte,
      Nat.add_sub_cancel]
    unfold aReps
    dsimp only
    rw [List.getD_cons_succ, List.getD_eq_getElem _ 0 (by simp [hpL]; omega),
      List.getElem_map, List.getElem_take, List.getElem_range]

theorem aReps_bounds {q L r : ℕ} [Fact q.Prime] (hq : 5 ≤ q) (hqL : q ≤ L)
    (hr : r < (q + 3) / 4) :
    let a := (aReps (List.range L) q).getD r 0
    1 ≤ a ∧ a ≤ (q - 1) / 2 ∧ a < q := by
  have hde := half_decomp hq
  rw [aReps_getD hq hqL hr]
  dsimp only
  split_ifs <;> omega

theorem aReps_lt {q L : ℕ} [Fact q.Prime] (hq : 5 ≤ q) (hqL : q ≤ L) :
    ∀ a ∈ aReps (List.range L) q, a < q := by
  intro a ha
  obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 ha
  rw [aReps_length hq hqL] at hr
  rw [← List.getD_eq_getElem (aReps (List.range L) q) 0 (by rw [aReps_length hq hqL]; exact hr)]
  exact (aReps_bounds hq hqL hr).2.2

theorem aReps_pos {q L : ℕ} [Fact q.Prime] (hq : 5 ≤ q) (hqL : q ≤ L) :
    ∀ a ∈ aReps (List.range L) q, 1 ≤ a := by
  intro a ha
  obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 ha
  rw [aReps_length hq hqL] at hr
  rw [← List.getD_eq_getElem (aReps (List.range L) q) 0 (by rw [aReps_length hq hqL]; exact hr)]
  exact (aReps_bounds hq hqL hr).1

theorem classifyHalf_spec {q y : ℕ} [Fact q.Prime] (hq : 5 ≤ q)
    (hy1 : 1 ≤ y) (hy2 : y ≤ (q - 1) / 2) :
    let c := classifyHalf q y
    c < (q + 3) / 4 ∧
    (c = 0 → y = 1) ∧
    (∀ (L : ℕ), q ≤ L → 1 ≤ c →
      let a := (aReps (List.range L) q).getD c 0
      a ≤ y ∧ y ≤ a + 1) := by
  have hde := half_decomp hq
  unfold classifyHalf
  dsimp only
  by_cases hy_le : y ≤ 1
  · rw [if_pos hy_le]
    refine ⟨by omega, fun _ => by omega, fun L hqL hc => by omega⟩
  · rw [if_neg hy_le]
    set half := (q - 1) / 2
    set p := (q + 3) / 4 - 1
    set extra := half - 1 - p
    set z := y - 2
    by_cases hz : z < 2 * extra
    · rw [if_pos hz]
      refine ⟨by omega, fun h => by omega, fun L hqL hc => ?_⟩
      have hlt : 1 + z / 2 < (q + 3) / 4 := by omega
      rw [aReps_getD hq hqL hlt]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, false_and, beq_iff_eq, ↓reduceIte,
        Nat.add_sub_cancel_left]
      rw [if_pos (by omega)]
      omega
    · rw [if_neg hz]
      refine ⟨by omega, fun h => by omega, fun L hqL hc => ?_⟩
      have hlt : 1 + extra + (z - 2 * extra) < (q + 3) / 4 := by omega
      rw [aReps_getD hq hqL hlt]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, false_and, beq_iff_eq, ↓reduceIte]
      rw [if_neg (by omega)]
      omega

theorem classifyHalf_aReps {q L r : ℕ} [Fact q.Prime] (hq : 5 ≤ q) (hqL : q ≤ L)
    (hr : r < (q + 3) / 4) :
    classifyHalf q ((aReps (List.range L) q).getD r 0) = r := by
  have hde := half_decomp hq
  rw [aReps_getD hq hqL hr]
  rcases r with _ | r
  · simp [classifyHalf]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, beq_iff_eq, ↓reduceIte,
      Nat.add_sub_cancel]
    unfold classifyHalf
    dsimp only
    split_ifs <;> omega

theorem classify_aReps {q L r : ℕ} [Fact q.Prime] (hq : 5 ≤ q) (hqL : q ≤ L)
    (hr : r < (q + 3) / 4) :
    classify q ((aReps (List.range L) q).getD r 0) = (r, 1) := by
  have hq0 : q ≠ 0 := by omega
  have hb := aReps_bounds hq hqL hr
  unfold classify
  rw [if_neg (by simp [hq0]), Nat.mod_eq_of_lt hb.2.2, if_pos hb.2.1, classifyHalf_aReps hq hqL hr]

theorem classify_spec {q x : ℕ} [Fact q.Prime] (hq : 5 ≤ q) (hx1 : 1 ≤ x) (hx2 : x < q) :
    let cb := classify q x
    let y := mulq q x cb.2
    cb.1 < (q + 3) / 4 ∧
    (cb.2 = 1 ∨ cb.2 = q - 1) ∧
    1 ≤ cb.2 ∧ cb.2 < q ∧
    ((cb.2 : ZMod q) * (cb.2 : ZMod q) = 1) ∧
    1 ≤ y ∧ y ≤ (q - 1) / 2 ∧
    (cb.1 = 0 → (x = 1 ∨ x = q - 1)) ∧
    ((x : ZMod q) = (cb.2 : ZMod q) * (y : ZMod q)) ∧
    (∀ (L : ℕ), q ≤ L → 1 ≤ cb.1 →
      let a := (aReps (List.range L) q).getD cb.1 0
      a ≤ y ∧ y ≤ a + 1 ∧ ((x : ZMod q) * (cb.2 : ZMod q) = (a : ZMod q) + ((y - a : ℕ) : ZMod q))) := by
  have hq0 : q ≠ 0 := by omega
  have _ : NeZero q := ⟨hq0⟩
  have hde := half_decomp hq
  unfold classify
  rw [if_neg (by simp [hq0]), Nat.mod_eq_of_lt hx2]
  by_cases hv : x ≤ (q - 1) / 2
  · rw [if_pos hv]
    have hch := classifyHalf_spec hq hx1 hv
    have hy : mulq q x 1 = x := by
      simp [mulq, hq0, Nat.mod_eq_of_lt hx2]
    refine ⟨hch.1, Or.inl rfl, by omega, by omega, by simp, by dsimp only; rw [hy]; omega,
      by dsimp only; rw [hy]; omega, fun h0 => Or.inl (hch.2.1 h0), ?_, ?_⟩
    · simp [hy]
    · intro L hqL hc1
      have hba := hch.2.2 L hqL hc1
      refine ⟨by rw [hy]; exact hba.1, by rw [hy]; exact hba.2, ?_⟩
      rw [hy, Nat.cast_one, mul_one, ← Nat.cast_add, Nat.add_sub_of_le hba.1]
  · rw [if_neg hv]
    have hneg1 : negq q 1 = q - 1 := by
      simp [negq, hq0, Nat.mod_eq_of_lt (by omega : 1 < q), Nat.mod_eq_of_lt (by omega : q - 1 < q)]
    have hch := classifyHalf_spec hq (by omega : 1 ≤ q - x) (by omega : q - x ≤ (q - 1) / 2)
    have hcast_b : ((negq q 1 : ℕ) : ZMod q) = -1 := by
      rw [hneg1, Nat.cast_sub (by omega : 1 ≤ q), ZMod.natCast_self, zero_sub, Nat.cast_one]
    have hy : mulq q x (negq q 1) = q - x := by
      unfold mulq
      rw [if_neg (by simp [hq0]), hneg1]
      have hprod : x * (q - 1) = (x - 1) * q + (q - x) := by
        have : x ≥ 1 := hx1
        zify [this, show 1 ≤ q by omega, show x ≤ q by omega]
        ring
      rw [hprod, mul_comm (x - 1) q, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : q - x < q)]
    refine ⟨hch.1, Or.inr hneg1, by omega, by omega, ?_, by dsimp only; rw [hy]; omega,
      by dsimp only; rw [hy]; omega, fun h0 => Or.inr (by have := hch.2.1 h0; omega), ?_, ?_⟩
    · rw [hcast_b]; ring
    · rw [hcast_b, hy, Nat.cast_sub (by omega : x ≤ q), ZMod.natCast_self, zero_sub]; ring
    · intro L hqL hc1
      have hba := hch.2.2 L hqL hc1
      refine ⟨by rw [hy]; exact hba.1, by rw [hy]; exact hba.2, ?_⟩
      rw [hy, hcast_b]
      have hzx : (x : ZMod q) * (-1 : ZMod q) = ((q - x : ℕ) : ZMod q) := by
        rw [Nat.cast_sub (by omega : x ≤ q), ZMod.natCast_self, zero_sub]; ring
      rw [hzx, ← Nat.cast_add, Nat.add_sub_of_le hba.1]

theorem classify_same_class_diff {q c1 c2 : ℕ} [Fact q.Prime] (hq : 5 ≤ q)
    (hc1_pos : 1 ≤ c1) (hc1_lt : c1 < q) (hc2_pos : 1 ≤ c2) (hc2_lt : c2 < q)
    (hsame : (classify q c1).1 = (classify q c2).1) (h1 : 1 ≤ (classify q c1).1) :
    let d := (((mulq q c1 (classify q c1).2 : ZMod q) - (mulq q c2 (classify q c2).2 : ZMod q)))
    d = 0 ∨ d = 1 ∨ d = -1 := by
  have hs1 := classify_spec hq hc1_pos hc1_lt
  have hs2 := classify_spec hq hc2_pos hc2_lt
  have h1' : 1 ≤ (classify q c2).1 := by rw [← hsame]; exact h1
  have hb1 := hs1.2.2.2.2.2.2.2.2.2 q le_rfl h1
  have hb2 := hs2.2.2.2.2.2.2.2.2.2 q le_rfl h1'
  rw [← hsame] at hb2
  set y1 := mulq q c1 (classify q c1).2
  set y2 := mulq q c2 (classify q c2).2
  set a := (aReps (List.range q) q).getD (classify q c1).1 0
  have hdiff : y1 = a ∧ y2 = a ∨ y1 = a ∧ y2 = a + 1 ∨ y1 = a + 1 ∧ y2 = a ∨ y1 = a + 1 ∧ y2 = a + 1 := by
    omega
  rcases hdiff with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
  · left; rw [hy1, hy2]; simp
  · right; right; rw [hy1, hy2]; push_cast; ring
  · right; left; rw [hy1, hy2]; push_cast; ring
  · left; rw [hy1, hy2]; simp

/-! ### Leaf / Node types, `permSgn`, `leafCoeffU`, `leafCoeffCU`, `buildReducible`, `signedZeroSum` -/

abbrev Leaf := ℕ × List ℕ × List ℕ × List ℕ
abbrev Node := List ℕ × List Leaf

def invCount (L : List ℕ) : ℕ :=
  ((List.range L.length).map (fun i =>
    ((L.drop (i + 1)).filter (fun y => decide (y < L.getD i 0))).length)).sum

def permSgn (q : ℕ) (L : List ℕ) : ℕ :=
  if invCount L % 2 == 0 then 1 else negq q 1

theorem permSgn_values {q : ℕ} (hq : 3 ≤ q) (L : List ℕ) :
    permSgn q L = 1 ∨ permSgn q L = q - 1 := by
  unfold permSgn
  split_ifs
  · exact Or.inl rfl
  · right; simp [negq, show q ≠ 0 by omega, Nat.mod_eq_of_lt (by omega : 1 < q),
      Nat.mod_eq_of_lt (by omega : q - 1 < q)]

theorem permSgn_lt {q : ℕ} (hq : 3 ≤ q) (L : List ℕ) : permSgn q L < q := by
  rcases permSgn_values hq L with h | h <;> omega

theorem cast_permSgn_ne_zero {q : ℕ} [Fact q.Prime] (hq : 3 ≤ q) (L : List ℕ) :
    ((permSgn q L : ℕ) : ZMod q) ≠ 0 := by
  have hq0 : q ≠ 0 := by omega
  have _ : NeZero q := ⟨hq0⟩
  rcases permSgn_values hq L with h | h
  · rw [h, Nat.cast_one]
    intro h10
    have hv := congrArg ZMod.val h10
    rw [ZMod.val_one, ZMod.val_zero] at hv
    omega
  · rw [h, Nat.cast_sub (by omega : 1 ≤ q), ZMod.natCast_self, zero_sub, Nat.cast_one]
    intro hm
    have h10 : (1 : ZMod q) = 0 := neg_eq_zero.1 hm
    have hv := congrArg ZMod.val h10
    rw [ZMod.val_one, ZMod.val_zero] at hv
    omega

private theorem range_filter_length (n : ℕ) (f : ℕ → Bool) :
    ((List.range n).filter f).length = ∑ t ∈ Finset.range n, if f t = true then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ihn =>
    rw [List.range_succ, List.filter_append, List.length_append, Finset.sum_range_succ, ihn]
    cases hfn : f n <;> simp [hfn]

private theorem invCount_drop_eq_sum (L : List ℕ) (i : ℕ) (hi : i < L.length) :
    ((L.drop (i + 1)).filter (fun y => decide (y < L.getD i 0))).length =
      ∑ j : Fin L.length, if i < j.1 ∧ L.getD j.1 0 < L.getD i 0 then 1 else 0 := by
  have hdrop : L.drop (i + 1) =
      (List.range (L.length - (i + 1))).map (fun t => L.getD (i + 1 + t) 0) := by
    apply List.ext_getElem (by simp)
    intro t ht1 ht2
    simp only [List.getElem_drop, List.getElem_map, List.getElem_range]
    exact (List.getD_eq_getElem L 0 (by simp at ht1; omega)).symm
  rw [hdrop, List.filter_map, List.length_map]
  change ((List.range (L.length - (i + 1))).filter
    (fun t => decide (L.getD (i + 1 + t) 0 < L.getD i 0))).length = _
  rw [range_filter_length (L.length - (i + 1)) (fun t => decide (L.getD (i + 1 + t) 0 < L.getD i 0))]
  have hfilter : (∑ j : Fin L.length, if i < j.1 ∧ L.getD j.1 0 < L.getD i 0 then 1 else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin L.length => i < j.1),
        if L.getD j.1 0 < L.getD i 0 then 1 else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j.1 <;> simp [hij]
  rw [hfilter]
  refine Finset.sum_bij (fun t ht => ⟨i + 1 + t, by rw [Finset.mem_range] at ht; omega⟩) ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
  · intro t₁ _ t₂ _ heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    omega
  · intro j hj
    rw [Finset.mem_filter] at hj
    refine ⟨j.1 - (i + 1), Finset.mem_range.2 (by omega), Fin.ext (by dsimp only; omega)⟩
  · intro t _
    simp

private theorem sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.1 := by
  induction n with
  | zero => simp
  | succ n ihn =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ihn, Fin.sum_univ_castSucc]
    rfl

private theorem invCount_eq_sum_zmod2 (L : List ℕ) :
    ((invCount L : ℕ) : ZMod 2) =
      ∑ i : Fin L.length, ∑ j : Fin L.length,
        if i.1 < j.1 ∧ L.getD j.1 0 < L.getD i.1 0 then (1 : ZMod 2) else 0 := by
  unfold invCount
  rw [sum_map_range, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [invCount_drop_eq_sum L i.1 i.2, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

private theorem zmod2_cmp_add_eq_one {u v : ℕ} (hne : u ≠ v) :
    (if u < v then (1 : ZMod 2) else 0) + (if v < u then (1 : ZMod 2) else 0) = 1 := by
  rcases lt_trichotomy u v with h | rfl | h
  · simp [h, Nat.not_lt.2 h.le]
  · exact absurd rfl hne
  · simp [h, Nat.not_lt.2 h.le]

theorem permSgn_swap {q : ℕ} (hq : 3 ≤ q) (L : List ℕ) (hnd : L.Nodup)
    (j₀ k₀ : ℕ) (hj0 : j₀ < L.length) (hk0 : k₀ < L.length) (hjk : j₀ < k₀) :
    let L' := (List.range L.length).map (fun i =>
      if i == j₀ then L.getD k₀ 0 else if i == k₀ then L.getD j₀ 0 else L.getD i 0)
    ((permSgn q L' : ℕ) : ZMod q) = - ((permSgn q L : ℕ) : ZMod q) := by
  intro L'
  set n := L.length
  have hn' : L'.length = n := by simp [L', n]
  let jf : Fin n := ⟨j₀, hj0⟩
  let kf : Fin n := ⟨k₀, hk0⟩
  have hjf_val : jf.1 = j₀ := rfl
  have hkf_val : kf.1 = k₀ := rfl
  have hjf_ne_kf : jf ≠ kf := Fin.ne_of_val_ne (by omega)
  have hL'_at : ∀ x : Fin n,
      L'.getD x.1 0 = if x = jf then L.getD k₀ 0 else if x = kf then L.getD j₀ 0 else L.getD x.1 0 := by
    intro x
    rw [List.getD_eq_getElem L' 0 (by rw [hn']; exact x.2)]
    simp only [L', List.getElem_map, List.getElem_range]
    by_cases hx1 : x = jf
    · rw [if_pos hx1]; simp [hx1, jf]
    · have hne1 : x.1 ≠ j₀ := fun h => hx1 (Fin.ext h)
      rw [if_neg hx1, if_neg (by simp [hne1])]
      by_cases hx2 : x = kf
      · rw [if_pos hx2]; simp [hx2, kf]
      · have hne2 : x.1 ≠ k₀ := fun h => hx2 (Fin.ext h)
        rw [if_neg hx2, if_neg (by simp [hne2])]
  have hne_elems : ∀ a b : Fin n, a ≠ b → L.getD a.1 0 ≠ L.getD b.1 0 := by
    intro a b hab heq
    rw [List.getD_eq_getElem L 0 a.2, List.getD_eq_getElem L 0 b.2] at heq
    exact hab (Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 heq))
  let hfun : List ℕ → Fin n → Fin n → ZMod 2 := fun M i j =>
    if i.1 < j.1 ∧ M.getD j.1 0 < M.getD i.1 0 then 1 else 0
  let d : Fin n → Fin n → ZMod 2 := fun i j => hfun L' i j + hfun L i j
  have hchar : ∀ a b : ZMod 2, a + b + (b + a) = 0 := by
    intro a b
    rw [show a + b + (b + a) = (a + b) + (a + b) from by ring, CharTwo.add_self_eq_zero]
  have hd_jk : d jf kf = 1 := by
    have h1 : L'.getD jf.1 0 = L.getD k₀ 0 := by rw [hL'_at jf, if_pos rfl]
    have h2 : L'.getD kf.1 0 = L.getD j₀ 0 := by rw [hL'_at kf, if_neg hjf_ne_kf.symm, if_pos rfl]
    have hjf_lt_kf : jf.1 < kf.1 := hjk
    dsimp only [d, hfun]
    rw [h1, h2]
    simp only [hjf_lt_kf, true_and]
    exact zmod2_cmp_add_eq_one (hne_elems jf kf hjf_ne_kf)
  have hd_lt_j : ∀ i : Fin n, i.1 < j₀ → d i jf + d i kf = 0 ∧
      (∀ j : Fin n, j ≠ jf → j ≠ kf → d i j = 0) := by
    intro i hi
    have hij : i.1 < jf.1 := hi
    have hik : i.1 < kf.1 := by rw [hkf_val]; omega
    have hne1 : i ≠ jf := Fin.ne_of_val_ne (by rw [hjf_val]; omega)
    have hne2 : i ≠ kf := Fin.ne_of_val_ne (by rw [hkf_val]; omega)
    refine ⟨?_, fun j hj1 hj2 => ?_⟩
    · have hiL : L'.getD i.1 0 = L.getD i.1 0 := by rw [hL'_at i, if_neg hne1, if_neg hne2]
      have hjL : L'.getD jf.1 0 = L.getD k₀ 0 := by rw [hL'_at jf, if_pos rfl]
      have hkL : L'.getD kf.1 0 = L.getD j₀ 0 := by rw [hL'_at kf, if_neg hjf_ne_kf.symm, if_pos rfl]
      dsimp only [d, hfun]
      rw [hiL, hjL, hkL]
      simp only [hij, hik, true_and]
      exact hchar _ _
    · have hiL : L'.getD i.1 0 = L.getD i.1 0 := by rw [hL'_at i, if_neg hne1, if_neg hne2]
      have hjL : L'.getD j.1 0 = L.getD j.1 0 := by rw [hL'_at j, if_neg hj1, if_neg hj2]
      dsimp only [d, hfun]
      rw [hiL, hjL]
      exact CharTwo.add_self_eq_zero _
  have hd_between : ∀ i : Fin n, j₀ < i.1 → i.1 < k₀ →
      (∀ j : Fin n, j ≠ kf → d i j = 0) ∧ (d jf i + d i kf = 0) := by
    intro i hi1 hi2
    have hne1 : i ≠ jf := Fin.ne_of_val_ne (by rw [hjf_val]; omega)
    have hne2 : i ≠ kf := Fin.ne_of_val_ne (by rw [hkf_val]; omega)
    refine ⟨fun j hj => ?_, ?_⟩
    · by_cases hij : i.1 < j.1
      · have hj1 : j ≠ jf := Fin.ne_of_val_ne (by rw [hjf_val]; omega)
        have hiL : L'.getD i.1 0 = L.getD i.1 0 := by rw [hL'_at i, if_neg hne1, if_neg hne2]
        have hjL : L'.getD j.1 0 = L.getD j.1 0 := by rw [hL'_at j, if_neg hj1, if_neg hj]
        dsimp only [d, hfun]
        rw [hiL, hjL]
        exact CharTwo.add_self_eq_zero _
      · simp only [d, hfun, hij, false_and, ↓reduceIte, add_zero]
    · have hj_lt : jf.1 < i.1 := hi1
      have hk_gt : i.1 < kf.1 := hi2
      have hiL : L'.getD i.1 0 = L.getD i.1 0 := by rw [hL'_at i, if_neg hne1, if_neg hne2]
      have hjL : L'.getD jf.1 0 = L.getD k₀ 0 := by rw [hL'_at jf, if_pos rfl]
      have hkL : L'.getD kf.1 0 = L.getD j₀ 0 := by rw [hL'_at kf, if_neg hjf_ne_kf.symm, if_pos rfl]
      dsimp only [d, hfun]
      rw [hiL, hjL, hkL]
      simp only [hj_lt, hk_gt, true_and]
      have hz1 := zmod2_cmp_add_eq_one (hne_elems i kf hne2)
      have hz2 := zmod2_cmp_add_eq_one (hne_elems jf i hne1.symm)
      rw [hjf_val] at hz2; rw [hkf_val] at hz1
      rw [show (if L.getD i.1 0 < L.getD k₀ 0 then (1 : ZMod 2) else 0) +
          (if L.getD i.1 0 < L.getD j₀ 0 then 1 else 0) +
          ((if L.getD j₀ 0 < L.getD i.1 0 then 1 else 0) +
          (if L.getD k₀ 0 < L.getD i.1 0 then 1 else 0)) =
          ((if L.getD i.1 0 < L.getD k₀ 0 then 1 else 0) +
           (if L.getD k₀ 0 < L.getD i.1 0 then 1 else 0)) +
          ((if L.getD j₀ 0 < L.getD i.1 0 then 1 else 0) +
           (if L.getD i.1 0 < L.getD j₀ 0 then 1 else 0)) from by ring,
        hz1, hz2, CharTwo.add_self_eq_zero]
  have hd_gt_k : ∀ i : Fin n, k₀ < i.1 → ∀ j : Fin n, d i j = 0 := by
    intro i hi j
    have hne1 : i ≠ jf := Fin.ne_of_val_ne (by rw [hjf_val]; omega)
    have hne2 : i ≠ kf := Fin.ne_of_val_ne (by rw [hkf_val]; omega)
    by_cases hij : i.1 < j.1
    · have hj1 : j ≠ jf := Fin.ne_of_val_ne (by rw [hjf_val]; omega)
      have hj2 : j ≠ kf := Fin.ne_of_val_ne (by rw [hkf_val]; omega)
      have hiL : L'.getD i.1 0 = L.getD i.1 0 := by rw [hL'_at i, if_neg hne1, if_neg hne2]
      have hjL : L'.getD j.1 0 = L.getD j.1 0 := by rw [hL'_at j, if_neg hj1, if_neg hj2]
      dsimp only [d, hfun]
      rw [hiL, hjL]
      exact CharTwo.add_self_eq_zero _
    · simp only [d, hfun, hij, false_and, ↓reduceIte, add_zero]
  have hd_jk_gt : ∀ j : Fin n, k₀ < j.1 → d jf j + d kf j = 0 := by
    intro j hj
    have hj1 : j ≠ jf := Fin.ne_of_val_ne (by rw [hjf_val]; omega)
    have hj2 : j ≠ kf := Fin.ne_of_val_ne (by rw [hkf_val]; omega)
    have hjj : jf.1 < j.1 := by rw [hjf_val]; omega
    have hkj : kf.1 < j.1 := hj
    have hjL : L'.getD jf.1 0 = L.getD k₀ 0 := by rw [hL'_at jf, if_pos rfl]
    have hkL : L'.getD kf.1 0 = L.getD j₀ 0 := by rw [hL'_at kf, if_neg hjf_ne_kf.symm, if_pos rfl]
    have hj_L : L'.getD j.1 0 = L.getD j.1 0 := by rw [hL'_at j, if_neg hj1, if_neg hj2]
    dsimp only [d, hfun]
    rw [hjL, hkL, hj_L]
    simp only [hjj, hkj, true_and]
    exact hchar _ _
  have hsum_d : ∑ i : Fin n, ∑ j : Fin n, d i j = 1 := by
    have hsplit_i : ∑ i : Fin n, ∑ j : Fin n, d i j =
        (∑ j : Fin n, d jf j) + (∑ j : Fin n, d kf j) +
        ∑ i ∈ (Finset.univ.erase jf).erase kf, ∑ j : Fin n, d i j := by
      rw [← Finset.add_sum_erase Finset.univ (fun i => ∑ j : Fin n, d i j) (Finset.mem_univ jf),
        ← Finset.add_sum_erase (Finset.univ.erase jf) (fun i => ∑ j : Fin n, d i j)
          (Finset.mem_erase.2 ⟨hjf_ne_kf.symm, Finset.mem_univ kf⟩)]
      ring
    have hrow_jf : ∑ j : Fin n, d jf j =
        d jf kf + (∑ j ∈ Finset.univ.filter (fun j : Fin n => j₀ < j.1 ∧ j.1 < k₀), d jf j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => k₀ < j.1), d jf j) := by
      have h0 : ∀ j : Fin n, j.1 ≤ j₀ → d jf j = 0 := by
        intro j hj; simp only [d, hfun, show ¬ jf.1 < j.1 from by rw [hjf_val]; omega,
          false_and, ↓reduceIte, add_zero]
      have hdisj : Disjoint (insert kf (Finset.univ.filter (fun j : Fin n => j₀ < j.1 ∧ j.1 < k₀)))
          (Finset.univ.filter (fun j : Fin n => k₀ < j.1)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        rw [Finset.mem_insert, Finset.mem_filter] at hj1
        rw [Finset.mem_filter] at hj2
        rcases hj1 with rfl | ⟨_, h1, h2⟩
        · rw [hkf_val] at hj2; omega
        · omega
      have hunion : (insert kf (Finset.univ.filter (fun j : Fin n => j₀ < j.1 ∧ j.1 < k₀))) ∪
          Finset.univ.filter (fun j : Fin n => k₀ < j.1) =
          Finset.univ.filter (fun j : Fin n => j₀ < j.1) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ((rfl | ⟨h1, _⟩) | h1)
          · rw [hkf_val]; exact hjk
          · exact h1
          · omega
        · intro h1
          rcases lt_trichotomy j.1 k₀ with h | h | h
          · exact Or.inl (Or.inr ⟨h1, h⟩)
          · exact Or.inl (Or.inl (Fin.ext h))
          · exact Or.inr h
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun j : Fin n => j₀ < j.1)))
        (fun j _ hj => h0 j (by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega)),
        ← hunion, Finset.sum_union hdisj,
        Finset.sum_insert (by simp [hkf_val])]
    have hrow_kf : ∑ j : Fin n, d kf j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => k₀ < j.1), d kf j := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun j : Fin n => k₀ < j.1)))]
      intro j _ hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      simp only [d, hfun, show ¬ kf.1 < j.1 from by rw [hkf_val]; omega,
        false_and, ↓reduceIte, add_zero]
    have hrow_mid : ∑ i ∈ (Finset.univ.erase jf).erase kf, ∑ j : Fin n, d i j =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => j₀ < i.1 ∧ i.1 < k₀), d i kf := by
      have hsub : Finset.univ.filter (fun i : Fin n => j₀ < i.1 ∧ i.1 < k₀) ⊆
          (Finset.univ.erase jf).erase kf := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_erase.2 ⟨Fin.ne_of_val_ne (by rw [hkf_val]; omega),
          Finset.mem_erase.2 ⟨Fin.ne_of_val_ne (by rw [hjf_val]; omega), Finset.mem_univ _⟩⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [← Finset.add_sum_erase Finset.univ (d i) (Finset.mem_univ kf)]
        have hz : ∑ j ∈ Finset.univ.erase kf, d i j = 0 :=
          Finset.sum_eq_zero fun j hj => (hd_between i hi.1 hi.2).1 j (Finset.mem_erase.1 hj).1
        rw [hz, add_zero]
      · intro i hi hnot
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and, not_and,
          not_lt] at hi hnot
        have hne1 : i.1 ≠ j₀ := fun h => hi.2 (Fin.ext h)
        have hne2 : i.1 ≠ k₀ := fun h => hi.1 (Fin.ext h)
        rcases lt_or_gt_of_ne hne1 with hlt | hgt
        · have hlt_i := hd_lt_j i hlt
          rw [← Finset.add_sum_erase Finset.univ (d i) (Finset.mem_univ jf),
            ← Finset.add_sum_erase (Finset.univ.erase jf) (d i)
              (Finset.mem_erase.2 ⟨hjf_ne_kf.symm, Finset.mem_univ kf⟩)]
          have hz : ∑ j ∈ (Finset.univ.erase jf).erase kf, d i j = 0 :=
            Finset.sum_eq_zero fun j hj => by
              have hj' := Finset.mem_erase.1 hj
              exact hlt_i.2 j (Finset.mem_erase.1 hj'.2).1 hj'.1
          rw [hz, add_zero]
          change d i jf + d i kf = 0
          exact hlt_i.1
        · have hgt_k : k₀ < i.1 := by have := hnot hgt; omega
          exact Finset.sum_eq_zero fun j _ => hd_gt_k i hgt_k j
    rw [hsplit_i, hrow_jf, hrow_kf, hrow_mid]
    have hmid0 : ∑ x ∈ Finset.univ.filter (fun x : Fin n => j₀ < x.1 ∧ x.1 < k₀), (d jf x + d x kf) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact (hd_between x hx.1 hx.2).2
    have hgt0 : ∑ x ∈ Finset.univ.filter (fun x : Fin n => k₀ < x.1), (d jf x + d kf x) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact hd_jk_gt x hx
    rw [Finset.sum_add_distrib] at hmid0 hgt0
    linear_combination hd_jk + hmid0 + hgt0
  have hinv_z2 : ((invCount L' : ℕ) : ZMod 2) + ((invCount L : ℕ) : ZMod 2) = 1 := by
    rw [invCount_eq_sum_zmod2 L', invCount_eq_sum_zmod2 L]
    have hcongr_L' : (∑ i : Fin L'.length, ∑ j : Fin L'.length,
        if i.1 < j.1 ∧ L'.getD j.1 0 < L'.getD i.1 0 then (1 : ZMod 2) else 0) =
        ∑ i : Fin n, ∑ j : Fin n, hfun L' i j := by
      refine Finset.sum_bij (fun i _ => ⟨i.1, by rw [← hn']; exact i.2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun i _ => ⟨⟨i.1, by rw [hn']; exact i.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => Finset.sum_bij (fun j _ => ⟨j.1, by rw [← hn']; exact j.2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun j _ => ⟨⟨j.1, by rw [hn']; exact j.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun j _ => rfl))
    have hsum_split : (∑ i : Fin n, ∑ j : Fin n, d i j) =
        (∑ i : Fin n, ∑ j : Fin n, hfun L' i j) + (∑ i : Fin n, ∑ j : Fin n, hfun L i j) := by
      simp only [d, Finset.sum_add_distrib]
    rw [hcongr_L', ← hsum_split]
    exact hsum_d
  have hparity : (invCount L' % 2 == 0) = !(invCount L % 2 == 0) := by
    have hv := congrArg ZMod.val hinv_z2
    rw [ZMod.val_add, ZMod.val_natCast, ZMod.val_natCast, ZMod.val_one] at hv
    rcases Nat.mod_two_eq_zero_or_one (invCount L) with hL | hL <;>
      rcases Nat.mod_two_eq_zero_or_one (invCount L') with hL' | hL' <;>
      simp_all
  unfold permSgn
  rw [hparity]
  have hq0 : q ≠ 0 := by omega
  cases invCount L % 2 == 0
  · simp [cast_negq hq0]
  · simp [cast_negq hq0]

def prodBts (q : ℕ) (bts : List ℕ) : ℕ :=
  bts.foldl (mulq q) 1

theorem prodBts_eq_prod {q : ℕ} (hq : 3 ≤ q) (bts : List ℕ)
    (hb : ∀ b ∈ bts, b = 1 ∨ b = q - 1) :
    (prodBts q bts = 1 ∨ prodBts q bts = q - 1) ∧
    ((prodBts q bts : ℕ) : ZMod q) = (bts.map (fun b : ℕ => (b : ZMod q))).prod := by
  have hq0 : q ≠ 0 := by omega
  have _ : NeZero q := ⟨hq0⟩
  have hgen : ∀ (acc : ℕ), (acc = 1 ∨ acc = q - 1) →
      (bts.foldl (mulq q) acc = 1 ∨ bts.foldl (mulq q) acc = q - 1) ∧
      ((bts.foldl (mulq q) acc : ℕ) : ZMod q) = (acc : ZMod q) * (bts.map (fun b : ℕ => (b : ZMod q))).prod := by
    induction bts with
    | nil =>
      intro acc hacc
      exact ⟨hacc, by simp⟩
    | cons b bs ih =>
      intro acc hacc
      have hb0 := hb b List.mem_cons_self
      have hmul_val : mulq q acc b = 1 ∨ mulq q acc b = q - 1 := by
        have hm1 : (mulq q acc b : ZMod q) = (acc : ZMod q) * (b : ZMod q) := cast_mulq hq0 _ _
        have hlt : mulq q acc b < q := mulq_lt (by omega) _ _
        rcases hacc with rfl | rfl <;> rcases hb0 with rfl | rfl
        · left
          rw [mulq, if_neg (by simp [hq0]), Nat.mul_one, Nat.mod_eq_of_lt (by omega)]
        · right
          rw [mulq, if_neg (by simp [hq0]), Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
        · right
          rw [mulq, if_neg (by simp [hq0]), Nat.mul_one, Nat.mod_eq_of_lt (by omega)]
        · left
          have hsub : ((q - 1 : ℕ) : ZMod q) = -1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ q), ZMod.natCast_self, zero_sub, Nat.cast_one]
          rw [hsub, show (-1 : ZMod q) * (-1 : ZMod q) = ((1 : ℕ) : ZMod q) from by ring] at hm1
          have hv := congrArg ZMod.val hm1
          rw [ZMod.val_natCast_of_lt hlt, ZMod.val_natCast_of_lt (by omega : 1 < q)] at hv
          exact hv
      have hih := ih (fun x hx => hb x (List.mem_cons_of_mem _ hx)) (mulq q acc b) hmul_val
      refine ⟨hih.1, ?_⟩
      rw [List.foldl_cons, hih.2, cast_mulq hq0, mul_assoc, List.map_cons, List.prod_cons]
  have h0 := hgen 1 (Or.inl rfl)
  simpa [prodBts] using h0

def deltaAt (q : ℕ) (reps : List ℕ) (lf : Leaf) (j : ℕ) : ℕ :=
  let cls := lf.2.1.getD j 0
  let a := lf.2.2.1.getD j 0
  let bt := lf.2.2.2.getD j 0
  mulq q a bt - reps.getD cls 0

def leafCoeffU (q p : ℕ) (lf : Leaf) : ℕ :=
  let lbls := lf.2.1
  let pRange := (List.range lbls.length).map (· + 1)
  if (lbls.length == p) && pRange.all (fun i => lbls.any (· == i)) then
    mulq q (permSgn q lbls) (prodBts q lf.2.2.2)
  else 0

def leafCoeffCU (q p : ℕ) (reps : List ℕ) (iStar cPos cBeta : ℕ) (lf : Leaf) : ℕ :=
  if iStar == 0 then
    mulq q cBeta (leafCoeffU q p lf)
  else
    let lbls := lf.2.1
    if !(lbls.length == p) then 0
    else
      let pIdx := List.range lbls.length
      let pRange := pIdx.map (· + 1)
      let pB := prodBts q lf.2.2.2
      if pRange.all (fun i => lbls.any (· == i)) then
        let j := lbls.findIdx (· == iStar)
        let s := permSgn q lbls
        let dC := cPos - reps.getD iStar 0
        let dJ := deltaAt q reps lf j
        let coeff := if dC == dJ then 0 else if dC == 1 then mulq q s pB else negq q (mulq q s pB)
        mulq q cBeta coeff
      else if lbls.any (· == 0) then
        let j := lbls.findIdx (· == 0)
        let lbls' := pIdx.map (fun idx => if idx == j then iStar else lbls.getD idx 0)
        if pRange.all (fun i => lbls'.any (· == i)) then
          negq q (mulq q cBeta (mulq q (permSgn q lbls') pB))
        else 0
      else if lbls.all (fun x => (1 ≤ x) && (x ≤ p) && !(x == iStar)) &&
              (pRange.filter (fun x => !(x == iStar))).all (fun x => lbls.any (· == x)) then
        let j := pIdx.findIdx (fun a => pIdx.any (fun b => (a < b) && (lbls.getD a 0 == lbls.getD b 0)))
        let k := pIdx.findIdx (fun b => (j < b) && (lbls.getD j 0 == lbls.getD b 0))
        let lbls' := pIdx.map (fun idx => if idx == j then iStar else lbls.getD idx 0)
        let s := permSgn q lbls'
        let dJ := deltaAt q reps lf j
        let dK := deltaAt q reps lf k
        let coeff := if dJ == dK then 0 else if dJ == 1 then negq q (mulq q s pB) else mulq q s pB
        mulq q cBeta coeff
      else 0

private theorem mulq_one_or_sub_one {q a b : ℕ} [Fact q.Prime] (hq : 5 ≤ q)
    (ha : a = 1 ∨ a = q - 1) (hb : b = 1 ∨ b = q - 1) :
    mulq q a b = 1 ∨ mulq q a b = q - 1 := by
  have hq0 : q ≠ 0 := by omega
  have _ : NeZero q := ⟨hq0⟩
  have hm := cast_mulq hq0 a b
  have hlt := mulq_lt (by omega : 0 < q) a b
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · left; simp [mulq, hq0, Nat.mod_eq_of_lt (by omega : 1 < q)]
  · right; simp [mulq, hq0, Nat.mod_eq_of_lt (by omega : q - 1 < q)]
  · right; simp [mulq, hq0, Nat.mod_eq_of_lt (by omega : q - 1 < q)]
  · left
    have hsub : ((q - 1 : ℕ) : ZMod q) = -1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), ZMod.natCast_self, zero_sub, Nat.cast_one]
    rw [hsub, show (-1 : ZMod q) * (-1 : ZMod q) = ((1 : ℕ) : ZMod q) from by ring] at hm
    have hv := congrArg ZMod.val hm
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_natCast_of_lt (by omega : 1 < q)] at hv
    exact hv

private theorem negq_one_or_sub_one {q a : ℕ} (hq : 5 ≤ q)
    (ha : a = 1 ∨ a = q - 1) :
    negq q a = 1 ∨ negq q a = q - 1 := by
  have hq0 : q ≠ 0 := by omega
  rcases ha with rfl | rfl
  · right; simp [negq, hq0, Nat.mod_eq_of_lt (by omega : 1 < q), Nat.mod_eq_of_lt (by omega : q - 1 < q)]
  · left
    unfold negq
    rw [if_neg (by simp [hq0]), Nat.mod_eq_of_lt (by omega : q - 1 < q),
      show q - (q - 1) = 1 from by omega, Nat.mod_eq_of_lt (by omega : 1 < q)]

theorem leafCoeffU_values {q p : ℕ} [Fact q.Prime] (hq : 5 ≤ q) (lf : Leaf)
    (hbts : ∀ b ∈ lf.2.2.2, b = 1 ∨ b = q - 1) :
    leafCoeffU q p lf = 0 ∨ leafCoeffU q p lf = 1 ∨ leafCoeffU q p lf = q - 1 := by
  unfold leafCoeffU
  dsimp only
  split_ifs
  · right
    exact mulq_one_or_sub_one hq (permSgn_values (by omega) _) (prodBts_eq_prod (by omega) _ hbts).1
  · exact Or.inl rfl

theorem leafCoeffCU_values {q p : ℕ} [Fact q.Prime] (hq : 5 ≤ q) (reps : List ℕ)
    (iStar cPos cBeta : ℕ) (hcBeta : cBeta = 1 ∨ cBeta = q - 1) (lf : Leaf)
    (hbts : ∀ b ∈ lf.2.2.2, b = 1 ∨ b = q - 1) :
    leafCoeffCU q p reps iStar cPos cBeta lf = 0 ∨
    leafCoeffCU q p reps iStar cPos cBeta lf = 1 ∨
    leafCoeffCU q p reps iStar cPos cBeta lf = q - 1 := by
  have hq0 : q ≠ 0 := by omega
  have hpB := (prodBts_eq_prod (by omega : 3 ≤ q) _ hbts).1
  have hu : ∀ x, x = 0 ∨ x = 1 ∨ x = q - 1 →
      mulq q cBeta x = 0 ∨ mulq q cBeta x = 1 ∨ mulq q cBeta x = q - 1 := by
    intro x hx
    rcases hx with rfl | hx
    · left; simp [mulq, hq0]
    · exact Or.inr (mulq_one_or_sub_one hq hcBeta hx)
  unfold leafCoeffCU
  dsimp only
  repeat' split_ifs
  all_goals
    first
    | exact Or.inl rfl
    | exact hu _ (leafCoeffU_values hq lf hbts)
    | exact hu _ (Or.inl rfl)
    | exact hu _ (Or.inr (mulq_one_or_sub_one hq (permSgn_values (by omega) _) hpB))
    | exact hu _ (Or.inr (negq_one_or_sub_one hq (mulq_one_or_sub_one hq (permSgn_values (by omega) _) hpB)))
    | exact Or.inr (negq_one_or_sub_one hq (mulq_one_or_sub_one hq hcBeta
        (mulq_one_or_sub_one hq (permSgn_values (by omega) _) hpB)))

def okNodes (L q p : ℕ) (nodes : List Node) : Bool :=
  (nodes.length ≤ L) &&
  ((nodes.map (fun nd => nd.1.length)).sum ≤ L * L) &&
  ((nodes.map (fun nd => nd.2.length)).sum ≤ L) &&
  nodes.all (fun nd =>
    (nd.1.length ≤ L) && nd.1.all (· ≤ q) &&
    (nd.2.length ≤ L) &&
    nd.2.all (fun lf =>
      lf.1 ≤ L &&
      lf.2.1.length ≤ p && lf.2.1.all (· ≤ p) &&
      lf.2.2.1.length ≤ p && lf.2.2.1.all (· ≤ q) &&
      lf.2.2.2.length ≤ p && lf.2.2.2.all (· ≤ q)))

def redChunk (allRange qRange : List ℕ) (q p D : ℕ) (reps : List ℕ) (chunk : List Node) : Node :=
  let vecs := chunk.map Prod.fst
  let alpha := findANontrivDep allRange qRange q D vecs reps
  let cRange := allRange.take chunk.length
  let dRange := allRange.take D
  let pRange := (allRange.take p).map (· + 1)
  let newVec := pRange.flatMap (fun i =>
    let terms := (cRange.filter (fun idx =>
      let a := alpha.getD idx 0
      !(a == 0) && ((classify q a).1 == i))).map (fun idx =>
      let a := alpha.getD idx 0
      let bt := (classify q a).2
      smul q bt (chunk.getD idx ([], [])).1)
    vsum q dRange terms)
  let newLeaves := cRange.flatMap (fun idx =>
    let a := alpha.getD idx 0
    if a == 0 then []
    else
      let cb := classify q a
      (chunk.getD idx ([], [])).2.map (fun lf =>
        (lf.1, cb.1 :: lf.2.1, a :: lf.2.2.1, cb.2 :: lf.2.2.2)))
  (newVec, newLeaves)

def redStepNode (allRange qRange : List ℕ) (q p : ℕ) (reps : List ℕ) (L : ℕ)
    (st : List Node × ℕ) (_step : ℕ) : List Node × ℕ :=
  let nodes := st.1
  let D := st.2
  let chunkSz := D + (p + 1)
  let numChunks := if chunkSz == 0 then 0 else nodes.length / chunkSz
  let nextNodes := (allRange.take numChunks).map (fun c =>
    redChunk allRange qRange q p D reps ((nodes.drop (c * chunkSz)).take chunkSz))
  let nextD := D * p
  if okNodes L q p nextNodes && (nextD ≤ L) then (nextNodes, nextD) else ([], 0)

def buildReducible (allRange qRange : List ℕ) (q p d' : ℕ) (reps : List ℕ)
    (V : List (List ℕ)) : Node :=
  let initNodes : List Node := (allRange.take V.length).map (fun idx => (V.getD idx [], [(idx, [], [], [])]))
  let finalSt := (allRange.take p).foldl (redStepNode allRange qRange q p reps allRange.length) (initNodes, d')
  let leaves := (finalSt.1.getD 0 ([], [])).2
  let u := leaves.foldl (fun acc lf =>
    let nxt := vadd q acc (smul q (leafCoeffU q p lf) (V.getD lf.1 []))
    if (nxt.length ≤ allRange.length) && nxt.all (· ≤ q) then nxt else []) (vzero (allRange.take d'))
  (u, leaves)

def mBlkNat (q d' : ℕ) : ℕ :=
  let p := (q + 3) / 4 - 1
  (d' + 1) * ((List.range p).map (fun j => p ^ j * d' + (p + 1))).prod

def batchSzNat (q d' : ℕ) : ℕ :=
  let p := (q + 3) / 4 - 1
  ((List.range p).map (fun j => p ^ j * d' + (p + 1))).prod

def signedZeroSum (allRange qRange : List ℕ) (q d' : ℕ) (V : List (List ℕ)) :
    List ℕ × List ℕ :=
  if d' == 0 then ([0], [])
  else
    let k := (q + 3) / 4
    let p := k - 1
    let reps := aReps qRange q
    let batchSz := V.length / (d' + 1)
    let batches := (allRange.take (d' + 1)).map (fun b =>
      let Vb := (V.drop (b * batchSz)).take batchSz
      buildReducible allRange qRange q p d' reps Vb)
    let U := batches.map Prod.fst
    let gamma := findDep allRange qRange q U
    let allLeaves := (allRange.take (d' + 1)).flatMap (fun b =>
      let c := gamma.getD b 0
      if c == 0 then []
      else
        let cb := classify q c
        let cPos := mulq q c cb.2
        ((batches.getD b ([], [])).2).map (fun lf =>
          (b * batchSz + lf.1, leafCoeffCU q p reps cb.1 cPos cb.2 lf)))
    let P := (allLeaves.filter (fun p => p.2 == 1)).map Prod.fst
    let N := (allLeaves.filter (fun p => p.2 == negq q 1)).map Prod.fst
    (P, N)

/-! ### Part B.1: Arithmetic bounds, `posLbls`, `Xnode`, `permToList`, `RedNodesInv`, `buildReducible_spec`, `coeffU_spec` -/

def chunkSzAt (p d' r : ℕ) : ℕ := p ^ r * d' + (p + 1)

def remBatchProd (p d' r : ℕ) : ℕ :=
  ((List.range (p - r)).map (fun j => p ^ (r + j) * d' + (p + 1))).prod

private theorem list_prod_range_succ_zero (f : ℕ → ℕ) (m : ℕ) :
    ((List.range (m + 1)).map f).prod = f 0 * ((List.range m).map (fun j => f (j + 1))).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, ih,
      List.range_succ (n := m), List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      mul_assoc]

theorem remBatchProd_zero (p d' : ℕ) :
    remBatchProd p d' 0 = ((List.range p).map (fun j => p ^ j * d' + (p + 1))).prod := by
  simp [remBatchProd]

theorem remBatchProd_self (p d' : ℕ) : remBatchProd p d' p = 1 := by
  simp [remBatchProd]

theorem remBatchProd_pos (p d' r : ℕ) : 0 < remBatchProd p d' r := by
  unfold remBatchProd
  apply List.prod_pos
  intro x hx
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
  omega

theorem remBatchProd_step {p d' r : ℕ} (hr : r < p) :
    remBatchProd p d' r = chunkSzAt p d' r * remBatchProd p d' (r + 1) := by
  unfold remBatchProd chunkSzAt
  have hsub : p - r = (p - (r + 1)) + 1 := by omega
  rw [hsub, list_prod_range_succ_zero]
  congr 2
  refine List.map_congr_left fun j _ => ?_
  rw [show r + (j + 1) = r + 1 + j from by omega]

theorem batchSzNat_eq (q d' : ℕ) :
    batchSzNat q d' = remBatchProd ((q + 3) / 4 - 1) d' 0 := by
  unfold batchSzNat
  rw [remBatchProd_zero]

theorem mBlkNat_eq (q d' : ℕ) : mBlkNat q d' = (d' + 1) * batchSzNat q d' := by
  simp [mBlkNat, batchSzNat]

theorem batchSzNat_pos (q d' : ℕ) : 0 < batchSzNat q d' := by
  rw [batchSzNat_eq]
  exact remBatchProd_pos _ _ _

theorem batchSzNat_le_mBlkNat (q d' : ℕ) : batchSzNat q d' ≤ mBlkNat q d' := by
  rw [mBlkNat_eq]
  exact Nat.le_mul_of_pos_left _ (by omega)

theorem remBatchProd_le_batch {p d' r : ℕ} (hr : r ≤ p) :
    remBatchProd p d' r ≤ remBatchProd p d' 0 := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    have hstep := remBatchProd_step (p := p) (d' := d') (r := r) (by omega)
    have h1 : 1 ≤ chunkSzAt p d' r := by unfold chunkSzAt; omega
    have hle1 : remBatchProd p d' (r + 1) ≤ chunkSzAt p d' r * remBatchProd p d' (r + 1) :=
      Nat.le_mul_of_pos_left _ h1
    rw [← hstep] at hle1
    exact hle1.trans (ih (by omega))

theorem chunkSzAt_le_remBatchProd {p d' r : ℕ} (hr : r < p) :
    chunkSzAt p d' r ≤ remBatchProd p d' r := by
  rw [remBatchProd_step hr]
  exact Nat.le_mul_of_pos_right _ (remBatchProd_pos _ _ _)

private theorem pow_sub_one_mul_le_rem {p d' : ℕ} (hp : 1 ≤ p) :
    ∀ m r, 1 ≤ m → r + m = p → p ^ (p - 1) * d' ≤ remBatchProd p d' r := by
  intro m
  induction m with
  | zero => intro _ hm; omega
  | succ m ih =>
    intro r _ hrp
    rcases m with _ | m
    · have hr : r = p - 1 := by omega
      subst hr
      have hstep := remBatchProd_step (p := p) (d' := d') (r := p - 1) (by omega)
      rw [hstep, show p - 1 + 1 = p from by omega, remBatchProd_self, mul_one]
      unfold chunkSzAt
      omega
    · have hrlt : r < p := by omega
      rw [remBatchProd_step hrlt]
      have h1 : 1 ≤ chunkSzAt p d' r := by unfold chunkSzAt; omega
      have hih := ih (r + 1) (by omega) (by omega)
      calc p ^ (p - 1) * d'
          = 1 * (p ^ (p - 1) * d') := (one_mul _).symm
        _ ≤ chunkSzAt p d' r * remBatchProd p d' (r + 1) := Nat.mul_le_mul h1 hih

theorem pow_mul_le_batchSz {p d' r : ℕ} (hp : 1 ≤ p) (_hd' : 1 ≤ d') (hr : r ≤ p) :
    p ^ r * d' ≤ remBatchProd p d' 0 := by
  have hpp : p ^ p * d' ≤ remBatchProd p d' 0 := by
    rcases eq_or_lt_of_le hp with rfl | hp2
    · rw [remBatchProd_zero, List.range_one]
      simp
    · have hbp := remBatchProd_step (p := p) (d' := d') (r := 0) (by omega)
      simp only [zero_add] at hbp
      rw [hbp]
      have hc0 : p ≤ chunkSzAt p d' 0 := by unfold chunkSzAt; omega
      have hrem1 : p ^ (p - 1) * d' ≤ remBatchProd p d' 1 :=
        pow_sub_one_mul_le_rem hp (p - 1) 1 (by omega) (by omega)
      have hmul : p * (p ^ (p - 1) * d') ≤ chunkSzAt p d' 0 * remBatchProd p d' 1 :=
        Nat.mul_le_mul hc0 hrem1
      have hpows : p * (p ^ (p - 1) * d') = p ^ p * d' := by
        rw [← mul_assoc, ← Nat.pow_succ', Nat.succ_eq_add_one, show p - 1 + 1 = p from by omega]
      omega
  have hpr : p ^ r * d' ≤ p ^ p * d' :=
    Nat.mul_le_mul_right d' (Nat.pow_le_pow_right hp hr)
  exact hpr.trans hpp

def posLbls (p : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: cs => (c - 1) * p ^ cs.length + posLbls p cs

theorem posLbls_lt (p : ℕ) (_hp : 1 ≤ p) (L : List ℕ) (hL : ∀ c ∈ L, 1 ≤ c ∧ c ≤ p) :
    posLbls p L < p ^ L.length := by
  induction L with
  | nil => simp [posLbls]
  | cons c cs ih =>
    have hc := hL c List.mem_cons_self
    have hcs := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    unfold posLbls
    rw [List.length_cons, Nat.pow_succ']
    have h1 : (c - 1) * p ^ cs.length + posLbls p cs < (c - 1 + 1) * p ^ cs.length := by
      rw [Nat.add_mul, one_mul]
      omega
    have h2 : (c - 1 + 1) * p ^ cs.length ≤ p * p ^ cs.length :=
      Nat.mul_le_mul_right _ (by omega)
    exact lt_of_lt_of_le h1 h2

noncomputable def Xnode (q p d' : ℕ) (vec : List ℕ) (L : List ℕ) : ℕ → ZMod q :=
  fun j => toV q vec (posLbls p L * d' + j)

noncomputable def leafTerm (q : ℕ) (V : List (List ℕ)) (j : ℕ) (lf : Leaf) : ZMod q :=
  ((prodBts q lf.2.2.2 : ℕ) : ZMod q) * toV q (V.getD lf.1 []) j

private theorem flatMap_blocks_length {α : Type*} (p D : ℕ) (f : ℕ → List α)
    (hf : ∀ i, 1 ≤ i → i ≤ p → (f i).length = D) :
    (((List.range p).map (· + 1)).flatMap f).length = p * D := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [List.range_succ, List.map_append, List.flatMap_append, List.length_append,
      List.map_singleton, List.flatMap_singleton]
    have ih' := ih (fun i hi1 hi2 => hf i hi1 (by omega))
    rw [ih', hf (p + 1) (by omega) le_rfl, Nat.succ_mul]

private theorem flatMap_blocks_lt {q : ℕ} (p : ℕ) (f : ℕ → List ℕ)
    (hf : ∀ i, 1 ≤ i → i ≤ p → ∀ a ∈ f i, a < q) :
    ∀ a ∈ ((List.range p).map (· + 1)).flatMap f, a < q := by
  intro a ha
  rw [List.mem_flatMap] at ha
  obtain ⟨i, hi, hai⟩ := ha
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hi
  rw [List.mem_range] at hr
  exact hf (r + 1) (by omega) (by omega) a hai

private theorem flatMap_blocks_getD {α : Type*} (d0 : α) (p D : ℕ) (f : ℕ → List α)
    (hf : ∀ i, 1 ≤ i → i ≤ p → (f i).length = D)
    {c off : ℕ} (hc1 : 1 ≤ c) (hcp : c ≤ p) (hoff : off < D) :
    (((List.range p).map (· + 1)).flatMap f).getD ((c - 1) * D + off) d0 = (f c).getD off d0 := by
  induction p generalizing c with
  | zero => omega
  | succ p ih =>
    rw [List.range_succ, List.map_append, List.flatMap_append, List.map_singleton, List.flatMap_singleton]
    set pref := ((List.range p).map (· + 1)).flatMap f
    have hplen : pref.length = p * D :=
      flatMap_blocks_length p D f (fun i hi1 hi2 => hf i hi1 (by omega))
    by_cases hle : c ≤ p
    · have hlt : (c - 1) * D + off < pref.length := by
        rw [hplen]
        have hmul : (c - 1) * D + D ≤ p * D := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right D (by omega)
        omega
      rw [List.getD_eq_getElem (pref ++ f (p + 1)) d0 (by simp; omega),
        List.getElem_append_left hlt, ← List.getD_eq_getElem pref d0 hlt]
      exact ih (fun i hi1 hi2 => hf i hi1 (by omega)) hc1 hle
    · have hc_eq : c = p + 1 := by omega
      subst hc_eq
      simp only [Nat.add_sub_cancel]
      have hge : pref.length ≤ p * D + off := by rw [hplen]; omega
      have htot : p * D + off < (pref ++ f (p + 1)).length := by
        rw [List.length_append, hplen, hf (p + 1) (by omega) le_rfl]
        omega
      rw [List.getD_eq_getElem (pref ++ f (p + 1)) d0 htot, List.getElem_append_right hge,
        List.getD_eq_getElem (f (p + 1)) d0 (by rw [hf (p + 1) (by omega) le_rfl]; exact hoff)]
      congr 1
      omega

private theorem func_list_sum_apply {α β : Type*} [AddCommMonoid β]
    (l : List (α → β)) (x : α) :
    l.sum x = (l.map (fun f => f x)).sum := by
  induction l with
  | nil => simp
  | cons f fs ih => simp [ih]

private theorem sum_toV_filter_range {q m : ℕ} (P : ℕ → Bool) (g : ℕ → List ℕ) (coord : ℕ) :
    ((((List.range m).filter P).map (fun idx => toV q (g idx))).sum) coord =
      ((List.range m).map (fun idx => if P idx = true then toV q (g idx) coord else 0)).sum := by
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append,
      List.map_append, List.sum_append, Pi.add_apply, ihm]
    simp only [List.filter_cons, List.filter_nil, List.map_singleton, List.sum_singleton]
    cases hPm : P m <;> simp [func_list_sum_apply]

private theorem list_sum_map_mul_left {α R : Type*} [NonUnitalNonAssocSemiring R]
    (l : List α) (c : R) (f : α → R) :
    c * (l.map f).sum = (l.map (fun x => c * f x)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [mul_add, ih]

private theorem list_sum_map_add {α M : Type*} [AddCommMonoid M]
    (l : List α) (f g : α → M) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    abel

private theorem list_sum_map_neg {α G : Type*} [AddCommGroup G]
    (l : List α) (f : α → G) :
    -(l.map f).sum = (l.map (fun x => -f x)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, neg_add, ih]

def permToList (p : ℕ) (σ : Equiv.Perm (Fin p)) : List ℕ :=
  (List.finRange p).map (fun j => (σ j).1 + 1)

theorem permToList_length (p : ℕ) (σ : Equiv.Perm (Fin p)) :
    (permToList p σ).length = p := by simp [permToList]

theorem permToList_getD (p : ℕ) (σ : Equiv.Perm (Fin p)) {j : ℕ} (hj : j < p) :
    (permToList p σ).getD j 0 = (σ ⟨j, hj⟩).1 + 1 := by
  unfold permToList
  rw [List.getD_eq_getElem _ 0 (by simp [hj]), List.getElem_map, List.getElem_finRange]
  simp

theorem permToList_nodup (p : ℕ) (σ : Equiv.Perm (Fin p)) :
    (permToList p σ).Nodup :=
  (List.nodup_finRange p).map (fun a b hab => σ.injective (Fin.ext (by omega)))

theorem permToList_mem_bounds (p : ℕ) (σ : Equiv.Perm (Fin p)) :
    ∀ x ∈ permToList p σ, 1 ≤ x ∧ x ≤ p := by
  intro x hx
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
  exact ⟨by omega, (σ j).2⟩

theorem permToList_isPerm (p : ℕ) (σ : Equiv.Perm (Fin p)) :
    ((List.range p).map (· + 1)).all (fun i => (permToList p σ).any (· == i)) = true := by
  rw [List.all_eq_true]
  intro i hi
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hi
  rw [List.mem_range] at hr
  rw [List.any_eq_true]
  refine ⟨r + 1, ?_, by simp⟩
  exact List.mem_map.2 ⟨σ.symm ⟨r, hr⟩, List.mem_finRange _, by simp⟩

theorem permToList_inj (p : ℕ) : Function.Injective (permToList p) := by
  intro σ₁ σ₂ h
  apply Equiv.ext
  intro j
  have h1 := congrArg (fun l => l.getD j.1 0) h
  rw [permToList_getD p σ₁ j.2, permToList_getD p σ₂ j.2, Fin.eta] at h1
  exact Fin.ext (by omega)

theorem isPerm_iff_exists_perm (p : ℕ) (lbls : List ℕ) (hlen : lbls.length = p)
    (hall : ((List.range p).map (· + 1)).all (fun i => lbls.any (· == i)) = true) :
    ∃! σ : Equiv.Perm (Fin p), permToList p σ = lbls := by
  have hex : ∀ i : Fin p, ∃ idx, idx < lbls.length ∧ lbls[idx]? = some (i.1 + 1) := by
    intro i
    rw [List.all_eq_true] at hall
    have hi : i.1 + 1 ∈ (List.range p).map (· + 1) := List.mem_map.2 ⟨i.1, List.mem_range.2 i.2, rfl⟩
    have hany := hall _ hi
    rw [List.any_eq_true] at hany
    obtain ⟨x, hxmem, hxeq⟩ := hany
    simp only [beq_iff_eq] at hxeq
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hxmem
    exact ⟨idx, hidx, by rw [List.getElem?_eq_getElem hidx, hxeq]⟩
  let g : Fin p → Fin p := fun i =>
    ⟨lbls.findIdx (· == i.1 + 1), by
      have hf : lbls.findIdx (· == i.1 + 1) < lbls.length := by
        rw [List.findIdx_lt_length]
        obtain ⟨idx, hidx, hget⟩ := hex i
        refine ⟨lbls[idx], List.getElem_mem hidx, ?_⟩
        rw [List.getElem?_eq_getElem hidx, Option.some.injEq] at hget
        simp [hget]
      omega⟩
  have hg_val : ∀ i : Fin p, lbls.getD (g i).1 0 = i.1 + 1 := by
    intro i
    have hfl : lbls.findIdx (· == i.1 + 1) < lbls.length := by
      have h2 := (g i).2
      dsimp only [g] at h2
      omega
    have hsat : (lbls[lbls.findIdx (· == i.1 + 1)] == i.1 + 1) = true :=
      List.findIdx_getElem (w := hfl)
    rw [List.getD_eq_getElem lbls 0 hfl]
    simp only [beq_iff_eq] at hsat
    exact hsat
  have hg_inj : Function.Injective g := by
    intro i₁ i₂ heq
    have h1 := hg_val i₁
    have h2 := hg_val i₂
    rw [heq] at h1
    exact Fin.ext (by omega)
  have hg_bij : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).2 ⟨hg_inj, rfl⟩
  let σ : Equiv.Perm (Fin p) := (Equiv.ofBijective g hg_bij).symm
  have hσ_eq : permToList p σ = lbls := by
    apply List.ext_getElem (by rw [permToList_length, hlen])
    intro j hj1 hj2
    have hjp : j < p := by omega
    rw [← List.getD_eq_getElem _ 0 hj1, ← List.getD_eq_getElem _ 0 hj2, permToList_getD p σ hjp]
    have hfix : g (σ ⟨j, hjp⟩) = ⟨j, hjp⟩ := (Equiv.ofBijective g hg_bij).apply_symm_apply ⟨j, hjp⟩
    have hv := hg_val (σ ⟨j, hjp⟩)
    rw [hfix] at hv
    exact hv.symm
  refine ⟨σ, hσ_eq, ?_⟩
  intro σ' hσ'
  exact permToList_inj p (hσ'.trans hσ_eq.symm)

theorem setAt_permToList_swap (p : ℕ) (σ : Equiv.Perm (Fin p)) (j₀ k₀ : Fin p) :
    permToList p (σ * Equiv.swap j₀ k₀) =
      (List.range p).map (fun i =>
        if i == j₀.1 then (permToList p σ).getD k₀.1 0
        else if i == k₀.1 then (permToList p σ).getD j₀.1 0
        else (permToList p σ).getD i 0) := by
  apply List.ext_getElem (by simp [permToList_length])
  intro idx h1 h2
  have hidx : idx < p := by simpa using h2
  rw [← List.getD_eq_getElem _ 0 h1, permToList_getD p (σ * Equiv.swap j₀ k₀) hidx]
  simp only [List.getElem_map, List.getElem_range]
  by_cases hj : idx = j₀.1
  · have hje : (⟨idx, hidx⟩ : Fin p) = j₀ := Fin.ext hj
    rw [if_pos (by simp [hj]), permToList_getD p σ k₀.2]
    simp [hje]
  · rw [if_neg (by simp [hj])]
    by_cases hk : idx = k₀.1
    · have hke : (⟨idx, hidx⟩ : Fin p) = k₀ := Fin.ext hk
      rw [if_pos (by simp [hk]), permToList_getD p σ j₀.2]
      simp [hke]
    · rw [if_neg (by simp [hk]), permToList_getD p σ hidx]
      have hne1 : (⟨idx, hidx⟩ : Fin p) ≠ j₀ := fun h => hj (congrArg Fin.val h)
      have hne2 : (⟨idx, hidx⟩ : Fin p) ≠ k₀ := fun h => hk (congrArg Fin.val h)
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]

private theorem range_succ_front (m : ℕ) :
    List.range (m + 1) = 0 :: (List.range m).map (· + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    conv_lhs => rw [List.range_succ, ih]
    conv_rhs => rw [List.range_succ, List.map_append, List.map_singleton]
    rw [List.cons_append]

private theorem chunks_flatten {α : Type*} (m chunkSz : ℕ) (l : List α)
    (hlen : l.length = m * chunkSz) :
    ((List.range m).map (fun c => (l.drop (c * chunkSz)).take chunkSz)).flatten = l := by
  induction m generalizing l with
  | zero =>
    simp only [Nat.zero_mul, List.length_eq_zero_iff] at hlen
    subst hlen; simp
  | succ m ih =>
    rw [range_succ_front, List.map_cons, Nat.zero_mul, List.drop_zero, List.flatten_cons, List.map_map]
    have hdrop_len : (l.drop chunkSz).length = m * chunkSz := by
      rw [List.length_drop, hlen, Nat.succ_mul]
      omega
    have ih' := ih (l.drop chunkSz) hdrop_len
    have hmap : List.map ((fun c => (l.drop (c * chunkSz)).take chunkSz) ∘ (· + 1)) (List.range m) =
        List.map (fun c => ((l.drop chunkSz).drop (c * chunkSz)).take chunkSz) (List.range m) := by
      refine List.map_congr_left fun c _ => ?_
      simp only [Function.comp_apply, List.drop_drop]
      rw [show chunkSz + c * chunkSz = (c + 1) * chunkSz from by ring]
    rw [hmap, ih', List.take_append_drop]

private theorem sublist_flatMap_of_sublist {α β : Type*} (l : List α) (g h : α → List β)
    (hsub : ∀ a ∈ l, (g a).Sublist (h a)) :
    (l.flatMap g).Sublist (l.flatMap h) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (hsub a List.mem_cons_self).append (ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)))

private theorem list_range_flatMap_getD {α β : Type*} (d0 : α) (l : List α) (g : α → List β) :
    (List.range l.length).flatMap (fun idx => g (l.getD idx d0)) = l.flatMap g := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, range_succ_front, List.flatMap_cons, List.getD_cons_zero,
      List.flatMap_cons, List.flatMap_map]
    congr 1

private theorem redChunk_origs_sublist (chunk : List Node) (P : ℕ → Bool) (f : ℕ → Leaf → Leaf)
    (hf : ∀ idx lf, (f idx lf).1 = lf.1) :
    ((((List.range chunk.length).flatMap (fun idx =>
      if P idx then [] else (chunk.getD idx ([], [])).2.map (f idx))).map Prod.fst)).Sublist
      ((chunk.flatMap Prod.snd).map Prod.fst) := by
  have hsub_gen : ∀ m ≤ chunk.length,
      ((((List.range m).flatMap (fun idx =>
        if P idx then [] else (chunk.getD idx ([], [])).2.map (f idx))).map Prod.fst)).Sublist
        ((((List.range m).flatMap (fun idx => (chunk.getD idx ([], [])).2)).map Prod.fst)) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.map_append,
        List.flatMap_append, List.map_append]
      refine (ih (by omega)).append ?_
      simp only [List.flatMap_singleton]
      by_cases hPm : P m = true
      · rw [if_pos hPm]
        simp
      · rw [if_neg hPm, List.map_map]
        have heq : (chunk.getD m ([], [])).2.map (Prod.fst ∘ f m) =
            (chunk.getD m ([], [])).2.map Prod.fst :=
          List.map_congr_left fun lf _ => hf m lf
        rw [heq]
  have h1 := hsub_gen chunk.length le_rfl
  have h2 : (List.range chunk.length).flatMap (fun idx => (chunk.getD idx ([], [])).2) =
      chunk.flatMap Prod.snd := list_range_flatMap_getD ([], []) chunk Prod.snd
  rwa [h2] at h1

private theorem redChunk_snd_sublist (L : ℕ) (qRange : List ℕ) (q p D : ℕ)
    (reps : List ℕ) (chunk : List Node) (hchunk : chunk.length ≤ L) :
    ((redChunk (List.range L) qRange q p D reps chunk).2.map Prod.fst).Sublist
      ((chunk.flatMap Prod.snd).map Prod.fst) := by
  unfold redChunk
  dsimp only
  rw [List.take_range, min_eq_left hchunk]
  exact redChunk_origs_sublist chunk
    (fun idx => (findANontrivDep (List.range L) qRange q D (chunk.map Prod.fst) reps).getD idx 0 == 0)
    (fun idx lf =>
      let a := (findANontrivDep (List.range L) qRange q D (chunk.map Prod.fst) reps).getD idx 0
      (lf.1, (classify q a).1 :: lf.2.1, a :: lf.2.2.1, (classify q a).2 :: lf.2.2.2))
    (fun _ _ => rfl)

def RedNodesInv (q p d' : ℕ) (reps : List ℕ) (V : List (List ℕ)) (r : ℕ) (st : List Node × ℕ) : Prop :=
  st.2 = p ^ r * d' ∧
  st.1.length = remBatchProd p d' r ∧
  (∀ nd ∈ st.1,
    nd.1.length = p ^ r * d' ∧ (∀ a ∈ nd.1, a < q) ∧
    (∀ lf ∈ nd.2,
      lf.1 < V.length ∧
      lf.2.1.length = r ∧ lf.2.2.1.length = r ∧ lf.2.2.2.length = r ∧
      (∀ c ∈ lf.2.1, c ≤ p) ∧
      (∀ b ∈ lf.2.2.2, b = 1 ∨ b = q - 1) ∧
      (∀ m < r, 1 ≤ lf.2.2.1.getD m 0 ∧ lf.2.2.1.getD m 0 < q ∧
        classify q (lf.2.2.1.getD m 0) = (lf.2.1.getD m 0, lf.2.2.2.getD m 0)))) ∧
  ((st.1.flatMap Prod.snd).map Prod.fst).Nodup ∧
  (∀ nd ∈ st.1, ∀ lbls : List ℕ, lbls.length = r → (∀ c ∈ lbls, c ≤ p) →
    ∃ lf ∈ nd.2, lf.2.1 = lbls) ∧
  (∀ nd ∈ st.1, ∀ lbls : List ℕ, lbls.length = r → (∀ c ∈ lbls, 1 ≤ c ∧ c ≤ p) → ∀ j < d',
    Xnode q p d' nd.1 lbls j =
      (nd.2.map (fun lf => if lf.2.1 = lbls then leafTerm q V j lf else 0)).sum) ∧
  (∀ nd ∈ st.1, ∀ m < r, ∀ Lpre Lpost : List ℕ,
    Lpre.length = m → Lpost.length = r - 1 - m →
    (∀ c ∈ Lpre, 1 ≤ c ∧ c ≤ p) → (∀ c ∈ Lpost, 1 ≤ c ∧ c ≤ p) → ∀ j < d',
    ((List.range p).map (fun y0 =>
      let y := y0 + 1
      ((reps.getD y 0 : ℕ) : ZMod q) * Xnode q p d' nd.1 (Lpre ++ [y] ++ Lpost) j)).sum =
    - (nd.2.map (fun lf => if lf.2.1 = Lpre ++ [0] ++ Lpost then leafTerm q V j lf else 0)).sum -
    ((List.range p).map (fun y0 =>
      let y := y0 + 1
      (nd.2.map (fun lf => if lf.2.1 = Lpre ++ [y] ++ Lpost then
        ((deltaAt q reps lf m : ℕ) : ZMod q) * leafTerm q V j lf else 0)).sum)).sum)

private theorem list_map_flatMap_sum {α β γ : Type*} [AddCommMonoid γ]
    (l : List α) (g : α → List β) (f : β → γ) :
    ((l.flatMap g).map f).sum = (l.map (fun x => ((g x).map f).sum)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem list_sum_map_comm {α β γ : Type*} [AddCommMonoid γ]
    (l₁ : List α) (l₂ : List β) (f : α → β → γ) :
    (l₁.map (fun x => (l₂.map (fun y => f x y)).sum)).sum =
      (l₂.map (fun y => (l₁.map (fun x => f x y)).sum)).sum := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← list_sum_map_add]

private theorem sum_range_eq_single {R : Type*} [AddCommMonoid R]
    (p t : ℕ) (f : ℕ → R) :
    ((List.range p).map (fun y0 => if t = y0 + 1 then f (y0 + 1) else 0)).sum =
      if 1 ≤ t ∧ t ≤ p then f t else 0 := by
  induction p with
  | zero => simp only [List.range_zero, List.map_nil, List.sum_nil]; split_ifs with h <;> [omega; rfl]
  | succ p ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih]
    by_cases ht : t = p + 1
    · subst ht
      rw [if_neg (by omega), if_pos rfl, if_pos (by omega), zero_add]
    · by_cases h1 : 1 ≤ t ∧ t ≤ p
      · rw [if_pos h1, if_neg ht, if_pos (by omega), add_zero]
      · rw [if_neg h1, if_neg ht, if_neg (by omega), add_zero]

private theorem finset_sum_range_eq_list_sum {R : Type*} [AddCommMonoid R]
    (n : ℕ) (f : ℕ → R) :
    (∑ i ∈ Finset.range n, f i) = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, ih]

private theorem list_map_zero_sum {α R : Type*} [AddCommMonoid R] (l : List α) :
    (l.map (fun _ => (0 : R))).sum = 0 := by
  induction l <;> simp [*]

private theorem finsum_list_map_swap {α β γ : Type*} [Fintype α] [AddCommMonoid γ]
    (l : List β) (f : α → β → γ) :
    ∑ a : α, (l.map (fun b => f a b)).sum = (l.map (fun b => ∑ a : α, f a b)).sum := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

private theorem leafTerm_cons_bt {q : ℕ} [Fact q.Prime] (hq : 5 ≤ q) (V : List (List ℕ)) (j : ℕ)
    (orig : ℕ) (lbls' alps' lbls alps bts : List ℕ) (bt : ℕ)
    (hbt : bt = 1 ∨ bt = q - 1) (hbts : ∀ b ∈ bts, b = 1 ∨ b = q - 1) :
    leafTerm q V j (orig, lbls', alps', bt :: bts) =
      (bt : ZMod q) * leafTerm q V j (orig, lbls, alps, bts) := by
  have h1 := (prodBts_eq_prod (by omega : 3 ≤ q) (bt :: bts)
    (fun b hb => (List.mem_cons.1 hb).elim (fun h => h ▸ hbt) (hbts b))).2
  have h2 := (prodBts_eq_prod (by omega : 3 ≤ q) bts hbts).2
  unfold leafTerm
  dsimp only
  rw [h1, List.map_cons, List.prod_cons, ← h2, mul_assoc]

private theorem classify_zero_coeff {q a : ℕ} [Fact q.Prime] (hq : 5 ≤ q)
    (ha1 : 1 ≤ a) (ha2 : a < q) (hc0 : (classify q a).1 = 0) :
    ((classify q a).2 : ZMod q) = (a : ZMod q) := by
  have hq0 : q ≠ 0 := by omega
  have _ : NeZero q := ⟨hq0⟩
  have hs := classify_spec hq ha1 ha2
  rcases hs.2.2.2.2.2.2.2.1 hc0 with rfl | rfl
  · have ha0 := classify_aReps hq le_rfl (by omega : 0 < (q + 3) / 4)
    have hr0 : (aReps (List.range q) q).getD 0 0 = 1 := by
      rw [aReps_getD hq le_rfl (by omega : 0 < (q + 3) / 4)]
      simp
    rw [hr0] at ha0
    rw [ha0]
  · unfold classify
    rw [if_neg (by simp [hq0]), Nat.mod_eq_of_lt ha2, if_neg (by omega)]
    dsimp only
    rw [cast_negq hq0, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ q), ZMod.natCast_self, zero_sub,
      Nat.cast_one]

private theorem redChunk_preserves {q p d' L r : ℕ} [Fact q.Prime]
    (hq : 5 ≤ q) (hp : p = (q + 3) / 4 - 1) (hd' : 1 ≤ d')
    (hqL : q ≤ L) (hbatchL : batchSzNat q d' ≤ L)
    (V : List (List ℕ)) (hr : r < p)
    (reps : List ℕ) (hreps : reps = aReps (List.range q) q)
    (chunk : List Node) (hchunk_len : chunk.length = chunkSzAt p d' r)
    (hchunk_wf : ∀ nd ∈ chunk,
      nd.1.length = p ^ r * d' ∧ (∀ a ∈ nd.1, a < q) ∧
      (∀ lf ∈ nd.2,
        lf.1 < V.length ∧
        lf.2.1.length = r ∧ lf.2.2.1.length = r ∧ lf.2.2.2.length = r ∧
        (∀ c ∈ lf.2.1, c ≤ p) ∧
        (∀ b ∈ lf.2.2.2, b = 1 ∨ b = q - 1) ∧
        (∀ m < r, 1 ≤ lf.2.2.1.getD m 0 ∧ lf.2.2.1.getD m 0 < q ∧
          classify q (lf.2.2.1.getD m 0) = (lf.2.1.getD m 0, lf.2.2.2.getD m 0))))
    (hchunk_cov : ∀ nd ∈ chunk, ∀ lbls : List ℕ, lbls.length = r → (∀ c ∈ lbls, c ≤ p) →
      ∃ lf ∈ nd.2, lf.2.1 = lbls)
    (hchunk_eq1 : ∀ nd ∈ chunk, ∀ lbls : List ℕ, lbls.length = r → (∀ c ∈ lbls, 1 ≤ c ∧ c ≤ p) → ∀ j < d',
      Xnode q p d' nd.1 lbls j =
        (nd.2.map (fun lf => if lf.2.1 = lbls then leafTerm q V j lf else 0)).sum)
    (hchunk_eq2 : ∀ nd ∈ chunk, ∀ m < r, ∀ Lpre Lpost : List ℕ,
      Lpre.length = m → Lpost.length = r - 1 - m →
      (∀ c ∈ Lpre, 1 ≤ c ∧ c ≤ p) → (∀ c ∈ Lpost, 1 ≤ c ∧ c ≤ p) → ∀ j < d',
      ((List.range p).map (fun y0 =>
        let y := y0 + 1
        ((reps.getD y 0 : ℕ) : ZMod q) * Xnode q p d' nd.1 (Lpre ++ [y] ++ Lpost) j)).sum =
      - (nd.2.map (fun lf => if lf.2.1 = Lpre ++ [0] ++ Lpost then leafTerm q V j lf else 0)).sum -
      ((List.range p).map (fun y0 =>
        let y := y0 + 1
        (nd.2.map (fun lf => if lf.2.1 = Lpre ++ [y] ++ Lpost then
          ((deltaAt q reps lf m : ℕ) : ZMod q) * leafTerm q V j lf else 0)).sum)).sum) :
    let ndNew := redChunk (List.range L) (List.range q) q p (p ^ r * d') reps chunk
    ndNew.1.length = p ^ (r + 1) * d' ∧ (∀ a ∈ ndNew.1, a < q) ∧
    (∀ lf ∈ ndNew.2,
      lf.1 < V.length ∧
      lf.2.1.length = r + 1 ∧ lf.2.2.1.length = r + 1 ∧ lf.2.2.2.length = r + 1 ∧
      (∀ c ∈ lf.2.1, c ≤ p) ∧
      (∀ b ∈ lf.2.2.2, b = 1 ∨ b = q - 1) ∧
      (∀ m < r + 1, 1 ≤ lf.2.2.1.getD m 0 ∧ lf.2.2.1.getD m 0 < q ∧
        classify q (lf.2.2.1.getD m 0) = (lf.2.1.getD m 0, lf.2.2.2.getD m 0))) ∧
    (∀ lbls : List ℕ, lbls.length = r + 1 → (∀ c ∈ lbls, c ≤ p) →
      ∃ lf ∈ ndNew.2, lf.2.1 = lbls) ∧
    (∀ lbls : List ℕ, lbls.length = r + 1 → (∀ c ∈ lbls, 1 ≤ c ∧ c ≤ p) → ∀ j < d',
      Xnode q p d' ndNew.1 lbls j =
        (ndNew.2.map (fun lf => if lf.2.1 = lbls then leafTerm q V j lf else 0)).sum) ∧
    (∀ m < r + 1, ∀ Lpre Lpost : List ℕ,
      Lpre.length = m → Lpost.length = r + 1 - 1 - m →
      (∀ c ∈ Lpre, 1 ≤ c ∧ c ≤ p) → (∀ c ∈ Lpost, 1 ≤ c ∧ c ≤ p) → ∀ j < d',
      ((List.range p).map (fun y0 =>
        let y := y0 + 1
        ((reps.getD y 0 : ℕ) : ZMod q) * Xnode q p d' ndNew.1 (Lpre ++ [y] ++ Lpost) j)).sum =
      - (ndNew.2.map (fun lf => if lf.2.1 = Lpre ++ [0] ++ Lpost then leafTerm q V j lf else 0)).sum -
      ((List.range p).map (fun y0 =>
        let y := y0 + 1
        (ndNew.2.map (fun lf => if lf.2.1 = Lpre ++ [y] ++ Lpost then
          ((deltaAt q reps lf m : ℕ) : ZMod q) * leafTerm q V j lf else 0)).sum)).sum) := by
  have hde := half_decomp hq
  have hp1 : 1 ≤ p := by rw [hp]; exact hde.2.1
  have hq0 : q ≠ 0 := by omega
  have hqpos : 0 < q := by omega
  set D := p ^ r * d'
  set k := p + 1
  have hk_eq : k = (q + 3) / 4 := by omega
  have hbatch_rem : remBatchProd p d' 0 ≤ L := by
    rw [hp, ← batchSzNat_eq]
    exact hbatchL
  have hchunk_le : chunk.length ≤ L := by
    rw [hchunk_len]
    have h1 : chunkSzAt p d' r ≤ remBatchProd p d' r := chunkSzAt_le_remBatchProd hr
    have h2 : remBatchProd p d' r ≤ remBatchProd p d' 0 := remBatchProd_le_batch hr.le
    exact h1.trans (h2.trans hbatch_rem)
  have hD_le : D ≤ L := by
    have h1 : D ≤ remBatchProd p d' 0 := pow_mul_le_batchSz hp1 hd' hr.le
    exact h1.trans hbatch_rem
  have hp_le : p ≤ L := by omega
  have hcRange : (List.range L).take chunk.length = List.range chunk.length := by
    rw [List.take_range, min_eq_left hchunk_le]
  have hdRange : (List.range L).take D = List.range D := by
    rw [List.take_range, min_eq_left hD_le]
  have hpRange : (List.range L).take p = List.range p := by
    rw [List.take_range, min_eq_left hp_le]
  set vecs := chunk.map Prod.fst
  have hvecs_len : vecs.length = chunk.length := by simp [vecs]
  have hchunk_mem : ∀ idx < chunk.length, chunk.getD idx ([], []) ∈ chunk := by
    intro idx hidx
    rw [List.getD_eq_getElem chunk ([], []) hidx]
    exact List.getElem_mem hidx
  have hvecs_wf : ∀ idx < chunk.length,
      (vecs.getD idx []).length = D ∧ ∀ a ∈ vecs.getD idx [], a < q := by
    intro idx hidx
    have hget : vecs.getD idx [] = (chunk.getD idx ([], [])).1 := by
      rw [List.getD_eq_getElem vecs [] (by rw [hvecs_len]; exact hidx),
        List.getD_eq_getElem chunk ([], []) hidx]
      simp [vecs]
    rw [hget]
    have hnd := hchunk_wf _ (hchunk_mem idx hidx)
    exact ⟨hnd.1, hnd.2.1⟩
  have hreps_len : reps.length = k := by
    rw [hreps, aReps_length hq le_rfl, hk_eq]
  have hreps_lt : ∀ x ∈ reps, x < q := by
    rw [hreps]; exact aReps_lt hq le_rfl
  have hDk : D + k ≤ chunk.length := by
    rw [hchunk_len]; unfold chunkSzAt; omega
  set alpha := findANontrivDep (List.range L) (List.range q) q D vecs reps
  have halpha := findANontrivDep_spec (q := q) (D := D) (E := chunk.length) (k := k) (L := L)
    (by omega) hqL hchunk_le hDk vecs hvecs_len hvecs_wf reps hreps_len hreps_lt
  rcases halpha with ⟨ha_len, ha_lt, ha_zero, ext, hext_len, hext_nd, hext_lt, hext_eq⟩
  have ha_getD_lt : ∀ idx, alpha.getD idx 0 < q := by
    intro idx
    by_cases hidx : idx < alpha.length
    · rw [List.getD_eq_getElem alpha 0 hidx]; exact ha_lt _ (List.getElem_mem hidx)
    · rw [List.getD_eq_default alpha 0 (by omega)]; exact hqpos
  let block : ℕ → List ℕ := fun i =>
    vsum q (List.range D) (((List.range chunk.length).filter (fun idx =>
      let a := alpha.getD idx 0
      !(a == 0) && ((classify q a).1 == i))).map (fun idx =>
      let a := alpha.getD idx 0
      let bt := (classify q a).2
      smul q bt (chunk.getD idx ([], [])).1))
  have hblock_spec : ∀ i, (block i).length = D ∧ (∀ a ∈ block i, a < q) ∧
      toV q (block i) =
        (((List.range chunk.length).filter (fun idx =>
          let a := alpha.getD idx 0
          !(a == 0) && ((classify q a).1 == i))).map (fun idx =>
          ((classify q (alpha.getD idx 0)).2 : ZMod q) • toV q (chunk.getD idx ([], [])).1)).sum := by
    intro i
    have hterms : ∀ v ∈ ((List.range chunk.length).filter (fun idx =>
        let a := alpha.getD idx 0
        !(a == 0) && ((classify q a).1 == i))).map (fun idx =>
        smul q (classify q (alpha.getD idx 0)).2 (chunk.getD idx ([], [])).1),
        v.length = D ∧ ∀ a ∈ v, a < q := by
      intro v hv
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.1 hv
      rw [List.mem_filter, List.mem_range] at hidx
      have hnd := hchunk_wf _ (hchunk_mem idx hidx.1)
      exact ⟨by rw [length_smul, hnd.1], smul_lt hqpos _ _⟩
    have hv := vsum_spec hqpos _ hterms
    refine ⟨hv.1, hv.2.1, ?_⟩
    rw [hv.2.2, List.map_map]
    congr 1
    refine List.map_congr_left fun idx _ => ?_
    exact toV_smul hq0 _ _
  have hndNew_eq : redChunk (List.range L) (List.range q) q p D reps chunk =
      (((List.range p).map (· + 1)).flatMap block,
       (List.range chunk.length).flatMap (fun idx =>
         let a := alpha.getD idx 0
         if a == 0 then []
         else
           let cb := classify q a
           (chunk.getD idx ([], [])).2.map (fun lf =>
             (lf.1, cb.1 :: lf.2.1, a :: lf.2.2.1, cb.2 :: lf.2.2.2)))) := by
    unfold redChunk
    rw [hcRange, hdRange, hpRange]
  rw [hndNew_eq]
  dsimp only
  have hX_split : ∀ c, 1 ≤ c → c ≤ p → ∀ cs : List ℕ, cs.length = r →
      (∀ x ∈ cs, 1 ≤ x ∧ x ≤ p) → ∀ j < d',
      Xnode q p d' (((List.range p).map (· + 1)).flatMap block) (c :: cs) j =
        ((List.range chunk.length).map (fun idx =>
          if alpha.getD idx 0 ≠ 0 ∧ (classify q (alpha.getD idx 0)).1 = c then
            ((classify q (alpha.getD idx 0)).2 : ZMod q) * Xnode q p d' (chunk.getD idx ([], [])).1 cs j
          else 0)).sum := by
    intro c hc1 hcp cs hcs_len hcs_b j hj
    have hpos_lt : posLbls p cs * d' + j < D := by
      have hpl := posLbls_lt p hp1 cs hcs_b
      rw [hcs_len] at hpl
      have hmul : posLbls p cs * d' + d' ≤ p ^ r * d' := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right d' hpl
      omega
    have hget : (((List.range p).map (· + 1)).flatMap block).getD
        (posLbls p (c :: cs) * d' + j) 0 =
        (block c).getD (posLbls p cs * d' + j) 0 := by
      change (((List.range p).map (· + 1)).flatMap block).getD
        (((c - 1) * p ^ cs.length + posLbls p cs) * d' + j) 0 = _
      rw [hcs_len, Nat.add_mul, mul_assoc, add_assoc]
      exact flatMap_blocks_getD 0 p D block (fun i _ _ => (hblock_spec i).1) hc1 hcp hpos_lt
    have hXv : Xnode q p d' (((List.range p).map (· + 1)).flatMap block) (c :: cs) j =
        toV q (block c) (posLbls p cs * d' + j) := by
      unfold Xnode toV
      rw [hget]
    rw [hXv, (hblock_spec c).2.2]
    have hmap_toV : (((List.range chunk.length).filter (fun idx =>
        !(alpha.getD idx 0 == 0) && ((classify q (alpha.getD idx 0)).1 == c))).map (fun idx =>
        ((classify q (alpha.getD idx 0)).2 : ZMod q) • toV q (chunk.getD idx ([], [])).1)).sum
        (posLbls p cs * d' + j) =
        ((List.range chunk.length).map (fun idx =>
          if (!(alpha.getD idx 0 == 0) && ((classify q (alpha.getD idx 0)).1 == c)) = true then
            ((classify q (alpha.getD idx 0)).2 : ZMod q) * Xnode q p d' (chunk.getD idx ([], [])).1 cs j
          else 0)).sum := by
      rw [func_list_sum_apply, List.map_map]
      induction chunk.length with
      | zero => simp
      | succ m ihm =>
        rw [List.range_succ, List.filter_append, List.map_append, List.sum_append,
          List.map_append, List.sum_append, ihm]
        congr 1
        simp only [List.filter_cons, List.filter_nil, List.map_singleton]
        by_cases hcond : (!(alpha.getD m 0 == 0) && ((classify q (alpha.getD m 0)).1 == c)) = true
        · rw [if_pos hcond, if_pos hcond]
          simp [Xnode, Function.comp_apply]
        · have hf : (!(alpha.getD m 0 == 0) && ((classify q (alpha.getD m 0)).1 == c)) = false :=
            Bool.eq_false_iff.2 hcond
          rw [if_neg hcond, hf]
          simp
    rw [hmap_toV]
    congr 1
    refine List.map_congr_left fun idx _ => ?_
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [flatMap_blocks_length p D block (fun i _ _ => (hblock_spec i).1)]
    rw [Nat.pow_succ']
    ring
  · exact flatMap_blocks_lt p block (fun i _ _ => (hblock_spec i).2.1)
  · intro lf hlf
    rw [List.mem_flatMap] at hlf
    obtain ⟨idx, hidx, hlf'⟩ := hlf
    rw [List.mem_range] at hidx
    by_cases ha0 : alpha.getD idx 0 = 0
    · rw [if_pos (by simp only [beq_iff_eq]; exact ha0)] at hlf'
      simp at hlf'
    · rw [if_neg (by simp only [beq_iff_eq]; exact ha0)] at hlf'
      obtain ⟨lf_c, hlf_c_mem, rfl⟩ := List.mem_map.1 hlf'
      have hwf_c := (hchunk_wf _ (hchunk_mem idx hidx)).2.2 lf_c hlf_c_mem
      have ha1 : 1 ≤ alpha.getD idx 0 := Nat.pos_of_ne_zero ha0
      have ha2 : alpha.getD idx 0 < q := ha_getD_lt idx
      have hcs := classify_spec hq ha1 ha2
      refine ⟨hwf_c.1, by simp [hwf_c.2.1], by simp [hwf_c.2.2.1], by simp [hwf_c.2.2.2.1], ?_, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.1 hc with rfl | hc'
        · have := hcs.1; omega
        · exact hwf_c.2.2.2.2.1 c hc'
      · intro b hb
        rcases List.mem_cons.1 hb with rfl | hb'
        · exact hcs.2.1
        · exact hwf_c.2.2.2.2.2.1 b hb'
      · intro m hm
        rcases m with _ | m
        · exact ⟨ha1, ha2, rfl⟩
        · exact hwf_c.2.2.2.2.2.2 m (by omega)
  · intro lbls hlen hbounds
    rcases lbls with _ | ⟨c, cs⟩
    · simp at hlen
    · have hc_lt : c < k := by have := hbounds c List.mem_cons_self; omega
      set idx := ext.getD c 0
      have hidx_mem : idx ∈ ext := by
        dsimp only [idx]
        rw [List.getD_eq_getElem ext 0 (by rw [hext_len]; exact hc_lt)]
        exact List.getElem_mem _
      have hidx_lt : idx < chunk.length := hext_lt idx hidx_mem
      have ha_eq : alpha.getD idx 0 = reps.getD c 0 := hext_eq c hc_lt
      have hca : classify q (alpha.getD idx 0) = (c, 1) := by
        rw [ha_eq, hreps]
        exact classify_aReps hq le_rfl (by omega)
      have hrep_pos : 1 ≤ reps.getD c 0 := by
        rw [hreps]
        exact (aReps_bounds hq le_rfl (by omega)).1
      have ha0 : alpha.getD idx 0 ≠ 0 := by omega
      obtain ⟨lf_c, hlf_c_mem, hlf_c_lbl⟩ :=
        hchunk_cov _ (hchunk_mem idx hidx_lt) cs (by simpa using hlen)
          (fun x hx => hbounds x (List.mem_cons_of_mem _ hx))
      refine ⟨(lf_c.1, (classify q (alpha.getD idx 0)).1 :: lf_c.2.1,
        alpha.getD idx 0 :: lf_c.2.2.1, (classify q (alpha.getD idx 0)).2 :: lf_c.2.2.2), ?_, ?_⟩
      · rw [List.mem_flatMap]
        refine ⟨idx, List.mem_range.2 hidx_lt, ?_⟩
        rw [if_neg (by simp only [beq_iff_eq]; exact ha0)]
        exact List.mem_map.2 ⟨lf_c, hlf_c_mem, rfl⟩
      · dsimp only
        rw [hlf_c_lbl, hca]
  · intro lbls hlen hbounds j hj
    rcases lbls with _ | ⟨c, cs⟩
    · simp at hlen
    · have hc := hbounds c List.mem_cons_self
      have hcs_len : cs.length = r := by simpa using hlen
      have hcs_b : ∀ x ∈ cs, 1 ≤ x ∧ x ≤ p := fun x hx => hbounds x (List.mem_cons_of_mem _ hx)
      rw [hX_split c hc.1 hc.2 cs hcs_len hcs_b j hj]
      rw [list_map_flatMap_sum]
      symm
      congr 1
      refine List.map_congr_left fun idx hidx => ?_
      rw [List.mem_range] at hidx
      by_cases ha0 : alpha.getD idx 0 = 0
      · rw [if_pos (by simp only [beq_iff_eq]; exact ha0), if_neg (fun h => h.1 ha0)]
        simp
      · have hc_wf := hchunk_wf _ (hchunk_mem idx hidx)
        have ha1 : 1 ≤ alpha.getD idx 0 := Nat.pos_of_ne_zero ha0
        have ha2 : alpha.getD idx 0 < q := ha_getD_lt idx
        have hbt := (classify_spec hq ha1 ha2).2.1
        rw [if_neg (by simp only [beq_iff_eq]; exact ha0)]
        by_cases hcb : (classify q (alpha.getD idx 0)).1 = c
        · rw [if_pos ⟨ha0, hcb⟩, List.map_map]
          have heq_f : (((chunk.getD idx ([], [])).2).map ((fun lf =>
              if lf.2.1 = c :: cs then leafTerm q V j lf else 0) ∘
              fun lf => (lf.1, (classify q (alpha.getD idx 0)).1 :: lf.2.1,
                alpha.getD idx 0 :: lf.2.2.1, (classify q (alpha.getD idx 0)).2 :: lf.2.2.2))) =
              ((chunk.getD idx ([], [])).2).map (fun lf =>
                ((classify q (alpha.getD idx 0)).2 : ZMod q) *
                  (if lf.2.1 = cs then leafTerm q V j lf else 0)) := by
            refine List.map_congr_left fun lf hlf => ?_
            have hlf_wf := hc_wf.2.2 lf hlf
            dsimp only [Function.comp_apply]
            have heq_lbl : (((classify q (alpha.getD idx 0)).1 :: lf.2.1) = c :: cs) ↔ (lf.2.1 = cs) := by
              rw [hcb]; simp
            by_cases hcs_eq : lf.2.1 = cs
            · rw [if_pos (heq_lbl.2 hcs_eq), if_pos hcs_eq]
              exact leafTerm_cons_bt hq V j lf.1 _ _ lf.2.1 lf.2.2.1 lf.2.2.2 _ hbt hlf_wf.2.2.2.2.2.1
            · rw [if_neg (mt heq_lbl.1 hcs_eq), if_neg hcs_eq, mul_zero]
          rw [heq_f, ← list_sum_map_mul_left,
            ← hchunk_eq1 _ (hchunk_mem idx hidx) cs hcs_len hcs_b j hj]
        · rw [if_neg (by intro h; exact hcb h.2), List.map_map]
          have hz : ∀ lf ∈ (chunk.getD idx ([], [])).2,
              ((fun lf => if lf.2.1 = c :: cs then leafTerm q V j lf else 0) ∘
                fun lf => (lf.1, (classify q (alpha.getD idx 0)).1 :: lf.2.1,
                  alpha.getD idx 0 :: lf.2.2.1, (classify q (alpha.getD idx 0)).2 :: lf.2.2.2)) lf = 0 := by
            intro lf _
            dsimp only [Function.comp_apply]
            rw [if_neg (by intro h; exact hcb (List.cons.inj h).1)]
          rw [List.map_congr_left hz]
          exact list_map_zero_sum _
  · intro m hm Lpre Lpost hLpre_len hLpost_len hLpre_b hLpost_b j hj
    have hrhs_decomp : ∀ (lbls : List ℕ) (F : Leaf → ZMod q),
        (((List.range chunk.length).flatMap (fun idx =>
          if (alpha.getD idx 0 == 0) = true then []
          else (chunk.getD idx ([], [])).2.map (fun lf =>
            (lf.1, (classify q (alpha.getD idx 0)).1 :: lf.2.1,
              alpha.getD idx 0 :: lf.2.2.1, (classify q (alpha.getD idx 0)).2 :: lf.2.2.2)))).map
          (fun lf => if lf.2.1 = lbls then F lf else 0)).sum =
        ((List.range chunk.length).map (fun idx =>
          if alpha.getD idx 0 = 0 then 0
          else ((chunk.getD idx ([], [])).2.map (fun lf =>
            if (classify q (alpha.getD idx 0)).1 :: lf.2.1 = lbls then
              F (lf.1, (classify q (alpha.getD idx 0)).1 :: lf.2.1,
                alpha.getD idx 0 :: lf.2.2.1, (classify q (alpha.getD idx 0)).2 :: lf.2.2.2)
            else 0)).sum)).sum := by
      intro lbls F
      rw [list_map_flatMap_sum]
      congr 1
      refine List.map_congr_left fun idx _ => ?_
      by_cases ha0 : alpha.getD idx 0 = 0
      · rw [if_pos (by simp only [beq_iff_eq]; exact ha0), if_pos ha0]
        simp
      · rw [if_neg (by simp only [beq_iff_eq]; exact ha0), if_neg ha0, List.map_map]
        rfl
    rcases m with _ | m'
    · have hLpre_nil : Lpre = [] := List.length_eq_zero_iff.1 hLpre_len
      subst hLpre_nil
      simp only [List.nil_append, List.singleton_append, Nat.add_sub_cancel, Nat.sub_zero] at hLpost_len ⊢
      have hlhs_1 : ((List.range p).map (fun y0 =>
          ((reps.getD (y0 + 1) 0 : ℕ) : ZMod q) *
            Xnode q p d' (((List.range p).map (· + 1)).flatMap block) ((y0 + 1) :: Lpost) j)).sum =
          ((List.range chunk.length).map (fun idx =>
            if alpha.getD idx 0 ≠ 0 ∧ 1 ≤ (classify q (alpha.getD idx 0)).1 then
              ((reps.getD (classify q (alpha.getD idx 0)).1 0 : ℕ) : ZMod q) *
                ((classify q (alpha.getD idx 0)).2 : ZMod q) *
                Xnode q p d' (chunk.getD idx ([], [])).1 Lpost j
            else 0)).sum := by
        have hstep1 : ((List.range p).map (fun y0 =>
            ((reps.getD (y0 + 1) 0 : ℕ) : ZMod q) *
              Xnode q p d' (((List.range p).map (· + 1)).flatMap block) ((y0 + 1) :: Lpost) j)).sum =
            ((List.range p).map (fun y0 =>
              ((List.range chunk.length).map (fun idx =>
                if (classify q (alpha.getD idx 0)).1 = y0 + 1 then
                  if alpha.getD idx 0 ≠ 0 then
                    ((reps.getD (y0 + 1) 0 : ℕ) : ZMod q) *
                      ((classify q (alpha.getD idx 0)).2 : ZMod q) *
                      Xnode q p d' (chunk.getD idx ([], [])).1 Lpost j
                  else 0
                else 0)).sum)).sum := by
          congr 1
          refine List.map_congr_left fun y0 hy0 => ?_
          rw [List.mem_range] at hy0
          rw [hX_split (y0 + 1) (by omega) (by omega) Lpost hLpost_len hLpost_b j hj,
            list_sum_map_mul_left]
          congr 1
          refine List.map_congr_left fun idx _ => ?_
          by_cases ha0 : alpha.getD idx 0 = 0
          · rw [if_neg (fun h => h.1 ha0), if_neg (not_not.2 ha0)]
            simp
          · by_cases hcy : (classify q (alpha.getD idx 0)).1 = y0 + 1
            · rw [if_pos ⟨ha0, hcy⟩, if_pos hcy, if_pos ha0, mul_assoc]
            · rw [if_neg (by intro h; exact hcy h.2), if_neg hcy, mul_zero]
        rw [hstep1, list_sum_map_comm]
        congr 1
        refine List.map_congr_left fun idx hidx => ?_
        rw [List.mem_range] at hidx
        rw [sum_range_eq_single p (classify q (alpha.getD idx 0)).1
          (fun y => if alpha.getD idx 0 ≠ 0 then
            ((reps.getD y 0 : ℕ) : ZMod q) * ((classify q (alpha.getD idx 0)).2 : ZMod q) *
              Xnode q p d' (chunk.getD idx ([], [])).1 Lpost j else 0)]
        by_cases ha0 : alpha.getD idx 0 = 0
        · simp only [ha0, ne_eq, not_true_eq_false, false_and, ↓reduceIte, ite_self]
        · have ha1 : 1 ≤ alpha.getD idx 0 := Nat.pos_of_ne_zero ha0
          have ha2 : alpha.getD idx 0 < q := ha_getD_lt idx
          have hcp : (classify q (alpha.getD idx 0)).1 ≤ p := by
            have := (classify_spec hq ha1 ha2).1; omega
          by_cases hc1 : 1 ≤ (classify q (alpha.getD idx 0)).1
          · rw [if_pos ⟨hc1, hcp⟩, if_pos ha0, if_pos ⟨ha0, hc1⟩]
          · rw [if_neg (by omega), if_neg (by omega)]
      have hpos_lt : posLbls p Lpost * d' + j < D := by
        have hpl := posLbls_lt p hp1 Lpost hLpost_b
        rw [hLpost_len] at hpl
        have hmul : posLbls p Lpost * d' + d' ≤ p ^ r * d' := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right d' hpl
        omega
      have hzero_list : ((List.range chunk.length).map (fun idx =>
          ((alpha.getD idx 0 : ℕ) : ZMod q) *
            Xnode q p d' (chunk.getD idx ([], [])).1 Lpost j)).sum = 0 := by
        have hz := ha_zero (posLbls p Lpost * d' + j) hpos_lt
        rw [finset_sum_range_eq_list_sum] at hz
        rw [← hz]
        congr 1
        refine List.map_congr_left fun idx hidx => ?_
        rw [List.mem_range] at hidx
        have hget : vecs.getD idx [] = (chunk.getD idx ([], [])).1 := by
          rw [List.getD_eq_getElem vecs [] (by rw [hvecs_len]; exact hidx),
            List.getD_eq_getElem chunk ([], []) hidx]
          simp [vecs]
        rw [hget]
        rfl
      have hsplit_zero : ((List.range chunk.length).map (fun idx =>
          ((alpha.getD idx 0 : ℕ) : ZMod q) *
            Xnode q p d' (chunk.getD idx ([], [])).1 Lpost j)).sum =
          ((List.range chunk.length).map (fun idx =>
            if alpha.getD idx 0 ≠ 0 ∧ 1 ≤ (classify q (alpha.getD idx 0)).1 then
              ((reps.getD (classify q (alpha.getD idx 0)).1 0 : ℕ) : ZMod q) *
                ((classify q (alpha.getD idx 0)).2 : ZMod q) *
                Xnode q p d' (chunk.getD idx ([], [])).1 Lpost j
            else 0)).sum +
          ((List.range chunk.length).map (fun idx =>
            if alpha.getD idx 0 ≠ 0 ∧ (classify q (alpha.getD idx 0)).1 = 0 then
              ((classify q (alpha.getD idx 0)).2 : ZMod q) *
                Xnode q p d' (chunk.getD idx ([], [])).1 Lpost j
            else 0)).sum +
          ((List.range chunk.length).map (fun idx =>
            if alpha.getD idx 0 ≠ 0 ∧ 1 ≤ (classify q (alpha.getD idx 0)).1 then
              ((mulq q (alpha.getD idx 0) (classify q (alpha.getD idx 0)).2 -
                  reps.getD (classify q (alpha.getD idx 0)).1 0 : ℕ) : ZMod q) *
                ((classify q (alpha.getD idx 0)).2 : ZMod q) *
                Xnode q p d' (chunk.getD idx ([], [])).1 Lpost j
            else 0)).sum := by
        rw [← list_sum_map_add, ← list_sum_map_add]
        congr 1
        refine List.map_congr_left fun idx hidx => ?_
        rw [List.mem_range] at hidx
        by_cases ha0 : alpha.getD idx 0 = 0
        · rw [if_neg (fun h => h.1 ha0), if_neg (fun h => h.1 ha0), if_neg (fun h => h.1 ha0), ha0]
          simp
        · have ha1 : 1 ≤ alpha.getD idx 0 := Nat.pos_of_ne_zero ha0
          have ha2 : alpha.getD idx 0 < q := ha_getD_lt idx
          by_cases hc0 : (classify q (alpha.getD idx 0)).1 = 0
          · rw [if_neg (by omega), if_pos ⟨ha0, hc0⟩, if_neg (by omega), zero_add, add_zero,
              classify_zero_coeff hq ha1 ha2 hc0]
          · have hc1 : 1 ≤ (classify q (alpha.getD idx 0)).1 := Nat.pos_of_ne_zero hc0
            rw [if_pos ⟨ha0, hc1⟩, if_neg (by omega), if_pos ⟨ha0, hc1⟩, add_zero]
            have hspec := classify_spec hq ha1 ha2
            have hLspec := hspec.2.2.2.2.2.2.2.2.2 q le_rfl hc1
            have hmul_eq := hspec.2.2.2.2.2.2.2.2.1
            have hLspec_le : reps.getD (classify q (alpha.getD idx 0)).1 0 ≤
                mulq q (alpha.getD idx 0) (classify q (alpha.getD idx 0)).2 := by
              rw [hreps]; exact hLspec.1
            have hy_sum : ((reps.getD (classify q (alpha.getD idx 0)).1 0 : ℕ) : ZMod q) +
                ((mulq q (alpha.getD idx 0) (classify q (alpha.getD idx 0)).2 -
                  reps.getD (classify q (alpha.getD idx 0)).1 0 : ℕ) : ZMod q) =
                ((mulq q (alpha.getD idx 0) (classify q (alpha.getD idx 0)).2 : ℕ) : ZMod q) := by
              rw [← Nat.cast_add, Nat.add_sub_of_le hLspec_le]
            rw [← add_mul, ← add_mul, hy_sum,
              mul_comm ((mulq q (alpha.getD idx 0) (classify q (alpha.getD idx 0)).2 : ℕ) : ZMod q)
                ((classify q (alpha.getD idx 0)).2 : ZMod q),
              ← hmul_eq]
      have hterm0 : ((List.range chunk.length).map (fun idx =>
          if alpha.getD idx 0 ≠ 0 ∧ (classify q (alpha.getD idx 0)).1 = 0 then
            ((classify q (alpha.getD idx 0)).2 : ZMod q) *
              Xnode q p d' (chunk.getD idx ([], [])).1 Lpost j
          else 0)).sum =
          (((List.range chunk.length).flatMap (fun idx =>
            if (alpha.getD idx 0 == 0) = true then []
            else (chunk.getD idx ([], [])).2.map (fun lf =>
              (lf.1, (classify q (alpha.getD idx 0)).1 :: lf.2.1,
                alpha.getD idx 0 :: lf.2.2.1, (classify q (alpha.getD idx 0)).2 :: lf.2.2.2)))).map
            (fun lf => if lf.2.1 = 0 :: Lpost then leafTerm q V j lf else 0)).sum := by
        rw [hrhs_decomp (0 :: Lpost) (leafTerm q V j)]
        congr 1
        refine List.map_congr_left fun idx hidx => ?_
        rw [List.mem_range] at hidx
        by_cases ha0 : alpha.getD idx 0 = 0
        · rw [if_neg (fun h => h.1 ha0), if_pos ha0]
        · have hc_wf := hchunk_wf _ (hchunk_mem idx hidx)
          have hbt := (classify_spec hq (Nat.pos_of_ne_zero ha0) (ha_getD_lt idx)).2.1
          by_cases hc0 : (classify q (alpha.getD idx 0)).1 = 0
          · rw [if_pos ⟨ha0, hc0⟩, if_neg ha0, hchunk_eq1 _ (hchunk_mem idx hidx) Lpost hLpost_len hLpost_b j hj,
              list_sum_map_mul_left]
            congr 1
            refine List.map_congr_left fun lf hlf => ?_
            have hlf_wf := hc_wf.2.2 lf hlf
            have heq_lbl : ((classify q (alpha.getD idx 0)).1 :: lf.2.1 = 0 :: Lpost) ↔ (lf.2.1 = Lpost) := by
              rw [hc0]; simp
            by_cases hcs_eq : lf.2.1 = Lpost
            · rw [if_pos hcs_eq, if_pos (heq_lbl.2 hcs_eq)]
              exact (leafTerm_cons_bt hq V j lf.1 _ _ lf.2.1 lf.2.2.1 lf.2.2.2 _ hbt hlf_wf.2.2.2.2.2.1).symm
            · rw [if_neg hcs_eq, if_neg (mt heq_lbl.1 hcs_eq), mul_zero]
          · rw [if_neg (by intro h; exact hc0 h.2), if_neg ha0]
            symm
            refine (congrArg List.sum (List.map_congr_left fun lf _ => ?_)).trans (list_map_zero_sum _)
            rw [if_neg (by intro h; exact hc0 (List.cons.inj h).1)]
      have hterm1 : ((List.range chunk.length).map (fun idx =>
          if alpha.getD idx 0 ≠ 0 ∧ 1 ≤ (classify q (alpha.getD idx 0)).1 then
            ((mulq q (alpha.getD idx 0) (classify q (alpha.getD idx 0)).2 -
                reps.getD (classify q (alpha.getD idx 0)).1 0 : ℕ) : ZMod q) *
              ((classify q (alpha.getD idx 0)).2 : ZMod q) *
              Xnode q p d' (chunk.getD idx ([], [])).1 Lpost j
          else 0)).sum =
          ((List.range p).map (fun y0 =>
            (((List.range chunk.length).flatMap (fun idx =>
              if (alpha.getD idx 0 == 0) = true then []
              else (chunk.getD idx ([], [])).2.map (fun lf =>
                (lf.1, (classify q (alpha.getD idx 0)).1 :: lf.2.1,
                  alpha.getD idx 0 :: lf.2.2.1, (classify q (alpha.getD idx 0)).2 :: lf.2.2.2)))).map
              (fun lf => if lf.2.1 = (y0 + 1) :: Lpost then
                ((deltaAt q reps lf 0 : ℕ) : ZMod q) * leafTerm q V j lf else 0)).sum)).sum := by
        have hstep_r : ((List.range p).map (fun y0 =>
            (((List.range chunk.length).flatMap (fun idx =>
              if (alpha.getD idx 0 == 0) = true then []
              else (chunk.getD idx ([], [])).2.map (fun lf =>
                (lf.1, (classify q (alpha.getD idx 0)).1 :: lf.2.1,
                  alpha.getD idx 0 :: lf.2.2.1, (classify q (alpha.getD idx 0)).2 :: lf.2.2.2)))).map
              (fun lf => if lf.2.1 = (y0 + 1) :: Lpost then
                ((deltaAt q reps lf 0 : ℕ) : ZMod q) * leafTerm q V j lf else 0)).sum)).sum =
            ((List.range p).map (fun y0 =>
              ((List.range chunk.length).map (fun idx =>
                if (classify q (alpha.getD idx 0)).1 = y0 + 1 then
                  if alpha.getD idx 0 ≠ 0 then
                    ((mulq q (alpha.getD idx 0) (classify q (alpha.getD idx 0)).2 -
                        reps.getD (classify q (alpha.getD idx 0)).1 0 : ℕ) : ZMod q) *
                      ((classify q (alpha.getD idx 0)).2 : ZMod q) *
                      Xnode q p d' (chunk.getD idx ([], [])).1 Lpost j
                  else 0
                else 0)).sum)).sum := by
          congr 1
          refine List.map_congr_left fun y0 hy0 => ?_
          rw [hrhs_decomp ((y0 + 1) :: Lpost) (fun lf => ((deltaAt q reps lf 0 : ℕ) : ZMod q) * leafTerm q V j lf)]
          congr 1
          refine List.map_congr_left fun idx hidx => ?_
          rw [List.mem_range] at hidx
          by_cases ha0 : alpha.getD idx 0 = 0
          · rw [if_pos ha0]
            split_ifs with _ h2
            · exact absurd ha0 h2
            · simp
            · simp
          · have hc_wf := hchunk_wf _ (hchunk_mem idx hidx)
            have hbt := (classify_spec hq (Nat.pos_of_ne_zero ha0) (ha_getD_lt idx)).2.1
            by_cases hcy : (classify q (alpha.getD idx 0)).1 = y0 + 1
            · rw [if_neg ha0, if_pos hcy, if_pos ha0,
                hchunk_eq1 _ (hchunk_mem idx hidx) Lpost hLpost_len hLpost_b j hj,
                list_sum_map_mul_left]
              congr 1
              refine List.map_congr_left fun lf hlf => ?_
              have hlf_wf := hc_wf.2.2 lf hlf
              have heq_lbl : ((classify q (alpha.getD idx 0)).1 :: lf.2.1 = (y0 + 1) :: Lpost) ↔ (lf.2.1 = Lpost) := by
                rw [hcy]; simp
              by_cases hcs_eq : lf.2.1 = Lpost
              · rw [if_pos (heq_lbl.2 hcs_eq), if_pos hcs_eq]
                have hdl : deltaAt q reps (lf.1, (classify q (alpha.getD idx 0)).1 :: lf.2.1,
                    alpha.getD idx 0 :: lf.2.2.1, (classify q (alpha.getD idx 0)).2 :: lf.2.2.2) 0 =
                    mulq q (alpha.getD idx 0) (classify q (alpha.getD idx 0)).2 -
                      reps.getD (classify q (alpha.getD idx 0)).1 0 := rfl
                rw [hdl, leafTerm_cons_bt hq V j lf.1 _ _ lf.2.1 lf.2.2.1 lf.2.2.2 _ hbt hlf_wf.2.2.2.2.2.1]
                ring
              · rw [if_neg (mt heq_lbl.1 hcs_eq), if_neg hcs_eq, mul_zero]
            · rw [if_neg ha0, if_neg hcy]
              refine (congrArg List.sum (List.map_congr_left fun lf _ => ?_)).trans (list_map_zero_sum _)
              rw [if_neg (by intro h; exact hcy (List.cons.inj h).1)]
        rw [hstep_r, list_sum_map_comm]
        congr 1
        refine List.map_congr_left fun idx hidx => ?_
        rw [List.mem_range] at hidx
        rw [sum_range_eq_single p (classify q (alpha.getD idx 0)).1
          (fun _ => if alpha.getD idx 0 ≠ 0 then
            ((mulq q (alpha.getD idx 0) (classify q (alpha.getD idx 0)).2 -
                reps.getD (classify q (alpha.getD idx 0)).1 0 : ℕ) : ZMod q) *
              ((classify q (alpha.getD idx 0)).2 : ZMod q) *
              Xnode q p d' (chunk.getD idx ([], [])).1 Lpost j else 0)]
        by_cases ha0 : alpha.getD idx 0 = 0
        · simp only [ha0, ne_eq, not_true_eq_false, false_and, ↓reduceIte, ite_self]
        · have hcp : (classify q (alpha.getD idx 0)).1 ≤ p := by
            have := (classify_spec hq (Nat.pos_of_ne_zero ha0) (ha_getD_lt idx)).1; omega
          by_cases hc1 : 1 ≤ (classify q (alpha.getD idx 0)).1
          · rw [if_pos ⟨ha0, hc1⟩, if_pos ⟨hc1, hcp⟩, if_pos ha0]
          · rw [if_neg (by omega), if_neg (by omega)]
      rw [hlhs_1]
      rw [hzero_list] at hsplit_zero
      have hsol : ((List.range chunk.length).map (fun idx =>
          if alpha.getD idx 0 ≠ 0 ∧ 1 ≤ (classify q (alpha.getD idx 0)).1 then
            ((reps.getD (classify q (alpha.getD idx 0)).1 0 : ℕ) : ZMod q) *
              ((classify q (alpha.getD idx 0)).2 : ZMod q) *
              Xnode q p d' (chunk.getD idx ([], [])).1 Lpost j
          else 0)).sum =
          - ((List.range chunk.length).map (fun idx =>
              if alpha.getD idx 0 ≠ 0 ∧ (classify q (alpha.getD idx 0)).1 = 0 then
                ((classify q (alpha.getD idx 0)).2 : ZMod q) *
                  Xnode q p d' (chunk.getD idx ([], [])).1 Lpost j
              else 0)).sum -
            ((List.range chunk.length).map (fun idx =>
              if alpha.getD idx 0 ≠ 0 ∧ 1 ≤ (classify q (alpha.getD idx 0)).1 then
                ((mulq q (alpha.getD idx 0) (classify q (alpha.getD idx 0)).2 -
                    reps.getD (classify q (alpha.getD idx 0)).1 0 : ℕ) : ZMod q) *
                  ((classify q (alpha.getD idx 0)).2 : ZMod q) *
                  Xnode q p d' (chunk.getD idx ([], [])).1 Lpost j
              else 0)).sum := by
        linear_combination -hsplit_zero
      rw [hsol, hterm0, hterm1]
    · rcases Lpre with _ | ⟨cHead, Lpre'⟩
      · simp at hLpre_len
      · have hch_b := hLpre_b cHead List.mem_cons_self
        have hLpre'_len : Lpre'.length = m' := by simpa using hLpre_len
        have hLpost_len' : Lpost.length = r - 1 - m' := by omega
        have hLpre'_b : ∀ c ∈ Lpre', 1 ≤ c ∧ c ≤ p := fun c hc => hLpre_b c (List.mem_cons_of_mem _ hc)
        have hm'_lt : m' < r := by omega
        have hlhs_2 : ((List.range p).map (fun y0 =>
            ((reps.getD (y0 + 1) 0 : ℕ) : ZMod q) *
              Xnode q p d' (((List.range p).map (· + 1)).flatMap block)
                ((cHead :: Lpre') ++ [y0 + 1] ++ Lpost) j)).sum =
            ((List.range chunk.length).map (fun idx =>
              if alpha.getD idx 0 ≠ 0 ∧ (classify q (alpha.getD idx 0)).1 = cHead then
                ((classify q (alpha.getD idx 0)).2 : ZMod q) *
                  ((List.range p).map (fun y0 =>
                    ((reps.getD (y0 + 1) 0 : ℕ) : ZMod q) *
                      Xnode q p d' (chunk.getD idx ([], [])).1 (Lpre' ++ [y0 + 1] ++ Lpost) j)).sum
              else 0)).sum := by
          have hsub_len : ∀ y0 ∈ List.range p, (Lpre' ++ [y0 + 1] ++ Lpost).length = r := by
            intro y0 _; simp [hLpre'_len, hLpost_len']; omega
          have hsub_b : ∀ y0 ∈ List.range p, ∀ c ∈ Lpre' ++ [y0 + 1] ++ Lpost, 1 ≤ c ∧ c ≤ p := by
            intro y0 hy0 c hc
            rw [List.mem_range] at hy0
            simp only [List.append_assoc, List.mem_append, List.mem_singleton] at hc
            rcases hc with h1 | rfl | h2
            · exact hLpre'_b c h1
            · exact ⟨by omega, by omega⟩
            · exact hLpost_b c h2
          have hstep1 : ((List.range p).map (fun y0 =>
              ((reps.getD (y0 + 1) 0 : ℕ) : ZMod q) *
                Xnode q p d' (((List.range p).map (· + 1)).flatMap block)
                  ((cHead :: Lpre') ++ [y0 + 1] ++ Lpost) j)).sum =
              ((List.range p).map (fun y0 =>
                ((List.range chunk.length).map (fun idx =>
                  if alpha.getD idx 0 ≠ 0 ∧ (classify q (alpha.getD idx 0)).1 = cHead then
                    ((classify q (alpha.getD idx 0)).2 : ZMod q) *
                      (((reps.getD (y0 + 1) 0 : ℕ) : ZMod q) *
                        Xnode q p d' (chunk.getD idx ([], [])).1 (Lpre' ++ [y0 + 1] ++ Lpost) j)
                  else 0)).sum)).sum := by
            congr 1
            refine List.map_congr_left fun y0 hy0 => ?_
            change ((reps.getD (y0 + 1) 0 : ℕ) : ZMod q) *
                Xnode q p d' (((List.range p).map (· + 1)).flatMap block)
                  (cHead :: (Lpre' ++ [y0 + 1] ++ Lpost)) j = _
            rw [hX_split cHead hch_b.1 hch_b.2 (Lpre' ++ [y0 + 1] ++ Lpost)
              (hsub_len y0 hy0) (hsub_b y0 hy0) j hj, list_sum_map_mul_left]
            congr 1
            refine List.map_congr_left fun idx _ => ?_
            split_ifs
            · ring
            · simp
          rw [hstep1, list_sum_map_comm]
          congr 1
          refine List.map_congr_left fun idx _ => ?_
          by_cases hcond : alpha.getD idx 0 ≠ 0 ∧ (classify q (alpha.getD idx 0)).1 = cHead
          · simp only [if_pos hcond, ← list_sum_map_mul_left]
          · rw [if_neg hcond]
            refine (congrArg List.sum (List.map_congr_left fun y0 _ => ?_)).trans (list_map_zero_sum _)
            rw [if_neg hcond]
        have hlhs_ih : ((List.range chunk.length).map (fun idx =>
            if alpha.getD idx 0 ≠ 0 ∧ (classify q (alpha.getD idx 0)).1 = cHead then
              ((classify q (alpha.getD idx 0)).2 : ZMod q) *
                ((List.range p).map (fun y0 =>
                  ((reps.getD (y0 + 1) 0 : ℕ) : ZMod q) *
                    Xnode q p d' (chunk.getD idx ([], [])).1 (Lpre' ++ [y0 + 1] ++ Lpost) j)).sum
            else 0)).sum =
            - ((List.range chunk.length).map (fun idx =>
                if alpha.getD idx 0 ≠ 0 ∧ (classify q (alpha.getD idx 0)).1 = cHead then
                  ((classify q (alpha.getD idx 0)).2 : ZMod q) *
                    ((chunk.getD idx ([], [])).2.map (fun lf =>
                      if lf.2.1 = Lpre' ++ [0] ++ Lpost then leafTerm q V j lf else 0)).sum
                else 0)).sum -
              ((List.range chunk.length).map (fun idx =>
                if alpha.getD idx 0 ≠ 0 ∧ (classify q (alpha.getD idx 0)).1 = cHead then
                  ((classify q (alpha.getD idx 0)).2 : ZMod q) *
                    ((List.range p).map (fun y0 =>
                      ((chunk.getD idx ([], [])).2.map (fun lf =>
                        if lf.2.1 = Lpre' ++ [y0 + 1] ++ Lpost then
                          ((deltaAt q reps lf m' : ℕ) : ZMod q) * leafTerm q V j lf
                        else 0)).sum)).sum
                else 0)).sum := by
          have hcomb : ((List.range chunk.length).map (fun idx =>
              if alpha.getD idx 0 ≠ 0 ∧ (classify q (alpha.getD idx 0)).1 = cHead then
                ((classify q (alpha.getD idx 0)).2 : ZMod q) *
                  ((List.range p).map (fun y0 =>
                    ((reps.getD (y0 + 1) 0 : ℕ) : ZMod q) *
                      Xnode q p d' (chunk.getD idx ([], [])).1 (Lpre' ++ [y0 + 1] ++ Lpost) j)).sum
              else 0)).sum =
              ((List.range chunk.length).map (fun idx =>
                -(if alpha.getD idx 0 ≠ 0 ∧ (classify q (alpha.getD idx 0)).1 = cHead then
                  ((classify q (alpha.getD idx 0)).2 : ZMod q) *
                    ((chunk.getD idx ([], [])).2.map (fun lf =>
                      if lf.2.1 = Lpre' ++ [0] ++ Lpost then leafTerm q V j lf else 0)).sum
                else 0) +
                -(if alpha.getD idx 0 ≠ 0 ∧ (classify q (alpha.getD idx 0)).1 = cHead then
                  ((classify q (alpha.getD idx 0)).2 : ZMod q) *
                    ((List.range p).map (fun y0 =>
                      ((chunk.getD idx ([], [])).2.map (fun lf =>
                        if lf.2.1 = Lpre' ++ [y0 + 1] ++ Lpost then
                          ((deltaAt q reps lf m' : ℕ) : ZMod q) * leafTerm q V j lf
                        else 0)).sum)).sum
                else 0))).sum := by
            congr 1
            refine List.map_congr_left fun idx hidx => ?_
            rw [List.mem_range] at hidx
            by_cases hcond : alpha.getD idx 0 ≠ 0 ∧ (classify q (alpha.getD idx 0)).1 = cHead
            · simp only [if_pos hcond]
              have he2 := hchunk_eq2 _ (hchunk_mem idx hidx) m' hm'_lt Lpre' Lpost hLpre'_len hLpost_len' hLpre'_b hLpost_b j hj
              dsimp only at he2
              rw [he2]
              ring
            · simp only [if_neg hcond, neg_zero, add_zero]
          rw [hcomb, list_sum_map_add, ← list_sum_map_neg, ← list_sum_map_neg]
          ring
        have hpart0 : ((List.range chunk.length).map (fun idx =>
            if alpha.getD idx 0 ≠ 0 ∧ (classify q (alpha.getD idx 0)).1 = cHead then
              ((classify q (alpha.getD idx 0)).2 : ZMod q) *
                ((chunk.getD idx ([], [])).2.map (fun lf =>
                  if lf.2.1 = Lpre' ++ [0] ++ Lpost then leafTerm q V j lf else 0)).sum
            else 0)).sum =
            (((List.range chunk.length).flatMap (fun idx =>
              if (alpha.getD idx 0 == 0) = true then []
              else (chunk.getD idx ([], [])).2.map (fun lf =>
                (lf.1, (classify q (alpha.getD idx 0)).1 :: lf.2.1,
                  alpha.getD idx 0 :: lf.2.2.1, (classify q (alpha.getD idx 0)).2 :: lf.2.2.2)))).map
              (fun lf => if lf.2.1 = (cHead :: Lpre') ++ [0] ++ Lpost then leafTerm q V j lf else 0)).sum := by
          rw [hrhs_decomp ((cHead :: Lpre') ++ [0] ++ Lpost) (leafTerm q V j)]
          congr 1
          refine List.map_congr_left fun idx hidx => ?_
          rw [List.mem_range] at hidx
          by_cases ha0 : alpha.getD idx 0 = 0
          · rw [if_neg (fun h => h.1 ha0), if_pos ha0]
          · have hc_wf := hchunk_wf _ (hchunk_mem idx hidx)
            have hbt := (classify_spec hq (Nat.pos_of_ne_zero ha0) (ha_getD_lt idx)).2.1
            by_cases hch : (classify q (alpha.getD idx 0)).1 = cHead
            · rw [if_pos ⟨ha0, hch⟩, if_neg ha0, list_sum_map_mul_left]
              congr 1
              refine List.map_congr_left fun lf hlf => ?_
              have hlf_wf := hc_wf.2.2 lf hlf
              have heq_lbl : ((classify q (alpha.getD idx 0)).1 :: lf.2.1 = (cHead :: Lpre') ++ [0] ++ Lpost) ↔
                  (lf.2.1 = Lpre' ++ [0] ++ Lpost) := by
                change ((classify q (alpha.getD idx 0)).1 :: lf.2.1 = cHead :: (Lpre' ++ [0] ++ Lpost)) ↔ _
                rw [hch]; simp
              by_cases hcs_eq : lf.2.1 = Lpre' ++ [0] ++ Lpost
              · rw [if_pos hcs_eq, if_pos (heq_lbl.2 hcs_eq)]
                exact (leafTerm_cons_bt hq V j lf.1 _ _ lf.2.1 lf.2.2.1 lf.2.2.2 _ hbt hlf_wf.2.2.2.2.2.1).symm
              · rw [if_neg hcs_eq, if_neg (mt heq_lbl.1 hcs_eq), mul_zero]
            · rw [if_neg (by intro h; exact hch h.2), if_neg ha0]
              symm
              refine (congrArg List.sum (List.map_congr_left fun lf _ => ?_)).trans (list_map_zero_sum _)
              rw [if_neg (by intro h; exact hch (List.cons.inj h).1)]
        have hpart1 : ((List.range chunk.length).map (fun idx =>
            if alpha.getD idx 0 ≠ 0 ∧ (classify q (alpha.getD idx 0)).1 = cHead then
              ((classify q (alpha.getD idx 0)).2 : ZMod q) *
                ((List.range p).map (fun y0 =>
                  ((chunk.getD idx ([], [])).2.map (fun lf =>
                    if lf.2.1 = Lpre' ++ [y0 + 1] ++ Lpost then
                      ((deltaAt q reps lf m' : ℕ) : ZMod q) * leafTerm q V j lf
                    else 0)).sum)).sum
            else 0)).sum =
            ((List.range p).map (fun y0 =>
              (((List.range chunk.length).flatMap (fun idx =>
                if (alpha.getD idx 0 == 0) = true then []
                else (chunk.getD idx ([], [])).2.map (fun lf =>
                  (lf.1, (classify q (alpha.getD idx 0)).1 :: lf.2.1,
                    alpha.getD idx 0 :: lf.2.2.1, (classify q (alpha.getD idx 0)).2 :: lf.2.2.2)))).map
                (fun lf => if lf.2.1 = (cHead :: Lpre') ++ [y0 + 1] ++ Lpost then
                  ((deltaAt q reps lf (m' + 1) : ℕ) : ZMod q) * leafTerm q V j lf else 0)).sum)).sum := by
          have hpush : ((List.range chunk.length).map (fun idx =>
              if alpha.getD idx 0 ≠ 0 ∧ (classify q (alpha.getD idx 0)).1 = cHead then
                ((classify q (alpha.getD idx 0)).2 : ZMod q) *
                  ((List.range p).map (fun y0 =>
                    ((chunk.getD idx ([], [])).2.map (fun lf =>
                      if lf.2.1 = Lpre' ++ [y0 + 1] ++ Lpost then
                        ((deltaAt q reps lf m' : ℕ) : ZMod q) * leafTerm q V j lf
                      else 0)).sum)).sum
              else 0)).sum =
              ((List.range chunk.length).map (fun idx =>
                ((List.range p).map (fun y0 =>
                  if alpha.getD idx 0 ≠ 0 ∧ (classify q (alpha.getD idx 0)).1 = cHead then
                    ((classify q (alpha.getD idx 0)).2 : ZMod q) *
                      ((chunk.getD idx ([], [])).2.map (fun lf =>
                        if lf.2.1 = Lpre' ++ [y0 + 1] ++ Lpost then
                          ((deltaAt q reps lf m' : ℕ) : ZMod q) * leafTerm q V j lf
                        else 0)).sum
                  else 0)).sum)).sum := by
            congr 1
            refine List.map_congr_left fun idx _ => ?_
            by_cases hcond : alpha.getD idx 0 ≠ 0 ∧ (classify q (alpha.getD idx 0)).1 = cHead
            · simp only [if_pos hcond, list_sum_map_mul_left]
            · rw [if_neg hcond]
              symm
              refine (congrArg List.sum (List.map_congr_left fun y0 _ => ?_)).trans (list_map_zero_sum _)
              rw [if_neg hcond]
          rw [hpush, list_sum_map_comm]
          congr 1
          refine List.map_congr_left fun y0 _ => ?_
          rw [hrhs_decomp ((cHead :: Lpre') ++ [y0 + 1] ++ Lpost)
            (fun lf => ((deltaAt q reps lf (m' + 1) : ℕ) : ZMod q) * leafTerm q V j lf)]
          congr 1
          refine List.map_congr_left fun idx hidx => ?_
          rw [List.mem_range] at hidx
          by_cases ha0 : alpha.getD idx 0 = 0
          · rw [if_neg (fun h => h.1 ha0), if_pos ha0]
          · have hc_wf := hchunk_wf _ (hchunk_mem idx hidx)
            have hbt := (classify_spec hq (Nat.pos_of_ne_zero ha0) (ha_getD_lt idx)).2.1
            by_cases hch : (classify q (alpha.getD idx 0)).1 = cHead
            · rw [if_pos ⟨ha0, hch⟩, if_neg ha0, list_sum_map_mul_left]
              congr 1
              refine List.map_congr_left fun lf hlf => ?_
              have hlf_wf := hc_wf.2.2 lf hlf
              have heq_lbl : ((classify q (alpha.getD idx 0)).1 :: lf.2.1 =
                  (cHead :: Lpre') ++ [y0 + 1] ++ Lpost) ↔ (lf.2.1 = Lpre' ++ [y0 + 1] ++ Lpost) := by
                change ((classify q (alpha.getD idx 0)).1 :: lf.2.1 =
                  cHead :: (Lpre' ++ [y0 + 1] ++ Lpost)) ↔ _
                rw [hch]; simp
              by_cases hcs_eq : lf.2.1 = Lpre' ++ [y0 + 1] ++ Lpost
              · rw [if_pos hcs_eq, if_pos (heq_lbl.2 hcs_eq)]
                have hdl : deltaAt q reps (lf.1, (classify q (alpha.getD idx 0)).1 :: lf.2.1,
                    alpha.getD idx 0 :: lf.2.2.1, (classify q (alpha.getD idx 0)).2 :: lf.2.2.2) (m' + 1) =
                    deltaAt q reps lf m' := rfl
                rw [hdl, leafTerm_cons_bt hq V j lf.1 _ _ lf.2.1 lf.2.2.1 lf.2.2.2 _ hbt hlf_wf.2.2.2.2.2.1]
                ring
              · rw [if_neg hcs_eq, if_neg (mt heq_lbl.1 hcs_eq), mul_zero]
            · rw [if_neg (by intro h; exact hch h.2), if_neg ha0]
              symm
              refine (congrArg List.sum (List.map_congr_left fun lf _ => ?_)).trans (list_map_zero_sum _)
              rw [if_neg (by intro h; exact hch (List.cons.inj h).1)]
        rw [hlhs_2, hlhs_ih, hpart0, hpart1]

private theorem sum_map_le_mul {α : Type*} (l : List α) (f : α → ℕ) (M : ℕ)
    (hf : ∀ x ∈ l, f x ≤ M) : (l.map f).sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have hx := hf x List.mem_cons_self
    have ih' := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    omega

private theorem nodup_lt_length_le {n : ℕ} (l : List ℕ) (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < n) :
    l.length ≤ n := by
  rw [← List.toFinset_card_of_nodup hnd]
  exact (Finset.card_le_card (Finset.subset_iff.2 fun x hx =>
    Finset.mem_range.2 (hlt x (List.mem_toFinset.1 hx)))).trans_eq (Finset.card_range n)

private theorem redStepNode_preserves {q p d' L r : ℕ} [Fact q.Prime]
    (hq : 5 ≤ q) (hp : p = (q + 3) / 4 - 1) (hd' : 1 ≤ d')
    (hqL : q ≤ L) (hbatchL : batchSzNat q d' ≤ L)
    (V : List (List ℕ)) (hVlen : V.length = batchSzNat q d')
    (reps : List ℕ) (hreps : reps = aReps (List.range q) q)
    (hr : r < p) (st : List Node × ℕ) (hinv : RedNodesInv q p d' reps V r st) (step : ℕ) :
    RedNodesInv q p d' reps V (r + 1) (redStepNode (List.range L) (List.range q) q p reps L st step) := by
  rcases hinv with ⟨hD, hlen, hwf, hnd, hcov, heq1, heq2⟩
  have hde := half_decomp hq
  have hp1 : 1 ≤ p := by rw [hp]; exact hde.2.1
  set nodes := st.1
  set D := st.2
  set chunkSz := D + (p + 1)
  have hchunkSz_eq : chunkSz = chunkSzAt p d' r := by simp [chunkSz, hD, chunkSzAt]
  have hchunkSz_ne : chunkSz ≠ 0 := by omega
  have hstep_len := remBatchProd_step (p := p) (d' := d') hr
  have hrem_div : nodes.length / chunkSz = remBatchProd p d' (r + 1) := by
    rw [hlen, hstep_len, ← hchunkSz_eq, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hchunkSz_ne)]
  have hbatch_rem : remBatchProd p d' 0 ≤ L := by
    rw [hp, ← batchSzNat_eq]
    exact hbatchL
  set numChunks := remBatchProd p d' (r + 1)
  have hnumChunks_le : numChunks ≤ L :=
    (remBatchProd_le_batch (p := p) (d' := d') (r := r + 1) (by omega)).trans hbatch_rem
  have htake_num : (List.range L).take numChunks = List.range numChunks := by
    rw [List.take_range, min_eq_left hnumChunks_le]
  let chunkAt : ℕ → List Node := fun c => (nodes.drop (c * chunkSz)).take chunkSz
  have hchunk_len : ∀ c < numChunks, (chunkAt c).length = chunkSz := by
    intro c hc
    rw [List.length_take, List.length_drop, min_eq_left]
    have hmul : (c + 1) * chunkSz ≤ numChunks * chunkSz := Nat.mul_le_mul_right chunkSz hc
    have hmul' : c * chunkSz + chunkSz ≤ nodes.length := by
      rw [hlen, hstep_len, ← hchunkSz_eq, mul_comm chunkSz numChunks]
      rw [Nat.succ_mul] at hmul
      exact hmul
    omega
  have hchunk_mem : ∀ c, ∀ nd ∈ chunkAt c, nd ∈ nodes := fun c nd hnd =>
    List.mem_of_mem_drop (List.mem_of_mem_take hnd)
  have hchunk_res : ∀ c < numChunks,
      let ndNew := redChunk (List.range L) (List.range q) q p D reps (chunkAt c)
      ndNew.1.length = p ^ (r + 1) * d' ∧ (∀ a ∈ ndNew.1, a < q) ∧
      (∀ lf ∈ ndNew.2,
        lf.1 < V.length ∧
        lf.2.1.length = r + 1 ∧ lf.2.2.1.length = r + 1 ∧ lf.2.2.2.length = r + 1 ∧
        (∀ c ∈ lf.2.1, c ≤ p) ∧
        (∀ b ∈ lf.2.2.2, b = 1 ∨ b = q - 1) ∧
        (∀ m < r + 1, 1 ≤ lf.2.2.1.getD m 0 ∧ lf.2.2.1.getD m 0 < q ∧
          classify q (lf.2.2.1.getD m 0) = (lf.2.1.getD m 0, lf.2.2.2.getD m 0))) ∧
      (∀ lbls : List ℕ, lbls.length = r + 1 → (∀ c ∈ lbls, c ≤ p) →
        ∃ lf ∈ ndNew.2, lf.2.1 = lbls) ∧
      (∀ lbls : List ℕ, lbls.length = r + 1 → (∀ c ∈ lbls, 1 ≤ c ∧ c ≤ p) → ∀ j < d',
        Xnode q p d' ndNew.1 lbls j =
          (ndNew.2.map (fun lf => if lf.2.1 = lbls then leafTerm q V j lf else 0)).sum) ∧
      (∀ m < r + 1, ∀ Lpre Lpost : List ℕ,
        Lpre.length = m → Lpost.length = r + 1 - 1 - m →
        (∀ c ∈ Lpre, 1 ≤ c ∧ c ≤ p) → (∀ c ∈ Lpost, 1 ≤ c ∧ c ≤ p) → ∀ j < d',
        ((List.range p).map (fun y0 =>
          let y := y0 + 1
          ((reps.getD y 0 : ℕ) : ZMod q) * Xnode q p d' ndNew.1 (Lpre ++ [y] ++ Lpost) j)).sum =
        - (ndNew.2.map (fun lf => if lf.2.1 = Lpre ++ [0] ++ Lpost then leafTerm q V j lf else 0)).sum -
        ((List.range p).map (fun y0 =>
          let y := y0 + 1
          (ndNew.2.map (fun lf => if lf.2.1 = Lpre ++ [y] ++ Lpost then
            ((deltaAt q reps lf m : ℕ) : ZMod q) * leafTerm q V j lf else 0)).sum)).sum) := by
    intro c hc
    rw [hD]
    exact redChunk_preserves hq hp hd' hqL hbatchL V hr reps hreps (chunkAt c)
      (by rw [hchunk_len c hc, hchunkSz_eq])
      (fun nd hnd => hwf nd (hchunk_mem c nd hnd))
      (fun nd hnd => hcov nd (hchunk_mem c nd hnd))
      (fun nd hnd => heq1 nd (hchunk_mem c nd hnd))
      (fun nd hnd => heq2 nd (hchunk_mem c nd hnd))
  set nextNodes := (List.range numChunks).map (fun c =>
    redChunk (List.range L) (List.range q) q p D reps (chunkAt c))
  have hnext_nodup : ((nextNodes.flatMap Prod.snd).map Prod.fst).Nodup := by
    set chunks := (List.range numChunks).map chunkAt
    have hflat : chunks.flatten = nodes := by
      apply chunks_flatten numChunks chunkSz nodes
      rw [hlen, hstep_len, ← hchunkSz_eq, mul_comm numChunks chunkSz]
    have hsub1 : (nextNodes.flatMap Prod.snd).map Prod.fst =
        chunks.flatMap (fun ch => (redChunk (List.range L) (List.range q) q p D reps ch).2.map Prod.fst) := by
      simp only [nextNodes, chunks, List.flatMap_map, List.map_flatMap]
    have hsub2 : (chunks.flatMap (fun ch =>
        (redChunk (List.range L) (List.range q) q p D reps ch).2.map Prod.fst)).Sublist
        (chunks.flatMap (fun ch => (ch.flatMap Prod.snd).map Prod.fst)) := by
      refine sublist_flatMap_of_sublist chunks _ _ fun ch hch => ?_
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hch
      rw [List.mem_range] at hc
      have hcl : (chunkAt c).length ≤ L := by
        rw [hchunk_len c hc, hchunkSz_eq]
        have h1 := chunkSzAt_le_remBatchProd (p := p) (d' := d') hr
        have h2 := remBatchProd_le_batch (p := p) (d' := d') hr.le
        exact h1.trans (h2.trans hbatch_rem)
      exact redChunk_snd_sublist L (List.range q) q p D reps (chunkAt c) hcl
    have hflat2 : chunks.flatMap (fun ch => (ch.flatMap Prod.snd).map Prod.fst) =
        (nodes.flatMap Prod.snd).map Prod.fst := by
      rw [← hflat]
      clear hflat hsub1 hsub2
      induction chunks with
      | nil => simp
      | cons ch chs ih => simp [List.flatten_cons, List.flatMap_append, List.map_append, ih]
    rw [← hsub1, hflat2] at hsub2
    exact hnd.sublist hsub2
  have hnextD_eq : D * p = p ^ (r + 1) * d' := by
    rw [hD, Nat.pow_succ']
    ring
  have hnextD_le : D * p ≤ L := by
    rw [hnextD_eq]
    exact (pow_mul_le_batchSz hp1 hd' (by omega : r + 1 ≤ p)).trans hbatch_rem
  have hok : okNodes L q p nextNodes = true := by
    have hlen_next : nextNodes.length = numChunks := by simp [nextNodes]
    have htot_leaves : (nextNodes.map (fun nd => nd.2.length)).sum ≤ L := by
      have hlen_eq : (nextNodes.map (fun nd => nd.2.length)).sum =
          ((nextNodes.flatMap Prod.snd).map Prod.fst).length := by
        simp [List.length_flatMap]
      rw [hlen_eq]
      refine (nodup_lt_length_le (n := V.length) _ hnext_nodup fun x hx => ?_).trans
        (by rw [hVlen]; exact hbatchL)
      obtain ⟨lf, hlf, rfl⟩ := List.mem_map.1 hx
      obtain ⟨nd, hnd_mem, hlf_mem⟩ := List.mem_flatMap.1 hlf
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hnd_mem
      rw [List.mem_range] at hc
      exact ((hchunk_res c hc).2.2.1 lf hlf_mem).1
    unfold okNodes
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨by rw [hlen_next]; exact hnumChunks_le, ?_⟩, htot_leaves⟩, ?_⟩
    · calc (nextNodes.map (fun nd => nd.1.length)).sum
          ≤ nextNodes.length * (p ^ (r + 1) * d') := sum_map_le_mul _ _ _ fun nd hnd_mem => by
            obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hnd_mem
            rw [List.mem_range] at hc
            exact (hchunk_res c hc).1.le
        _ = numChunks * (D * p) := by rw [hlen_next, hnextD_eq]
        _ ≤ L * L := Nat.mul_le_mul hnumChunks_le hnextD_le
    · intro nd hnd_mem
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hnd_mem
      rw [List.mem_range] at hc
      have hcr := hchunk_res c hc
      refine ⟨⟨⟨by rw [hcr.1, ← hnextD_eq]; exact hnextD_le,
          fun a ha => (hcr.2.1 a ha).le⟩, ?_⟩, ?_⟩
      · have hnd_le_sum : (redChunk (List.range L) (List.range q) q p D reps (chunkAt c)).2.length ≤
            (nextNodes.map (fun nd => nd.2.length)).sum :=
          List.le_sum_of_mem (List.mem_map.2 ⟨_, hnd_mem, rfl⟩)
        exact hnd_le_sum.trans htot_leaves
      · intro lf hlf
        have hlf_r := hcr.2.2.1 lf hlf
        refine ⟨⟨⟨⟨⟨⟨hlf_r.1.le.trans (by rw [hVlen]; exact hbatchL), by omega⟩,
            fun x hx => hlf_r.2.2.2.2.1 x hx⟩, by omega⟩, fun a ha => ?_⟩, by omega⟩,
          fun b hb => (hlf_r.2.2.2.2.2.1 b hb).elim (fun h => by omega) (fun h => by omega)⟩
        obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 ha
        rw [hlf_r.2.2.1] at hm
        rw [← List.getD_eq_getElem lf.2.2.1 0 (by rw [hlf_r.2.2.1]; exact hm)]
        exact (hlf_r.2.2.2.2.2.2 m hm).2.1.le
  have hnum_eq : (if (chunkSz == 0) = true then 0 else nodes.length / chunkSz) =
      remBatchProd p d' (r + 1) := by
    rw [if_neg (by simp [hchunkSz_ne]), hrem_div]
  have hstep_eq : redStepNode (List.range L) (List.range q) q p reps L st step =
      (nextNodes, D * p) := by
    unfold redStepNode
    dsimp only
    rw [hnum_eq, htake_num]
    change (if okNodes L q p nextNodes && decide (D * p ≤ L) then (nextNodes, D * p) else ([], 0)) = _
    rw [if_pos (by simp [hok, hnextD_le])]
  rw [hstep_eq]
  refine ⟨hnextD_eq, by simp [nextNodes, numChunks], ?_, hnext_nodup, ?_, ?_, ?_⟩
  · intro nd hnd_mem
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hnd_mem
    rw [List.mem_range] at hc
    exact ⟨(hchunk_res c hc).1, (hchunk_res c hc).2.1, (hchunk_res c hc).2.2.1⟩
  · intro nd hnd_mem
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hnd_mem
    rw [List.mem_range] at hc
    exact (hchunk_res c hc).2.2.2.1
  · intro nd hnd_mem
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hnd_mem
    rw [List.mem_range] at hc
    exact (hchunk_res c hc).2.2.2.2.1
  · intro nd hnd_mem
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hnd_mem
    rw [List.mem_range] at hc
    exact (hchunk_res c hc).2.2.2.2.2

theorem buildReducible_spec {q d' L : ℕ} [Fact q.Prime]
    (hq : 5 ≤ q) (hd' : 1 ≤ d') (hqL : q ≤ L) (hbatchL : batchSzNat q d' ≤ L)
    (V : List (List ℕ)) (hVlen : V.length = batchSzNat q d')
    (hV : ∀ idx < V.length, (V.getD idx []).length = d' ∧ ∀ a ∈ V.getD idx [], a < q) :
    let p := (q + 3) / 4 - 1
    let reps := aReps (List.range q) q
    let initNodes : List Node := ((List.range L).take V.length).map (fun idx => (V.getD idx [], [(idx, [], [], [])]))
    let finalSt := ((List.range L).take p).foldl (redStepNode (List.range L) (List.range q) q p reps L) (initNodes, d')
    let res := buildReducible (List.range L) (List.range q) q p d' reps V
    RedNodesInv q p d' reps V p finalSt ∧
    res.2 = (finalSt.1.getD 0 ([], [])).2 ∧
    res.1.length = d' ∧ (∀ a ∈ res.1, a < q) ∧
    (∀ j < d', toV q res.1 j =
      (res.2.map (fun lf => ((leafCoeffU q p lf : ℕ) : ZMod q) * toV q (V.getD lf.1 []) j)).sum) := by
  have hde := half_decomp hq
  set p := (q + 3) / 4 - 1
  have hp1 : 1 ≤ p := hde.2.1
  have hq0 : q ≠ 0 := by omega
  have hqpos : 0 < q := by omega
  set reps := aReps (List.range q) q
  have hVL : V.length ≤ L := by rw [hVlen]; exact hbatchL
  have hpL : p ≤ L := by omega
  have hvRange : (List.range L).take V.length = List.range V.length := by
    rw [List.take_range, min_eq_left hVL]
  have hpRange : (List.range L).take p = List.range p := by
    rw [List.take_range, min_eq_left hpL]
  set initNodes : List Node := ((List.range L).take V.length).map (fun idx => (V.getD idx [], [(idx, [], [], [])]))
  have hinit_eq : initNodes = (List.range V.length).map (fun idx => (V.getD idx [], [(idx, [], [], [])])) := by
    dsimp only [initNodes]
    rw [hvRange]
  have hinv0 : RedNodesInv q p d' reps V 0 (initNodes, d') := by
    rw [hinit_eq]
    refine ⟨by simp, by rw [List.length_map, List.length_range, hVlen, batchSzNat_eq], ?_, ?_, ?_, ?_, ?_⟩
    · intro nd hnd
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.1 hnd
      rw [List.mem_range] at hidx
      have hVi := hV idx hidx
      refine ⟨by simpa using hVi.1, hVi.2, ?_⟩
      intro lf hlf
      rw [List.mem_singleton] at hlf
      subst hlf
      refine ⟨hidx, rfl, rfl, rfl, fun c hc => by simp at hc, fun b hb => by simp at hb,
        fun m hm => by omega⟩
    · have hflat : (((List.range V.length).map (fun idx => (V.getD idx [], ([(idx, [], [], [])] : List Leaf)))).flatMap
          Prod.snd).map Prod.fst = List.range V.length := by
        rw [List.flatMap_map]
        induction List.range V.length with
        | nil => rfl
        | cons x xs ih => simp [ih]
      rw [hflat]
      exact List.nodup_range
    · intro nd hnd lbls hlen _
      obtain ⟨idx, _, rfl⟩ := List.mem_map.1 hnd
      rw [List.length_eq_zero_iff] at hlen
      subst hlen
      exact ⟨(idx, [], [], []), List.mem_singleton.2 rfl, rfl⟩
    · intro nd hnd lbls hlen _ j _
      obtain ⟨idx, _, rfl⟩ := List.mem_map.1 hnd
      rw [List.length_eq_zero_iff] at hlen
      subst hlen
      dsimp only
      rw [List.map_singleton, List.sum_singleton, if_pos rfl]
      unfold Xnode leafTerm posLbls
      have hp1_eq : ((prodBts q [] : ℕ) : ZMod q) = 1 := by simp [prodBts]
      simp [hp1_eq]
    · intro _ _ m hm; omega
  have hprefix : ∀ t ≤ p,
      RedNodesInv q p d' reps V t
        ((List.range t).foldl (redStepNode (List.range L) (List.range q) q p reps L) (initNodes, d')) := by
    intro t ht
    induction t with
    | zero => exact hinv0
    | succ t ih =>
      rw [List.range_succ, List.foldl_concat]
      exact redStepNode_preserves hq rfl hd' hqL hbatchL V hVlen reps rfl (by omega) _ (ih (by omega)) t
  have hfinal_inv := hprefix p le_rfl
  set finalSt := ((List.range L).take p).foldl (redStepNode (List.range L) (List.range q) q p reps L) (initNodes, d')
  have hfinalSt_eq : finalSt =
      (List.range p).foldl (redStepNode (List.range L) (List.range q) q p reps L) (initNodes, d') := by
    simp [finalSt, hpRange]
  rw [← hfinalSt_eq] at hfinal_inv
  set leaves := (finalSt.1.getD 0 ([], [])).2
  have hfinal_len1 : finalSt.1.length = 1 := by
    rw [hfinal_inv.2.1, remBatchProd_self]
  have hfinal_mem : finalSt.1.getD 0 ([], []) ∈ finalSt.1 := by
    rw [List.getD_eq_getElem finalSt.1 ([], []) (by omega)]
    exact List.getElem_mem _
  have hleaves_wf : ∀ lf ∈ leaves, lf.1 < V.length := fun lf hlf =>
    ((hfinal_inv.2.2.1 _ hfinal_mem).2.2 lf hlf).1
  have hd'_le_L : d' ≤ L := by
    have h1 := pow_mul_le_batchSz hp1 hd' (r := 0) (by omega)
    rw [Nat.pow_zero, one_mul, ← batchSzNat_eq] at h1
    exact h1.trans hbatchL
  have hdRange : (List.range L).take d' = List.range d' := by
    rw [List.take_range, min_eq_left hd'_le_L]
  have hu_gen : ∀ (l : List Leaf) (hl : ∀ lf ∈ l, lf.1 < V.length) (acc : List ℕ),
      acc.length = d' → (∀ a ∈ acc, a < q) →
      let u := l.foldl (fun acc lf =>
        let nxt := vadd q acc (smul q (leafCoeffU q p lf) (V.getD lf.1 []))
        if (nxt.length ≤ (List.range L).length) && nxt.all (· ≤ q) then nxt else []) acc
      u.length = d' ∧ (∀ a ∈ u, a < q) ∧
      toV q u = toV q acc + (l.map (fun lf => ((leafCoeffU q p lf : ℕ) : ZMod q) • toV q (V.getD lf.1 []))).sum := by
    intro l
    induction l with
    | nil =>
      intro _ acc hlen hlt
      exact ⟨hlen, hlt, by simp⟩
    | cons lf l ih =>
      intro hl acc hlen hlt
      have hlf_lt := hl lf List.mem_cons_self
      have hVlf := hV lf.1 hlf_lt
      set nxt := vadd q acc (smul q (leafCoeffU q p lf) (V.getD lf.1 []))
      have hnxt_len : nxt.length = d' := by
        rw [length_vadd _ _ _ (by rw [hlen, length_smul, hVlf.1]), hlen]
      have hnxt_lt : ∀ a ∈ nxt, a < q := vadd_lt hqpos _ _
      have hguard : ((nxt.length ≤ (List.range L).length) && nxt.all (· ≤ q)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_range]
        exact ⟨hnxt_len ▸ hd'_le_L, fun a ha => (hnxt_lt a ha).le⟩
      have hih := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) nxt hnxt_len hnxt_lt
      simp only [List.foldl_cons]
      have hfold_eq : (if (nxt.length ≤ (List.range L).length) && nxt.all (· ≤ q) then nxt else []) = nxt :=
        if_pos hguard
      rw [hfold_eq]
      refine ⟨hih.1, hih.2.1, ?_⟩
      rw [hih.2.2, toV_vadd hq0 acc _ (by rw [hlen, length_smul, hVlf.1]), toV_smul hq0]
      simp only [List.map_cons, List.sum_cons, add_assoc]
  have hu0 := hu_gen leaves hleaves_wf (vzero ((List.range L).take d'))
    (by rw [hdRange, length_vzero_range]) (vzero_lt hqpos _)
  have hres_eq : buildReducible (List.range L) (List.range q) q p d' reps V =
      (leaves.foldl (fun acc lf =>
        let nxt := vadd q acc (smul q (leafCoeffU q p lf) (V.getD lf.1 []))
        if (nxt.length ≤ (List.range L).length) && nxt.all (· ≤ q) then nxt else [])
        (vzero ((List.range L).take d')), leaves) := by
    unfold buildReducible
    simp only [List.length_range]
    rfl
  refine ⟨hfinal_inv, by rw [hres_eq], by rw [hres_eq]; exact hu0.1, by rw [hres_eq]; exact hu0.2.1, ?_⟩
  intro j _
  rw [hres_eq]
  dsimp only
  rw [hu0.2.2]
  simp only [Pi.add_apply, hdRange, toV_vzero, Pi.zero_apply, zero_add, func_list_sum_apply, List.map_map]
  rfl

theorem coeffU_spec {q d' L : ℕ} [Fact q.Prime]
    (hq : 5 ≤ q) (hd' : 1 ≤ d') (hqL : q ≤ L) (hbatchL : batchSzNat q d' ≤ L)
    (V : List (List ℕ)) (hVlen : V.length = batchSzNat q d')
    (hV : ∀ idx < V.length, (V.getD idx []).length = d' ∧ ∀ a ∈ V.getD idx [], a < q) :
    let p := (q + 3) / 4 - 1
    let reps := aReps (List.range q) q
    let initNodes : List Node := ((List.range L).take V.length).map (fun idx => (V.getD idx [], [(idx, [], [], [])]))
    let finalSt := ((List.range L).take p).foldl (redStepNode (List.range L) (List.range q) q p reps L) (initNodes, d')
    let res := buildReducible (List.range L) (List.range q) q p d' reps V
    ∀ j < d', toV q res.1 j =
      ∑ σ : Equiv.Perm (Fin p),
        ((permSgn q (permToList p σ) : ℕ) : ZMod q) *
          Xnode q p d' (finalSt.1.getD 0 ([], [])).1 (permToList p σ) j := by
  dsimp only
  have hde := half_decomp hq
  set p := (q + 3) / 4 - 1
  set reps := aReps (List.range q) q
  have hspec := buildReducible_spec hq hd' hqL hbatchL V hVlen hV
  rcases hspec with ⟨hinv, hres2, _, _, hres_sum⟩
  set finalSt := ((List.range L).take p).foldl (redStepNode (List.range L) (List.range q) q p reps L)
    (((List.range L).take V.length).map (fun idx => (V.getD idx [], [(idx, [], [], [])])), d')
  set finalNode := finalSt.1.getD 0 ([], [])
  have hfinal_len1 : finalSt.1.length = 1 := by
    rw [hinv.2.1, remBatchProd_self]
  have hfinal_mem : finalNode ∈ finalSt.1 := by
    dsimp only [finalNode]
    rw [List.getD_eq_getElem finalSt.1 ([], []) (by omega)]
    exact List.getElem_mem _
  intro j hj
  rw [hres_sum j hj, hres2]
  have hq0 : q ≠ 0 := by omega
  have hsum_X : ∑ σ : Equiv.Perm (Fin p),
      ((permSgn q (permToList p σ) : ℕ) : ZMod q) *
        Xnode q p d' finalNode.1 (permToList p σ) j =
      (finalNode.2.map (fun lf =>
        ∑ σ : Equiv.Perm (Fin p),
          if lf.2.1 = permToList p σ then
            ((permSgn q lf.2.1 : ℕ) : ZMod q) * leafTerm q V j lf
          else 0)).sum := by
    have hstep1 : ∑ σ : Equiv.Perm (Fin p),
        ((permSgn q (permToList p σ) : ℕ) : ZMod q) *
          Xnode q p d' finalNode.1 (permToList p σ) j =
        ∑ σ : Equiv.Perm (Fin p),
          (finalNode.2.map (fun lf =>
            if lf.2.1 = permToList p σ then
              ((permSgn q lf.2.1 : ℕ) : ZMod q) * leafTerm q V j lf
            else 0)).sum := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hinv.2.2.2.2.2.1 finalNode hfinal_mem (permToList p σ) (permToList_length p σ)
        (permToList_mem_bounds p σ) j hj, list_sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun lf _ => ?_
      by_cases heq : lf.2.1 = permToList p σ
      · rw [if_pos heq, if_pos heq, heq]
      · rw [if_neg heq, if_neg heq, mul_zero]
    rw [hstep1, finsum_list_map_swap]
  rw [hsum_X]
  congr 1
  refine List.map_congr_left fun lf hlf => ?_
  have hlf_wf := (hinv.2.2.1 finalNode hfinal_mem).2.2 lf hlf
  unfold leafCoeffU
  dsimp only
  rw [hlf_wf.2.1, beq_self_eq_true, Bool.true_and]
  by_cases hperm : ((List.range p).map (· + 1)).all (fun i => lf.2.1.any (· == i)) = true
  · rw [if_pos hperm, cast_mulq hq0]
    obtain ⟨σ₀, hσ₀, hσ₀_uniq⟩ := isPerm_iff_exists_perm p lf.2.1 hlf_wf.2.1 hperm
    have hsingle : (∑ σ : Equiv.Perm (Fin p),
        if lf.2.1 = permToList p σ then
          ((permSgn q lf.2.1 : ℕ) : ZMod q) * leafTerm q V j lf
        else 0) = ((permSgn q lf.2.1 : ℕ) : ZMod q) * leafTerm q V j lf := by
      rw [Finset.sum_eq_single σ₀]
      · exact if_pos hσ₀.symm
      · intro σ _ hne
        rw [if_neg (fun heq => hne (hσ₀_uniq σ heq.symm))]
      · intro hnot; exact absurd (Finset.mem_univ σ₀) hnot
    rw [hsingle, leafTerm]
    ring
  · rw [if_neg hperm]
    symm
    refine (Finset.sum_eq_zero fun σ _ => ?_).trans (by simp)
    have hne : lf.2.1 ≠ permToList p σ := fun heq => hperm (heq.symm ▸ permToList_isPerm p σ)
    rw [if_neg hne]

theorem leafCoeffU_nonzero_of_id {q d' L : ℕ} [Fact q.Prime]
    (hq : 5 ≤ q) (hd' : 1 ≤ d') (hqL : q ≤ L) (hbatchL : batchSzNat q d' ≤ L)
    (V : List (List ℕ)) (hVlen : V.length = batchSzNat q d')
    (hV : ∀ idx < V.length, (V.getD idx []).length = d' ∧ ∀ a ∈ V.getD idx [], a < q) :
    let p := (q + 3) / 4 - 1
    let reps := aReps (List.range q) q
    let res := buildReducible (List.range L) (List.range q) q p d' reps V
    ∃ lf ∈ res.2, lf.2.1 = permToList p 1 ∧ (leafCoeffU q p lf = 1 ∨ leafCoeffU q p lf = q - 1) := by
  dsimp only
  have hspec := buildReducible_spec hq hd' hqL hbatchL V hVlen hV
  rcases hspec with ⟨hinv, hres2, _, _, _⟩
  set p := (q + 3) / 4 - 1
  set reps := aReps (List.range q) q
  set finalSt := ((List.range L).take p).foldl (redStepNode (List.range L) (List.range q) q p reps L)
    (((List.range L).take V.length).map (fun idx => (V.getD idx [], [(idx, [], [], [])])), d')
  set finalNode := finalSt.1.getD 0 ([], [])
  have hfinal_len1 : finalSt.1.length = 1 := by
    rw [hinv.2.1, remBatchProd_self]
  have hfinal_mem : finalNode ∈ finalSt.1 := by
    dsimp only [finalNode]
    rw [List.getD_eq_getElem finalSt.1 ([], []) (by omega)]
    exact List.getElem_mem _
  obtain ⟨lf, hlf_mem, hlf_lbl⟩ :=
    hinv.2.2.2.2.1 finalNode hfinal_mem (permToList p 1) (permToList_length p 1)
      (fun x hx => (permToList_mem_bounds p 1 x hx).2)
  have hlf_wf := (hinv.2.2.1 finalNode hfinal_mem).2.2 lf hlf_mem
  refine ⟨lf, by rw [hres2]; exact hlf_mem, hlf_lbl, ?_⟩
  unfold leafCoeffU
  dsimp only
  rw [hlf_lbl, permToList_length, beq_self_eq_true, permToList_isPerm p 1, Bool.and_self, if_pos rfl]
  exact mulq_one_or_sub_one hq (permSgn_values (by omega) _)
    (prodBts_eq_prod (by omega) _ hlf_wf.2.2.2.2.2.1).1

/-! ### Part B.2: `coeffCU_spec`, `leafCoeffCU_nonzero_of_c`, `signedZeroSum_correct` -/

private theorem case3_pigeonhole (p iStar : ℕ) (hi1 : 1 ≤ iStar) (hip : iStar ≤ p)
    (lbls : List ℕ) (hlen : lbls.length = p)
    (hall1 : ∀ x ∈ lbls, 1 ≤ x ∧ x ≤ p ∧ x ≠ iStar)
    (hall2 : ∀ x, 1 ≤ x → x ≤ p → x ≠ iStar → x ∈ lbls) :
    ∃ a₀ b₀ : Fin p, a₀.1 < b₀.1 ∧ lbls.getD a₀.1 0 = lbls.getD b₀.1 0 ∧
      (∀ a b : Fin p, a.1 < b.1 → lbls.getD a.1 0 = lbls.getD b.1 0 → a = a₀ ∧ b = b₀) := by
  let S' : Finset ℕ := ((Finset.range p).image (· + 1)).erase iStar
  have hi_mem : iStar ∈ (Finset.range p).image (· + 1) :=
    Finset.mem_image.2 ⟨iStar - 1, Finset.mem_range.2 (by omega), by omega⟩
  have hS'_card : S'.card = p - 1 := by
    rw [Finset.card_erase_of_mem hi_mem, Finset.card_image_of_injective _ Nat.succ_injective,
      Finset.card_range]
  let f : Fin p → ℕ := fun idx => lbls.getD idx.1 0
  have hf_mem : ∀ idx : Fin p, f idx ∈ S' := by
    intro idx
    have hmem : f idx ∈ lbls := by
      dsimp only [f]
      rw [List.getD_eq_getElem lbls 0 (by omega)]
      exact List.getElem_mem _
    have hb := hall1 (f idx) hmem
    rw [Finset.mem_erase, Finset.mem_image]
    exact ⟨hb.2.2, ⟨f idx - 1, Finset.mem_range.2 (by omega), by omega⟩⟩
  have hf_surj : ∀ x ∈ S', ∃ idx : Fin p, f idx = x := by
    intro x hx
    rw [Finset.mem_erase, Finset.mem_image] at hx
    rcases hx with ⟨hne, r, hr, rfl⟩
    rw [Finset.mem_range] at hr
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 (hall2 (r + 1) (by omega) (by omega) hne)
    exact ⟨⟨idx, by omega⟩, by rw [← List.getD_eq_getElem lbls 0 hidx] at hget; exact hget⟩
  have hp1 : 1 ≤ p := by omega
  have hlt : S'.card < Fintype.card (Fin p) := by
    rw [hS'_card, Fintype.card_fin]; omega
  let g : Fin p → S' := fun idx => ⟨f idx, hf_mem idx⟩
  have hcard_lt : Fintype.card S' < Fintype.card (Fin p) := by
    rw [Fintype.card_coe]; exact hlt
  obtain ⟨u, v, huv, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard_lt
  have huv_f : f u = f v := congrArg Subtype.val heq
  suffices h : ∃ a₀ b₀ : Fin p, a₀.1 < b₀.1 ∧ f a₀ = f b₀ ∧
      (∀ a b : Fin p, a.1 < b.1 → f a = f b → a = a₀ ∧ b = b₀) from h
  have hwlog : ∀ (a₀ b₀ : Fin p), a₀.1 < b₀.1 → f a₀ = f b₀ →
      ∃ a₀' b₀' : Fin p, a₀'.1 < b₀'.1 ∧ f a₀' = f b₀' ∧
        (∀ a b : Fin p, a.1 < b.1 → f a = f b → a = a₀' ∧ b = b₀') := by
    intro a₀ b₀ hlt_ab hab
    have hsub : S' ⊆ (Finset.univ.erase a₀).image f := by
      intro x hx
      obtain ⟨w, hw⟩ := hf_surj x hx
      by_cases hwa : w = a₀
      · subst hwa
        exact Finset.mem_image.2 ⟨b₀, Finset.mem_erase.2 ⟨Fin.ne_of_val_ne (by omega), Finset.mem_univ _⟩,
          by rw [← hab, hw]⟩
      · exact Finset.mem_image.2 ⟨w, Finset.mem_erase.2 ⟨hwa, Finset.mem_univ _⟩, hw⟩
    have hcard_erase : (Finset.univ.erase a₀).card = S'.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, hS'_card]
    have himg_eq : (Finset.univ.erase a₀).image f = S' :=
      (Finset.eq_of_subset_of_card_le hsub (Finset.card_image_le.trans_eq hcard_erase)).symm
    have hcard_img : ((Finset.univ.erase a₀).image f).card = (Finset.univ.erase a₀).card := by
      rw [himg_eq, hcard_erase]
    have hinj : Set.InjOn f ↑(Finset.univ.erase a₀) :=
      Finset.injOn_of_card_image_eq hcard_img
    refine ⟨a₀, b₀, hlt_ab, hab, fun a b hlt_a hab' => ?_⟩
    have hbb0 : b₀ ≠ a₀ := Fin.ne_of_val_ne (by omega)
    by_cases haa0 : a = a₀
    · refine ⟨haa0, ?_⟩
      have hba : b ≠ a₀ := Fin.ne_of_val_ne (by rw [← haa0]; omega)
      exact hinj (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hba, Finset.mem_univ _⟩))
        (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hbb0, Finset.mem_univ _⟩))
        (hab'.symm.trans (haa0 ▸ hab))
    · by_cases hba0 : b = a₀
      · have hEq := hinj (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨haa0, Finset.mem_univ _⟩))
          (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hbb0, Finset.mem_univ _⟩))
          (hab'.trans (hba0.symm ▸ hab))
        have hval := congrArg Fin.val hEq
        have hba0' := congrArg Fin.val hba0
        omega
      · have hEq := hinj (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨haa0, Finset.mem_univ _⟩))
          (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hba0, Finset.mem_univ _⟩)) hab'
        have hval := congrArg Fin.val hEq
        omega
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with h1 | h2
  · exact hwlog u v h1 huv_f
  · exact hwlog v u h2 huv_f.symm

private theorem findIdx_range_unique (p x₀ : ℕ) (hx : x₀ < p) (P : ℕ → Bool)
    (hP : ∀ x < p, P x = true ↔ x = x₀) :
    (List.range p).findIdx P = x₀ := by
  rw [List.findIdx_eq (by simp; omega)]
  refine ⟨?_, fun j hj => ?_⟩
  · simp [(hP x₀ hx).2 rfl]
  · simp only [List.getElem_range]
    have hne : j ≠ x₀ := by omega
    exact Bool.eq_false_iff.2 (fun h => hne ((hP j (by omega)).1 h))

private theorem list_map_range_sum {R : Type*} [AddCommMonoid R] (p : ℕ) (f : ℕ → R) :
    ((List.range p).map f).sum = ∑ y ∈ Finset.range p, f y := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private theorem list_split_at_getD (l : List ℕ) {m : ℕ} (hm : m < l.length) :
    l = l.take m ++ [l.getD m 0] ++ l.drop (m + 1) := by
  induction l generalizing m with
  | nil => simp at hm
  | cons x xs ih =>
    cases m with
    | zero => simp
    | succ m =>
      simp only [List.take_succ_cons, List.getD_cons_succ, List.drop_succ_cons, List.cons_append]
      congr 1
      exact ih (by simpa using hm)

private theorem list_split_at_len (l : List ℕ) {m : ℕ} (hm : m < l.length) (v : ℕ) :
    (l.take m ++ [v] ++ l.drop (m + 1)).length = l.length := by
  simp only [List.length_append, List.length_take, List.length_singleton, List.length_drop]
  omega

private theorem list_split_at_getD_val (l : List ℕ) {m : ℕ} (hm : m < l.length) (v : ℕ)
    {idx : ℕ} (hidx : idx < l.length) :
    (l.take m ++ [v] ++ l.drop (m + 1)).getD idx 0 =
      if idx = m then v else l.getD idx 0 := by
  induction l generalizing m idx with
  | nil => simp at hm
  | cons x xs ih =>
    cases m with
    | zero =>
      cases idx with
      | zero => simp
      | succ idx => simp
    | succ m =>
      cases idx with
      | zero => simp
      | succ idx =>
        simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, List.getD_cons_succ]
        rw [ih (by simpa using hm) (by simpa using hidx)]
        simp

private theorem permSgn_permToList_swap {q p : ℕ} (hq : 3 ≤ q) (σ : Equiv.Perm (Fin p))
    {j₀ k₀ : Fin p} (hne : j₀ ≠ k₀) :
    ((permSgn q (permToList p (σ * Equiv.swap j₀ k₀)) : ℕ) : ZMod q) =
      -((permSgn q (permToList p σ) : ℕ) : ZMod q) := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hjk | hkj
  · have hset := setAt_permToList_swap p σ j₀ k₀
    have hsw := permSgn_swap hq (permToList p σ) (permToList_nodup p σ) j₀.1 k₀.1
      (by rw [permToList_length]; exact j₀.2) (by rw [permToList_length]; exact k₀.2) hjk
    dsimp only at hsw
    rw [permToList_length] at hsw
    rw [hset]
    exact hsw
  · have hset := setAt_permToList_swap p σ k₀ j₀
    have hsw := permSgn_swap hq (permToList p σ) (permToList_nodup p σ) k₀.1 j₀.1
      (by rw [permToList_length]; exact k₀.2) (by rw [permToList_length]; exact j₀.2) hkj
    dsimp only at hsw
    rw [permToList_length] at hsw
    rw [Equiv.swap_comm, hset]
    exact hsw

private theorem perm_split_bounds (p : ℕ) (σ : Equiv.Perm (Fin p)) (iFin : Fin p) :
    (permToList p σ).take (σ.symm iFin).1 ++ [iFin.1 + 1] ++ (permToList p σ).drop ((σ.symm iFin).1 + 1) =
      permToList p σ ∧
    ((permToList p σ).take (σ.symm iFin).1).length = (σ.symm iFin).1 ∧
    ((permToList p σ).drop ((σ.symm iFin).1 + 1)).length = p - 1 - (σ.symm iFin).1 ∧
    (∀ x ∈ (permToList p σ).take (σ.symm iFin).1, 1 ≤ x ∧ x ≤ p) ∧
    (∀ x ∈ (permToList p σ).drop ((σ.symm iFin).1 + 1), 1 ≤ x ∧ x ≤ p) := by
  have hm : (σ.symm iFin).1 < (permToList p σ).length := by rw [permToList_length]; exact (σ.symm iFin).2
  have hget : (permToList p σ).getD (σ.symm iFin).1 0 = iFin.1 + 1 := by
    rw [permToList_getD p σ (σ.symm iFin).2, Fin.eta, Equiv.apply_symm_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · conv_rhs => rw [list_split_at_getD (permToList p σ) hm, hget]
  · rw [List.length_take, permToList_length, min_eq_left (σ.symm iFin).2.le]
  · rw [List.length_drop, permToList_length]; omega
  · exact fun x hx => permToList_mem_bounds p σ x (List.mem_of_mem_take hx)
  · exact fun x hx => permToList_mem_bounds p σ x (List.mem_of_mem_drop hx)

private theorem perm_split_swap_eq (p : ℕ) (σ : Equiv.Perm (Fin p)) (iFin yFin : Fin p)
    (_hne : yFin ≠ iFin) :
    let τ := σ * Equiv.swap (σ.symm iFin) (σ.symm yFin)
    τ.symm iFin = σ.symm yFin ∧
    (permToList p τ).take (τ.symm iFin).1 ++ [yFin.1 + 1] ++ (permToList p τ).drop ((τ.symm iFin).1 + 1) =
      (permToList p σ).take (σ.symm iFin).1 ++ [yFin.1 + 1] ++ (permToList p σ).drop ((σ.symm iFin).1 + 1) := by
  intro τ
  have htau_symm : τ.symm iFin = σ.symm yFin := by
    simp only [τ, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_left]
  refine ⟨htau_symm, ?_⟩
  rw [htau_symm]
  have hmτ : (σ.symm yFin).1 < (permToList p τ).length := by rw [permToList_length]; exact (σ.symm yFin).2
  have hmσ : (σ.symm iFin).1 < (permToList p σ).length := by rw [permToList_length]; exact (σ.symm iFin).2
  apply List.ext_getElem
  · rw [list_split_at_len _ hmτ, list_split_at_len _ hmσ, permToList_length, permToList_length]
  intro idx h1 h2
  have hidx : idx < p := by
    rw [list_split_at_len _ hmτ, permToList_length] at h1
    exact h1
  rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2,
    list_split_at_getD_val _ hmτ _ (by rw [permToList_length]; exact hidx),
    list_split_at_getD_val _ hmσ _ (by rw [permToList_length]; exact hidx)]
  by_cases hiy : idx = (σ.symm yFin).1
  · rw [if_pos hiy]
    by_cases hii : idx = (σ.symm iFin).1
    · rw [if_pos hii]
    · rw [if_neg hii, permToList_getD p σ hidx, show (⟨idx, hidx⟩ : Fin p) = σ.symm yFin from Fin.ext hiy,
        Equiv.apply_symm_apply]
  · rw [if_neg hiy]
    by_cases hii : idx = (σ.symm iFin).1
    · rw [if_pos hii, permToList_getD p τ hidx,
        show (⟨idx, hidx⟩ : Fin p) = σ.symm iFin from Fin.ext hii]
      simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    · rw [if_neg hii, permToList_getD p τ hidx, permToList_getD p σ hidx]
      have hn1 : (⟨idx, hidx⟩ : Fin p) ≠ σ.symm iFin := fun h => hii (congrArg Fin.val h)
      have hn2 : (⟨idx, hidx⟩ : Fin p) ≠ σ.symm yFin := fun h => hiy (congrArg Fin.val h)
      simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hn1 hn2]

private theorem sum_perm_replace_eq {q d' L : ℕ} [Fact q.Prime]
    (hq : 5 ≤ q) (hd' : 1 ≤ d') (hqL : q ≤ L) (hbatchL : batchSzNat q d' ≤ L)
    (V : List (List ℕ)) (hVlen : V.length = batchSzNat q d')
    (hV : ∀ idx < V.length, (V.getD idx []).length = d' ∧ ∀ a ∈ V.getD idx [], a < q)
    {iStar j : ℕ} (hi1 : 1 ≤ iStar) (hip : iStar ≤ (q + 3) / 4 - 1) (hj : j < d') :
    let p := (q + 3) / 4 - 1
    let reps := aReps (List.range q) q
    let initNodes : List Node := ((List.range L).take V.length).map (fun idx => (V.getD idx [], [(idx, [], [], [])]))
    let finalSt := ((List.range L).take p).foldl (redStepNode (List.range L) (List.range q) q p reps L) (initNodes, d')
    let finalNode := finalSt.1.getD 0 ([], [])
    let res := buildReducible (List.range L) (List.range q) q p d' reps V
    let iFin : Fin p := ⟨iStar - 1, by omega⟩
    (∑ σ : Equiv.Perm (Fin p),
      ((permSgn q (permToList p σ) : ℕ) : ZMod q) *
        ((List.range p).map (fun y0 =>
          ((reps.getD (y0 + 1) 0 : ℕ) : ZMod q) *
            Xnode q p d' finalNode.1
              ((permToList p σ).take (σ.symm iFin).1 ++ [y0 + 1] ++
                (permToList p σ).drop ((σ.symm iFin).1 + 1)) j)).sum) =
      ((reps.getD iStar 0 : ℕ) : ZMod q) * toV q res.1 j := by
  dsimp only
  set p := (q + 3) / 4 - 1
  set reps := aReps (List.range q) q
  set iFin : Fin p := ⟨iStar - 1, by omega⟩
  have hco := coeffU_spec hq hd' hqL hbatchL V hVlen hV j hj
  have hstep1 : (∑ σ : Equiv.Perm (Fin p),
      ((permSgn q (permToList p σ) : ℕ) : ZMod q) *
        ((List.range p).map (fun y0 =>
          ((reps.getD (y0 + 1) 0 : ℕ) : ZMod q) *
            Xnode q p d' (((((List.range L).take p).foldl
              (redStepNode (List.range L) (List.range q) q p reps L)
              (((List.range L).take V.length).map (fun idx => (V.getD idx [], [(idx, [], [], [])])), d')).1.getD 0 ([], [])).1)
              ((permToList p σ).take (σ.symm iFin).1 ++ [y0 + 1] ++
                (permToList p σ).drop ((σ.symm iFin).1 + 1)) j)).sum) =
      ∑ y0 ∈ Finset.range p, ∑ σ : Equiv.Perm (Fin p),
        ((permSgn q (permToList p σ) : ℕ) : ZMod q) *
          (((reps.getD (y0 + 1) 0 : ℕ) : ZMod q) *
            Xnode q p d' (((((List.range L).take p).foldl
              (redStepNode (List.range L) (List.range q) q p reps L)
              (((List.range L).take V.length).map (fun idx => (V.getD idx [], [(idx, [], [], [])])), d')).1.getD 0 ([], [])).1)
              ((permToList p σ).take (σ.symm iFin).1 ++ [y0 + 1] ++
                (permToList p σ).drop ((σ.symm iFin).1 + 1)) j) := by
    calc _ = ∑ σ : Equiv.Perm (Fin p), ∑ y0 ∈ Finset.range p,
          ((permSgn q (permToList p σ) : ℕ) : ZMod q) *
            (((reps.getD (y0 + 1) 0 : ℕ) : ZMod q) *
              Xnode q p d' _ ((permToList p σ).take (σ.symm iFin).1 ++ [y0 + 1] ++
                (permToList p σ).drop ((σ.symm iFin).1 + 1)) j) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [list_map_range_sum, Finset.mul_sum]
      _ = _ := Finset.sum_comm
  rw [hstep1, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 (by omega : iStar - 1 < p))]
  have hmain : (∑ σ : Equiv.Perm (Fin p),
      ((permSgn q (permToList p σ) : ℕ) : ZMod q) *
        (((reps.getD (iStar - 1 + 1) 0 : ℕ) : ZMod q) *
          Xnode q p d' (((((List.range L).take p).foldl
            (redStepNode (List.range L) (List.range q) q p reps L)
            (((List.range L).take V.length).map (fun idx => (V.getD idx [], [(idx, [], [], [])])), d')).1.getD 0 ([], [])).1)
            ((permToList p σ).take (σ.symm iFin).1 ++ [iStar - 1 + 1] ++
              (permToList p σ).drop ((σ.symm iFin).1 + 1)) j)) =
      ((reps.getD iStar 0 : ℕ) : ZMod q) *
        toV q (buildReducible (List.range L) (List.range q) q p d' reps V).1 j := by
    rw [show iStar - 1 + 1 = iStar from by omega, hco, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hsp := (perm_split_bounds p σ iFin).1
    dsimp only [iFin] at hsp
    rw [show iStar - 1 + 1 = iStar from by omega] at hsp
    rw [hsp]
    ring
  have hvanish : ∑ y0 ∈ (Finset.range p).erase (iStar - 1), ∑ σ : Equiv.Perm (Fin p),
      ((permSgn q (permToList p σ) : ℕ) : ZMod q) *
        (((reps.getD (y0 + 1) 0 : ℕ) : ZMod q) *
          Xnode q p d' (((((List.range L).take p).foldl
            (redStepNode (List.range L) (List.range q) q p reps L)
            (((List.range L).take V.length).map (fun idx => (V.getD idx [], [(idx, [], [], [])])), d')).1.getD 0 ([], [])).1)
            ((permToList p σ).take (σ.symm iFin).1 ++ [y0 + 1] ++
              (permToList p σ).drop ((σ.symm iFin).1 + 1)) j) = 0 := by
    refine Finset.sum_eq_zero fun y0 hy0 => ?_
    obtain ⟨hyne, hyr⟩ := Finset.mem_erase.1 hy0
    rw [Finset.mem_range] at hyr
    let yFin : Fin p := ⟨y0, hyr⟩
    have hyi : yFin ≠ iFin := Fin.ne_of_val_ne (by dsimp [yFin, iFin]; omega)
    refine Finset.sum_involution
      (fun σ _ => σ * Equiv.swap (σ.symm iFin) (σ.symm yFin)) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
    · intro σ _
      have hne_sw : σ.symm iFin ≠ σ.symm yFin := fun h => hyi (σ.symm.injective h).symm
      have hsgn := permSgn_permToList_swap (by omega : 3 ≤ q) σ hne_sw
      have hsw_eq := (perm_split_swap_eq p σ iFin yFin hyi).2
      dsimp only [yFin] at hsw_eq
      rw [hsgn, hsw_eq]
      ring
    · intro σ _ _ heq
      have hne_sw : σ.symm iFin ≠ σ.symm yFin := fun h => hyi (σ.symm.injective h).symm
      have hsw1 : Equiv.swap (σ.symm iFin) (σ.symm yFin) = 1 := mul_left_cancel (heq.trans (mul_one σ).symm)
      have hcontra := congrArg (fun π => π (σ.symm iFin)) hsw1
      simp only [Equiv.swap_apply_left, Equiv.Perm.coe_one, id_eq] at hcontra
      exact hne_sw hcontra.symm
    · intro σ _
      have hτ := (perm_split_swap_eq p σ iFin yFin hyi).1
      have hτy : (σ * Equiv.swap (σ.symm iFin) (σ.symm yFin)).symm yFin = σ.symm iFin := by
        simp [Equiv.Perm.mul_def, Equiv.symm_swap, Equiv.swap_apply_right]
      rw [hτ, hτy, Equiv.swap_comm, mul_assoc, Equiv.swap_mul_self, mul_one]
  rw [hmain, hvanish, add_zero]

private theorem deltaAt_zero_or_one {q : ℕ} [Fact q.Prime] (hq : 5 ≤ q)
    {reps : List ℕ} (hreps : reps = aReps (List.range q) q)
    (lf : Leaf) (m : ℕ)
    (ha1 : 1 ≤ lf.2.2.1.getD m 0) (ha2 : lf.2.2.1.getD m 0 < q)
    (hcls1 : 1 ≤ lf.2.1.getD m 0)
    (hclf : classify q (lf.2.2.1.getD m 0) = (lf.2.1.getD m 0, lf.2.2.2.getD m 0)) :
    deltaAt q reps lf m = 0 ∨ deltaAt q reps lf m = 1 := by
  have hspec := classify_spec hq ha1 ha2
  have h1 : (classify q (lf.2.2.1.getD m 0)).1 = lf.2.1.getD m 0 := by rw [hclf]
  have h2 : (classify q (lf.2.2.1.getD m 0)).2 = lf.2.2.2.getD m 0 := by rw [hclf]
  have hL := hspec.2.2.2.2.2.2.2.2.2 q le_rfl (by rw [h1]; exact hcls1)
  dsimp only at hL
  rw [h1, h2, ← hreps] at hL
  unfold deltaAt
  dsimp only
  omega

private noncomputable def leafSumCU (q p : ℕ) (reps : List ℕ) (iStar dC : ℕ) (hi1 : 1 ≤ iStar)
    (hip : iStar ≤ p) (lf : Leaf) : ZMod q :=
  let iFin : Fin p := ⟨iStar - 1, by omega⟩
  let Lpre := fun σ : Equiv.Perm (Fin p) => (permToList p σ).take (σ.symm iFin).1
  let Lpost := fun σ : Equiv.Perm (Fin p) => (permToList p σ).drop ((σ.symm iFin).1 + 1)
  let termStar := ∑ σ : Equiv.Perm (Fin p),
    if lf.2.1 = permToList p σ then
      (((dC : ℕ) : ZMod q) - ((deltaAt q reps lf (σ.symm iFin).1 : ℕ) : ZMod q)) *
        ((permSgn q (permToList p σ) : ℕ) : ZMod q)
    else 0
  let term0 := ∑ σ : Equiv.Perm (Fin p),
    if lf.2.1 = Lpre σ ++ [0] ++ Lpost σ then ((permSgn q (permToList p σ) : ℕ) : ZMod q) else 0
  let term1 := ∑ σ : Equiv.Perm (Fin p), ∑ y0 ∈ (Finset.range p).erase (iStar - 1),
    if lf.2.1 = Lpre σ ++ [y0 + 1] ++ Lpost σ then
      ((deltaAt q reps lf (σ.symm iFin).1 : ℕ) : ZMod q) * ((permSgn q (permToList p σ) : ℕ) : ZMod q)
    else 0
  termStar - term0 - term1

private theorem finsum_s_list_map_swap {α β M : Type*} [DecidableEq α] [AddCommMonoid M]
    (s : Finset α) (l : List β) (f : α → β → M) :
    (∑ a ∈ s, (l.map (fun b => f a b)).sum) = (l.map (fun b => ∑ a ∈ s, f a b)).sum := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, ih, ← list_sum_map_add]

private theorem coeffCU_eq_leafSum {q d' L : ℕ} [Fact q.Prime]
    (hq : 5 ≤ q) (hd' : 1 ≤ d') (hqL : q ≤ L) (hbatchL : batchSzNat q d' ≤ L)
    (V : List (List ℕ)) (hVlen : V.length = batchSzNat q d')
    (hV : ∀ idx < V.length, (V.getD idx []).length = d' ∧ ∀ a ∈ V.getD idx [], a < q)
    {cPos iStar : ℕ} (hi1 : 1 ≤ iStar) (hip : iStar ≤ (q + 3) / 4 - 1)
    {dC : ℕ} (hcPos_eq : ((cPos : ℕ) : ZMod q) =
      (((aReps (List.range q) q).getD iStar 0 : ℕ) : ZMod q) + (dC : ZMod q))
    (j : ℕ) (hj : j < d') :
    let p := (q + 3) / 4 - 1
    let reps := aReps (List.range q) q
    let initNodes : List Node := ((List.range L).take V.length).map (fun idx => (V.getD idx [], [(idx, [], [], [])]))
    let finalSt := ((List.range L).take p).foldl (redStepNode (List.range L) (List.range q) q p reps L) (initNodes, d')
    let finalNode := finalSt.1.getD 0 ([], [])
    let res := buildReducible (List.range L) (List.range q) q p d' reps V
    (cPos : ZMod q) * toV q res.1 j =
      (finalNode.2.map (fun lf => leafSumCU q p reps iStar dC hi1 hip lf * leafTerm q V j lf)).sum := by
  dsimp only
  set p := (q + 3) / 4 - 1
  set reps := aReps (List.range q) q
  set iFin : Fin p := ⟨iStar - 1, by omega⟩
  have hspec := buildReducible_spec hq hd' hqL hbatchL V hVlen hV
  rcases hspec with ⟨hinv, _, _, _, _⟩
  set initNodes : List Node := ((List.range L).take V.length).map (fun idx => (V.getD idx [], [(idx, [], [], [])]))
  set finalSt := ((List.range L).take p).foldl (redStepNode (List.range L) (List.range q) q p reps L) (initNodes, d')
  set finalNode := finalSt.1.getD 0 ([], [])
  have hfinal_len1 : finalSt.1.length = 1 := by rw [hinv.2.1, remBatchProd_self]
  have hfinal_mem : finalNode ∈ finalSt.1 := by
    dsimp only [finalNode]
    rw [List.getD_eq_getElem finalSt.1 ([], []) (by omega)]
    exact List.getElem_mem _
  have hS := sum_perm_replace_eq hq hd' hqL hbatchL V hVlen hV hi1 hip hj
  dsimp only at hS
  have hco := coeffU_spec hq hd' hqL hbatchL V hVlen hV j hj
  let Lpre := fun σ : Equiv.Perm (Fin p) => (permToList p σ).take (σ.symm iFin).1
  let Lpost := fun σ : Equiv.Perm (Fin p) => (permToList p σ).drop ((σ.symm iFin).1 + 1)
  have hS_eq2 : (∑ σ : Equiv.Perm (Fin p),
      ((permSgn q (permToList p σ) : ℕ) : ZMod q) *
        ((List.range p).map (fun y0 =>
          ((reps.getD (y0 + 1) 0 : ℕ) : ZMod q) *
            Xnode q p d' finalNode.1 (Lpre σ ++ [y0 + 1] ++ Lpost σ) j)).sum) =
      - (∑ σ : Equiv.Perm (Fin p), ((permSgn q (permToList p σ) : ℕ) : ZMod q) *
          (finalNode.2.map (fun lf =>
            if lf.2.1 = Lpre σ ++ [0] ++ Lpost σ then leafTerm q V j lf else 0)).sum) -
      (∑ σ : Equiv.Perm (Fin p), ((permSgn q (permToList p σ) : ℕ) : ZMod q) *
          (finalNode.2.map (fun lf =>
            if lf.2.1 = permToList p σ then
              ((deltaAt q reps lf (σ.symm iFin).1 : ℕ) : ZMod q) * leafTerm q V j lf
            else 0)).sum) -
      (∑ σ : Equiv.Perm (Fin p), ∑ y0 ∈ (Finset.range p).erase (iStar - 1),
          ((permSgn q (permToList p σ) : ℕ) : ZMod q) *
            (finalNode.2.map (fun lf =>
              if lf.2.1 = Lpre σ ++ [y0 + 1] ++ Lpost σ then
                ((deltaAt q reps lf (σ.symm iFin).1 : ℕ) : ZMod q) * leafTerm q V j lf
              else 0)).sum) := by
    have he2_each : ∀ σ : Equiv.Perm (Fin p),
        ((List.range p).map (fun y0 =>
          ((reps.getD (y0 + 1) 0 : ℕ) : ZMod q) *
            Xnode q p d' finalNode.1 (Lpre σ ++ [y0 + 1] ++ Lpost σ) j)).sum =
        - (finalNode.2.map (fun lf =>
            if lf.2.1 = Lpre σ ++ [0] ++ Lpost σ then leafTerm q V j lf else 0)).sum -
        ((finalNode.2.map (fun lf =>
            if lf.2.1 = permToList p σ then
              ((deltaAt q reps lf (σ.symm iFin).1 : ℕ) : ZMod q) * leafTerm q V j lf
            else 0)).sum +
          ∑ y0 ∈ (Finset.range p).erase (iStar - 1),
            (finalNode.2.map (fun lf =>
              if lf.2.1 = Lpre σ ++ [y0 + 1] ++ Lpost σ then
                ((deltaAt q reps lf (σ.symm iFin).1 : ℕ) : ZMod q) * leafTerm q V j lf
              else 0)).sum) := by
      intro σ
      have hbd := perm_split_bounds p σ iFin
      have he2 := hinv.2.2.2.2.2.2 finalNode hfinal_mem (σ.symm iFin).1 (σ.symm iFin).2
        (Lpre σ) (Lpost σ) hbd.2.1 hbd.2.2.1 hbd.2.2.2.1 hbd.2.2.2.2 j hj
      dsimp only at he2
      rw [he2]
      congr 1
      rw [list_map_range_sum, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 (by omega : iStar - 1 < p))]
      congr 1
      have hsp := hbd.1
      dsimp only [iFin] at hsp
      rw [show iStar - 1 + 1 = iStar from by omega] at hsp
      rw [show iStar - 1 + 1 = iStar from by omega, hsp]
    have hsplit_sum : (∑ σ : Equiv.Perm (Fin p),
        ((permSgn q (permToList p σ) : ℕ) : ZMod q) *
          ((List.range p).map (fun y0 =>
            ((reps.getD (y0 + 1) 0 : ℕ) : ZMod q) *
              Xnode q p d' finalNode.1 (Lpre σ ++ [y0 + 1] ++ Lpost σ) j)).sum) =
        ∑ σ : Equiv.Perm (Fin p),
          (-(((permSgn q (permToList p σ) : ℕ) : ZMod q) *
            (finalNode.2.map (fun lf =>
              if lf.2.1 = Lpre σ ++ [0] ++ Lpost σ then leafTerm q V j lf else 0)).sum) +
          (-(((permSgn q (permToList p σ) : ℕ) : ZMod q) *
            (finalNode.2.map (fun lf =>
              if lf.2.1 = permToList p σ then
                ((deltaAt q reps lf (σ.symm iFin).1 : ℕ) : ZMod q) * leafTerm q V j lf
              else 0)).sum) +
          -(∑ y0 ∈ (Finset.range p).erase (iStar - 1),
            ((permSgn q (permToList p σ) : ℕ) : ZMod q) *
              (finalNode.2.map (fun lf =>
                if lf.2.1 = Lpre σ ++ [y0 + 1] ++ Lpost σ then
                  ((deltaAt q reps lf (σ.symm iFin).1 : ℕ) : ZMod q) * leafTerm q V j lf
                else 0)).sum))) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [he2_each σ, ← Finset.mul_sum]
      ring
    rw [hsplit_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib]
    ring
  have hdC_term : ((dC : ℕ) : ZMod q) * toV q (buildReducible (List.range L) (List.range q) q p d' reps V).1 j =
      ∑ σ : Equiv.Perm (Fin p), ((permSgn q (permToList p σ) : ℕ) : ZMod q) *
        (finalNode.2.map (fun lf =>
          if lf.2.1 = permToList p σ then ((dC : ℕ) : ZMod q) * leafTerm q V j lf else 0)).sum := by
    rw [hco, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hinv.2.2.2.2.2.1 finalNode hfinal_mem (permToList p σ) (permToList_length p σ)
      (permToList_mem_bounds p σ) j hj, mul_left_comm, list_sum_map_mul_left]
    congr 2
    refine List.map_congr_left fun lf _ => ?_
    split_ifs <;> simp
  have h1 : (∑ σ : Equiv.Perm (Fin p), ((permSgn q (permToList p σ) : ℕ) : ZMod q) *
      (finalNode.2.map (fun lf =>
        if lf.2.1 = permToList p σ then ((dC : ℕ) : ZMod q) * leafTerm q V j lf else 0)).sum) -
      (∑ σ : Equiv.Perm (Fin p), ((permSgn q (permToList p σ) : ℕ) : ZMod q) *
        (finalNode.2.map (fun lf =>
          if lf.2.1 = permToList p σ then
            ((deltaAt q reps lf (σ.symm iFin).1 : ℕ) : ZMod q) * leafTerm q V j lf
          else 0)).sum) =
      (finalNode.2.map (fun lf =>
        (∑ σ : Equiv.Perm (Fin p),
          if lf.2.1 = permToList p σ then
            (((dC : ℕ) : ZMod q) - ((deltaAt q reps lf (σ.symm iFin).1 : ℕ) : ZMod q)) *
              ((permSgn q (permToList p σ) : ℕ) : ZMod q)
          else 0) * leafTerm q V j lf)).sum := by
    rw [← Finset.sum_sub_distrib]
    have hinner : (∑ σ : Equiv.Perm (Fin p),
        (((permSgn q (permToList p σ) : ℕ) : ZMod q) *
          (finalNode.2.map (fun lf =>
            if lf.2.1 = permToList p σ then ((dC : ℕ) : ZMod q) * leafTerm q V j lf else 0)).sum -
        ((permSgn q (permToList p σ) : ℕ) : ZMod q) *
          (finalNode.2.map (fun lf =>
            if lf.2.1 = permToList p σ then
              ((deltaAt q reps lf (σ.symm iFin).1 : ℕ) : ZMod q) * leafTerm q V j lf
            else 0)).sum)) =
        ∑ σ : Equiv.Perm (Fin p), (finalNode.2.map (fun lf =>
          (if lf.2.1 = permToList p σ then
            (((dC : ℕ) : ZMod q) - ((deltaAt q reps lf (σ.symm iFin).1 : ℕ) : ZMod q)) *
              ((permSgn q (permToList p σ) : ℕ) : ZMod q)
          else 0) * leafTerm q V j lf)).sum := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← mul_sub, sub_eq_add_neg, list_sum_map_neg, ← list_sum_map_add, list_sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun lf _ => ?_
      split_ifs <;> ring
    rw [hinner, finsum_list_map_swap]
    congr 1
    refine List.map_congr_left fun lf _ => ?_
    rw [Finset.sum_mul]
  have h2 : (∑ σ : Equiv.Perm (Fin p), ((permSgn q (permToList p σ) : ℕ) : ZMod q) *
      (finalNode.2.map (fun lf =>
        if lf.2.1 = Lpre σ ++ [0] ++ Lpost σ then leafTerm q V j lf else 0)).sum) =
      (finalNode.2.map (fun lf =>
        (∑ σ : Equiv.Perm (Fin p),
          if lf.2.1 = Lpre σ ++ [0] ++ Lpost σ then ((permSgn q (permToList p σ) : ℕ) : ZMod q) else 0) *
          leafTerm q V j lf)).sum := by
    have hinner : (∑ σ : Equiv.Perm (Fin p), ((permSgn q (permToList p σ) : ℕ) : ZMod q) *
        (finalNode.2.map (fun lf =>
          if lf.2.1 = Lpre σ ++ [0] ++ Lpost σ then leafTerm q V j lf else 0)).sum) =
        ∑ σ : Equiv.Perm (Fin p), (finalNode.2.map (fun lf =>
          (if lf.2.1 = Lpre σ ++ [0] ++ Lpost σ then ((permSgn q (permToList p σ) : ℕ) : ZMod q) else 0) *
            leafTerm q V j lf)).sum := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [list_sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun lf _ => ?_
      split_ifs <;> ring
    rw [hinner, finsum_list_map_swap]
    congr 1
    refine List.map_congr_left fun lf _ => ?_
    rw [Finset.sum_mul]
  have h3 : (∑ σ : Equiv.Perm (Fin p), ∑ y0 ∈ (Finset.range p).erase (iStar - 1),
      ((permSgn q (permToList p σ) : ℕ) : ZMod q) *
        (finalNode.2.map (fun lf =>
          if lf.2.1 = Lpre σ ++ [y0 + 1] ++ Lpost σ then
            ((deltaAt q reps lf (σ.symm iFin).1 : ℕ) : ZMod q) * leafTerm q V j lf
          else 0)).sum) =
      (finalNode.2.map (fun lf =>
        (∑ σ : Equiv.Perm (Fin p), ∑ y0 ∈ (Finset.range p).erase (iStar - 1),
          if lf.2.1 = Lpre σ ++ [y0 + 1] ++ Lpost σ then
            ((deltaAt q reps lf (σ.symm iFin).1 : ℕ) : ZMod q) * ((permSgn q (permToList p σ) : ℕ) : ZMod q)
          else 0) * leafTerm q V j lf)).sum := by
    have hinner : (∑ σ : Equiv.Perm (Fin p), ∑ y0 ∈ (Finset.range p).erase (iStar - 1),
        ((permSgn q (permToList p σ) : ℕ) : ZMod q) *
          (finalNode.2.map (fun lf =>
            if lf.2.1 = Lpre σ ++ [y0 + 1] ++ Lpost σ then
              ((deltaAt q reps lf (σ.symm iFin).1 : ℕ) : ZMod q) * leafTerm q V j lf
            else 0)).sum) =
        ∑ σ : Equiv.Perm (Fin p), (finalNode.2.map (fun lf =>
          (∑ y0 ∈ (Finset.range p).erase (iStar - 1),
            if lf.2.1 = Lpre σ ++ [y0 + 1] ++ Lpost σ then
              ((deltaAt q reps lf (σ.symm iFin).1 : ℕ) : ZMod q) * ((permSgn q (permToList p σ) : ℕ) : ZMod q)
            else 0) * leafTerm q V j lf)).sum := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hs1 : (∑ y0 ∈ (Finset.range p).erase (iStar - 1),
          ((permSgn q (permToList p σ) : ℕ) : ZMod q) *
            (finalNode.2.map (fun lf =>
              if lf.2.1 = Lpre σ ++ [y0 + 1] ++ Lpost σ then
                ((deltaAt q reps lf (σ.symm iFin).1 : ℕ) : ZMod q) * leafTerm q V j lf
              else 0)).sum) =
          ∑ y0 ∈ (Finset.range p).erase (iStar - 1), (finalNode.2.map (fun lf =>
            (if lf.2.1 = Lpre σ ++ [y0 + 1] ++ Lpost σ then
              ((deltaAt q reps lf (σ.symm iFin).1 : ℕ) : ZMod q) * ((permSgn q (permToList p σ) : ℕ) : ZMod q)
            else 0) * leafTerm q V j lf)).sum := by
        refine Finset.sum_congr rfl fun y0 _ => ?_
        rw [list_sum_map_mul_left]
        congr 1
        refine List.map_congr_left fun lf _ => ?_
        split_ifs <;> ring
      rw [hs1, finsum_s_list_map_swap]
      congr 1
      refine List.map_congr_left fun lf _ => ?_
      rw [Finset.sum_mul]
    rw [hinner, finsum_list_map_swap]
    congr 1
    refine List.map_congr_left fun lf _ => ?_
    rw [Finset.sum_mul]
  rw [hcPos_eq, add_mul, ← hS, hS_eq2, hdC_term]
  have hcombine : - (∑ σ : Equiv.Perm (Fin p), ((permSgn q (permToList p σ) : ℕ) : ZMod q) *
        (finalNode.2.map (fun lf =>
          if lf.2.1 = Lpre σ ++ [0] ++ Lpost σ then leafTerm q V j lf else 0)).sum) -
      (∑ σ : Equiv.Perm (Fin p), ((permSgn q (permToList p σ) : ℕ) : ZMod q) *
        (finalNode.2.map (fun lf =>
          if lf.2.1 = permToList p σ then
            ((deltaAt q reps lf (σ.symm iFin).1 : ℕ) : ZMod q) * leafTerm q V j lf
          else 0)).sum) -
      (∑ σ : Equiv.Perm (Fin p), ∑ y0 ∈ (Finset.range p).erase (iStar - 1),
        ((permSgn q (permToList p σ) : ℕ) : ZMod q) *
          (finalNode.2.map (fun lf =>
            if lf.2.1 = Lpre σ ++ [y0 + 1] ++ Lpost σ then
              ((deltaAt q reps lf (σ.symm iFin).1 : ℕ) : ZMod q) * leafTerm q V j lf
            else 0)).sum) +
      (∑ σ : Equiv.Perm (Fin p), ((permSgn q (permToList p σ) : ℕ) : ZMod q) *
        (finalNode.2.map (fun lf =>
          if lf.2.1 = permToList p σ then ((dC : ℕ) : ZMod q) * leafTerm q V j lf else 0)).sum) =
      ((∑ σ : Equiv.Perm (Fin p), ((permSgn q (permToList p σ) : ℕ) : ZMod q) *
        (finalNode.2.map (fun lf =>
          if lf.2.1 = permToList p σ then ((dC : ℕ) : ZMod q) * leafTerm q V j lf else 0)).sum) -
      (∑ σ : Equiv.Perm (Fin p), ((permSgn q (permToList p σ) : ℕ) : ZMod q) *
        (finalNode.2.map (fun lf =>
          if lf.2.1 = permToList p σ then
            ((deltaAt q reps lf (σ.symm iFin).1 : ℕ) : ZMod q) * leafTerm q V j lf
          else 0)).sum)) -
      (∑ σ : Equiv.Perm (Fin p), ((permSgn q (permToList p σ) : ℕ) : ZMod q) *
        (finalNode.2.map (fun lf =>
          if lf.2.1 = Lpre σ ++ [0] ++ Lpost σ then leafTerm q V j lf else 0)).sum) -
      (∑ σ : Equiv.Perm (Fin p), ∑ y0 ∈ (Finset.range p).erase (iStar - 1),
        ((permSgn q (permToList p σ) : ℕ) : ZMod q) *
          (finalNode.2.map (fun lf =>
            if lf.2.1 = Lpre σ ++ [y0 + 1] ++ Lpost σ then
              ((deltaAt q reps lf (σ.symm iFin).1 : ℕ) : ZMod q) * leafTerm q V j lf
            else 0)).sum) := by ring
  rw [hcombine, h1, h2, h3, sub_eq_add_neg, sub_eq_add_neg, list_sum_map_neg, list_sum_map_neg,
    ← list_sum_map_add, ← list_sum_map_add]
  congr 1
  refine List.map_congr_left fun lf _ => ?_
  unfold leafSumCU
  dsimp only [Lpre, Lpost, iFin]
  ring

private theorem list_findIdx_unique (l : List ℕ) (P : ℕ → Bool) {x₀ : ℕ} (hx : x₀ < l.length)
    (hP : ∀ x < l.length, P (l.getD x 0) = true ↔ x = x₀) :
    l.findIdx P = x₀ := by
  rw [List.findIdx_eq hx]
  refine ⟨?_, fun j hj => ?_⟩
  · rw [← List.getD_eq_getElem l 0 hx]
    exact (hP x₀ hx).2 rfl
  · rw [← List.getD_eq_getElem l 0 (hj.trans hx)]
    exact Bool.eq_false_iff.2 (fun h => (by omega : j ≠ x₀) ((hP j (hj.trans hx)).1 h))

private theorem leafCoeffCU_eq_leafSum {q p : ℕ} [Fact q.Prime] (hq : 5 ≤ q)
    (_hp : p = (q + 3) / 4 - 1) {reps : List ℕ} (hreps : reps = aReps (List.range q) q)
    {iStar cPos cBeta : ℕ} (hi1 : 1 ≤ iStar) (hip : iStar ≤ p)
    (_hcBeta : cBeta = 1 ∨ cBeta = q - 1)
    (hdC : cPos - reps.getD iStar 0 = 0 ∨ cPos - reps.getD iStar 0 = 1)
    (lf : Leaf) (hlen : lf.2.1.length = p) (_halps_len : lf.2.2.1.length = p)
    (_hbts_len : lf.2.2.2.length = p) (_hcls_b : ∀ x ∈ lf.2.1, x ≤ p)
    (_hbts_b : ∀ b ∈ lf.2.2.2, b = 1 ∨ b = q - 1)
    (hwf : ∀ m < p, 1 ≤ lf.2.2.1.getD m 0 ∧ lf.2.2.1.getD m 0 < q ∧
      classify q (lf.2.2.1.getD m 0) = (lf.2.1.getD m 0, lf.2.2.2.getD m 0)) :
    ((leafCoeffCU q p reps iStar cPos cBeta lf : ℕ) : ZMod q) =
      ((cBeta : ℕ) : ZMod q) * leafSumCU q p reps iStar (cPos - reps.getD iStar 0) hi1 hip lf *
        ((prodBts q lf.2.2.2 : ℕ) : ZMod q) := by
  have hq0 : q ≠ 0 := by omega
  have _ : NeZero q := ⟨hq0⟩
  set lbls := lf.2.1
  set dC := cPos - reps.getD iStar 0
  set pB := prodBts q lf.2.2.2
  set pIdx := List.range p
  set pRange := pIdx.map (· + 1)
  set iFin : Fin p := ⟨iStar - 1, by omega⟩
  have hperm_mem_ge1 : ∀ σ : Equiv.Perm (Fin p), ∀ x ∈ permToList p σ, 1 ≤ x :=
    fun σ x hx => (permToList_mem_bounds p σ x hx).1
  have hzero_not_perm : ∀ σ : Equiv.Perm (Fin p),
      0 ∉ (permToList p σ) := fun σ h0 => by linarith [hperm_mem_ge1 σ 0 h0]
  have hsplit_not_perm : ∀ σ : Equiv.Perm (Fin p),
      let l0 := (permToList p σ).take (σ.symm iFin).1 ++ [0] ++ (permToList p σ).drop ((σ.symm iFin).1 + 1)
      0 ∈ l0 ∧ (∀ x ∈ l0, x = 0 ∨ (1 ≤ x ∧ x ≤ p ∧ x ≠ iStar)) := by
    intro σ
    have hm : (σ.symm iFin).1 < (permToList p σ).length := by rw [permToList_length]; exact (σ.symm iFin).2
    refine ⟨by simp [List.mem_append], fun x hx => ?_⟩
    have hmem : ∃ idx < p, ((permToList p σ).take (σ.symm iFin).1 ++ [0] ++
        (permToList p σ).drop ((σ.symm iFin).1 + 1)).getD idx 0 = x := by
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hx
      have hidxp : idx < p := by
        rw [list_split_at_len _ hm, permToList_length] at hidx; exact hidx
      exact ⟨idx, hidxp, List.getD_eq_getElem _ 0 hidx⟩
    obtain ⟨idx, hidx, hx_eq⟩ := hmem
    rw [list_split_at_getD_val _ hm 0 (by rw [permToList_length]; exact hidx)] at hx_eq
    split_ifs at hx_eq with heq
    · exact Or.inl hx_eq.symm
    · right
      rw [← hx_eq, permToList_getD p σ hidx]
      have hne : (⟨idx, hidx⟩ : Fin p) ≠ σ.symm iFin := fun h => heq (congrArg Fin.val h)
      have hne2 : σ ⟨idx, hidx⟩ ≠ iFin := fun h => hne (by simpa using congrArg σ.symm h)
      have hne_val : (σ ⟨idx, hidx⟩).1 ≠ iFin.1 := fun h => hne2 (Fin.ext h)
      exact ⟨by omega, (σ ⟨idx, hidx⟩).2, by dsimp [iFin] at hne_val; omega⟩
  have hsplit_y_props : ∀ σ : Equiv.Perm (Fin p), ∀ y0 ∈ (Finset.range p).erase (iStar - 1),
      let ly := (permToList p σ).take (σ.symm iFin).1 ++ [y0 + 1] ++ (permToList p σ).drop ((σ.symm iFin).1 + 1)
      (∀ x ∈ ly, 1 ≤ x ∧ x ≤ p ∧ x ≠ iStar) ∧
      (∀ x, 1 ≤ x → x ≤ p → x ≠ iStar → x ∈ ly) := by
    intro σ y0 hy0
    obtain ⟨hyne, hyr⟩ := Finset.mem_erase.1 hy0
    rw [Finset.mem_range] at hyr
    have hm : (σ.symm iFin).1 < (permToList p σ).length := by rw [permToList_length]; exact (σ.symm iFin).2
    refine ⟨fun x hx => ?_, fun x hx1 hxp hxne => ?_⟩
    · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hx
      have hidxp : idx < p := by rw [list_split_at_len _ hm, permToList_length] at hidx; exact hidx
      rw [← List.getD_eq_getElem _ 0 hidx,
        list_split_at_getD_val _ hm (y0 + 1) (by rw [permToList_length]; exact hidxp)]
      split_ifs with heq
      · exact ⟨by omega, by omega, by omega⟩
      · rw [permToList_getD p σ hidxp]
        have hne : (⟨idx, hidxp⟩ : Fin p) ≠ σ.symm iFin := fun h => heq (congrArg Fin.val h)
        have hne2 : σ ⟨idx, hidxp⟩ ≠ iFin := fun h => hne (by simpa using congrArg σ.symm h)
        have hne_val : (σ ⟨idx, hidxp⟩).1 ≠ iFin.1 := fun h => hne2 (Fin.ext h)
        exact ⟨by omega, (σ ⟨idx, hidxp⟩).2, by dsimp [iFin] at hne_val; omega⟩
    · let xFin : Fin p := ⟨x - 1, by omega⟩
      have hxi : xFin ≠ iFin := Fin.ne_of_val_ne (by dsimp [xFin, iFin]; omega)
      have hidx : (σ.symm xFin).1 < (permToList p σ).length := by
        rw [permToList_length]; exact (σ.symm xFin).2
      have hne : (σ.symm xFin).1 ≠ (σ.symm iFin).1 := fun h => hxi (by
        have heq : σ.symm xFin = σ.symm iFin := Fin.ext h
        simpa using congrArg σ heq)
      have hval : ((permToList p σ).take (σ.symm iFin).1 ++ [y0 + 1] ++
          (permToList p σ).drop ((σ.symm iFin).1 + 1)).getD (σ.symm xFin).1 0 = x := by
        rw [list_split_at_getD_val _ hm _ hidx, if_neg hne, permToList_getD p σ (σ.symm xFin).2,
          Fin.eta, Equiv.apply_symm_apply]
        dsimp [xFin]; omega
      have hlen_ly : (σ.symm xFin).1 < ((permToList p σ).take (σ.symm iFin).1 ++ [y0 + 1] ++
          (permToList p σ).drop ((σ.symm iFin).1 + 1)).length := by
        rw [list_split_at_len _ hm]; exact hidx
      rw [← hval, List.getD_eq_getElem _ 0 hlen_ly]
      exact List.getElem_mem _
  unfold leafCoeffCU leafSumCU
  dsimp only
  rw [if_neg (by simp only [beq_iff_eq]; omega), hlen, beq_self_eq_true, Bool.not_true,
    if_neg Bool.false_ne_true]
  by_cases hperm : pRange.all (fun i => lbls.any (· == i)) = true
  · rw [if_pos hperm]
    obtain ⟨σ₀, hσ₀, hσ₀_uniq⟩ := isPerm_iff_exists_perm p lbls hlen hperm
    have htermStar : (∑ σ : Equiv.Perm (Fin p),
        if lbls = permToList p σ then
          (((dC : ℕ) : ZMod q) - ((deltaAt q reps lf (σ.symm iFin).1 : ℕ) : ZMod q)) *
            ((permSgn q (permToList p σ) : ℕ) : ZMod q)
        else 0) =
        (((dC : ℕ) : ZMod q) - ((deltaAt q reps lf (σ₀.symm iFin).1 : ℕ) : ZMod q)) *
          ((permSgn q lbls : ℕ) : ZMod q) := by
      rw [Finset.sum_eq_single σ₀]
      · rw [if_pos hσ₀.symm, hσ₀]
      · intro σ _ hne
        rw [if_neg (fun heq => hne (hσ₀_uniq σ heq.symm))]
      · intro hnot; exact absurd (Finset.mem_univ σ₀) hnot
    have hterm0 : (∑ σ : Equiv.Perm (Fin p),
        if lbls = (permToList p σ).take (σ.symm iFin).1 ++ [0] ++ (permToList p σ).drop ((σ.symm iFin).1 + 1) then
          ((permSgn q (permToList p σ) : ℕ) : ZMod q)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun σ _ => ?_
      rw [if_neg]
      intro heq
      have h0 : 0 ∈ lbls := heq ▸ (hsplit_not_perm σ).1
      exact hzero_not_perm σ₀ (hσ₀.symm ▸ h0)
    have hterm1 : (∑ σ : Equiv.Perm (Fin p), ∑ y0 ∈ (Finset.range p).erase (iStar - 1),
        if lbls = (permToList p σ).take (σ.symm iFin).1 ++ [y0 + 1] ++
            (permToList p σ).drop ((σ.symm iFin).1 + 1) then
          ((deltaAt q reps lf (σ.symm iFin).1 : ℕ) : ZMod q) * ((permSgn q (permToList p σ) : ℕ) : ZMod q)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun y0 hy0 => ?_
      rw [if_neg]
      intro heq
      have hi_mem : iStar ∈ lbls := by
        rw [← hσ₀]
        have hget : (permToList p σ₀).getD (σ₀.symm iFin).1 0 = iStar := by
          rw [permToList_getD p σ₀ (σ₀.symm iFin).2, Fin.eta, Equiv.apply_symm_apply]
          dsimp [iFin]; omega
        rw [← hget, List.getD_eq_getElem _ 0 (by rw [permToList_length]; exact (σ₀.symm iFin).2)]
        exact List.getElem_mem _
      exact ((hsplit_y_props σ y0 hy0).1 iStar (heq ▸ hi_mem)).2.2 rfl
    have hj_eq : lbls.findIdx (· == iStar) = (σ₀.symm iFin).1 := by
      apply list_findIdx_unique lbls (· == iStar) (by rw [hlen]; exact (σ₀.symm iFin).2)
      intro x hx
      rw [hlen] at hx
      rw [← hσ₀, permToList_getD p σ₀ hx, beq_iff_eq]
      constructor
      · intro heq
        have hfin : σ₀ ⟨x, hx⟩ = iFin := Fin.ext (by dsimp [iFin]; omega)
        simpa using congrArg Fin.val (congrArg σ₀.symm hfin)
      · intro heq
        have hfin : (⟨x, hx⟩ : Fin p) = σ₀.symm iFin := Fin.ext heq
        rw [hfin, Equiv.apply_symm_apply]
        dsimp [iFin]; omega
    have hwf_j := hwf (σ₀.symm iFin).1 (σ₀.symm iFin).2
    have hlbl_j : lbls.getD (σ₀.symm iFin).1 0 = iStar := by
      rw [← hσ₀, permToList_getD p σ₀ (σ₀.symm iFin).2, Fin.eta, Equiv.apply_symm_apply]
      dsimp [iFin]; omega
    have hdJ := deltaAt_zero_or_one hq hreps lf (σ₀.symm iFin).1
      hwf_j.1 hwf_j.2.1 (by dsimp [lbls] at hlbl_j; rw [hlbl_j]; exact hi1) hwf_j.2.2
    rw [htermStar, hterm0, hterm1, sub_zero, sub_zero, hj_eq]
    have hdC' : cPos - reps.getD iStar 0 = 0 ∨ cPos - reps.getD iStar 0 = 1 := hdC
    dsimp only [dC, pB]
    rcases hdC' with hdC0 | hdC1 <;> rcases hdJ with hdJ0 | hdJ1
    · rw [hdC0, hdJ0]; simp [mulq, hq0]
    · rw [hdC0, hdJ1]
      rw [if_neg (by decide), if_neg (by decide), cast_mulq hq0, cast_negq hq0, cast_mulq hq0]
      ring
    · rw [hdC1, hdJ0]
      rw [if_neg (by decide), if_pos (by decide), cast_mulq hq0, cast_mulq hq0]
      ring
    · rw [hdC1, hdJ1]; simp [mulq, hq0]
  · rw [if_neg hperm]
    have htermStar : (∑ σ : Equiv.Perm (Fin p),
        if lbls = permToList p σ then
          (((dC : ℕ) : ZMod q) - ((deltaAt q reps lf (σ.symm iFin).1 : ℕ) : ZMod q)) *
            ((permSgn q (permToList p σ) : ℕ) : ZMod q)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun σ _ => ?_
      rw [if_neg (fun heq : lbls = permToList p σ => hperm (heq.symm ▸ permToList_isPerm p σ))]
    by_cases hhas0 : lbls.any (· == 0) = true
    · rw [if_pos hhas0]
      have h0mem : 0 ∈ lbls := by
        rw [List.any_eq_true] at hhas0
        obtain ⟨x, hx, hxeq⟩ := hhas0
        simp only [beq_iff_eq] at hxeq
        exact hxeq ▸ hx
      have hterm1 : (∑ σ : Equiv.Perm (Fin p), ∑ y0 ∈ (Finset.range p).erase (iStar - 1),
          if lbls = (permToList p σ).take (σ.symm iFin).1 ++ [y0 + 1] ++
              (permToList p σ).drop ((σ.symm iFin).1 + 1) then
            ((deltaAt q reps lf (σ.symm iFin).1 : ℕ) : ZMod q) * ((permSgn q (permToList p σ) : ℕ) : ZMod q)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun y0 hy0 => ?_
        rw [if_neg]
        intro heq
        have := (hsplit_y_props σ y0 hy0).1 0 (heq ▸ h0mem)
        omega
      set j := lbls.findIdx (· == 0)
      have hj_lt : j < p := by
        rw [← hlen, List.findIdx_lt_length]
        exact ⟨0, h0mem, rfl⟩
      have hlbl_j : lbls.getD j 0 = 0 := by
        rw [List.getD_eq_getElem lbls 0 (by rw [hlen]; exact hj_lt)]
        have hfg : (lbls[j] == 0) = true := List.findIdx_getElem (w := by rw [hlen]; exact hj_lt)
        simpa using hfg
      set lbls' := pIdx.map (fun idx => if idx == j then iStar else lbls.getD idx 0)
      have hlbls'_len : lbls'.length = p := by simp [lbls', pIdx]
      have hlbls'_getD : ∀ idx < p, lbls'.getD idx 0 = if idx = j then iStar else lbls.getD idx 0 := by
        intro idx hidx
        rw [List.getD_eq_getElem lbls' 0 (by rw [hlbls'_len]; exact hidx)]
        simp [lbls', pIdx]
      have hchar : ∀ σ : Equiv.Perm (Fin p),
          lbls = (permToList p σ).take (σ.symm iFin).1 ++ [0] ++
            (permToList p σ).drop ((σ.symm iFin).1 + 1) →
          (σ.symm iFin).1 = j ∧ permToList p σ = lbls' := by
        intro σ heq
        have hm : (σ.symm iFin).1 < (permToList p σ).length := by
          rw [permToList_length]; exact (σ.symm iFin).2
        have hjm : j = (σ.symm iFin).1 := by
          apply list_findIdx_unique lbls (· == 0) (by rw [hlen]; exact (σ.symm iFin).2)
          intro x hx
          rw [hlen] at hx
          rw [heq, list_split_at_getD_val _ hm 0 (by rw [permToList_length]; exact hx), beq_iff_eq]
          split_ifs with hxm
          · simp [hxm]
          · have hge := hperm_mem_ge1 σ ((permToList p σ).getD x 0)
              (by rw [List.getD_eq_getElem _ 0 (by rw [permToList_length]; exact hx)]; exact List.getElem_mem _)
            exact ⟨fun h => by omega, fun h => absurd h hxm⟩
        refine ⟨hjm.symm, ?_⟩
        apply List.ext_getElem (by rw [permToList_length, hlbls'_len])
        intro idx h1 h2
        have hidx : idx < p := by rw [permToList_length] at h1; exact h1
        rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2, hlbls'_getD idx hidx]
        by_cases hij : idx = j
        · rw [if_pos hij, hij, hjm, permToList_getD p σ (σ.symm iFin).2, Fin.eta, Equiv.apply_symm_apply]
          dsimp [iFin]; omega
        · rw [if_neg hij]
          have hget := congrArg (fun l => l.getD idx 0) heq
          rw [list_split_at_getD_val _ hm 0 (by rw [permToList_length]; exact hidx), if_neg (by omega)] at hget
          exact hget.symm
      by_cases hperm' : pRange.all (fun i => lbls'.any (· == i)) = true
      · rw [if_pos hperm']
        obtain ⟨σ₀, hσ₀, hσ₀_uniq⟩ := isPerm_iff_exists_perm p lbls' hlbls'_len hperm'
        have hm0 : (σ₀.symm iFin).1 = j := by
          have h1 : (permToList p σ₀).getD j 0 = iStar := by
            rw [hσ₀, hlbls'_getD j hj_lt, if_pos rfl]
          rw [permToList_getD p σ₀ hj_lt] at h1
          have hfin : σ₀ ⟨j, hj_lt⟩ = iFin := Fin.ext (by dsimp [iFin]; omega)
          exact (congrArg Fin.val (congrArg σ₀.symm hfin)).symm.trans (by simp)
        have hsol0 : lbls = (permToList p σ₀).take (σ₀.symm iFin).1 ++ [0] ++
            (permToList p σ₀).drop ((σ₀.symm iFin).1 + 1) := by
          have hm : (σ₀.symm iFin).1 < (permToList p σ₀).length := by
            rw [permToList_length]; exact (σ₀.symm iFin).2
          apply List.ext_getElem (by rw [hlen, list_split_at_len _ hm, permToList_length])
          intro idx h1 h2
          have hidx : idx < p := by omega
          rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2,
            list_split_at_getD_val _ hm 0 (by rw [permToList_length]; exact hidx), hm0]
          by_cases hij : idx = j
          · rw [if_pos hij, hij, hlbl_j]
          · rw [if_neg hij, hσ₀, hlbls'_getD idx hidx, if_neg hij]
        have hterm0 : (∑ σ : Equiv.Perm (Fin p),
            if lbls = (permToList p σ).take (σ.symm iFin).1 ++ [0] ++
                (permToList p σ).drop ((σ.symm iFin).1 + 1) then
              ((permSgn q (permToList p σ) : ℕ) : ZMod q)
            else 0) = ((permSgn q lbls' : ℕ) : ZMod q) := by
          rw [Finset.sum_eq_single σ₀]
          · rw [if_pos hsol0, hσ₀]
          · intro σ _ hne
            rw [if_neg (fun heq => hne (hσ₀_uniq σ (hchar σ heq).2))]
          · intro hnot; exact absurd (Finset.mem_univ σ₀) hnot
        rw [htermStar, hterm0, hterm1, zero_sub, sub_zero,
          cast_negq hq0, cast_mulq hq0, cast_mulq hq0]
        ring
      · rw [if_neg hperm']
        have hterm0 : (∑ σ : Equiv.Perm (Fin p),
            if lbls = (permToList p σ).take (σ.symm iFin).1 ++ [0] ++
                (permToList p σ).drop ((σ.symm iFin).1 + 1) then
              ((permSgn q (permToList p σ) : ℕ) : ZMod q)
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun σ _ => ?_
          rw [if_neg (fun heq => hperm' ((hchar σ heq).2 ▸ permToList_isPerm p σ))]
        rw [htermStar, hterm0, hterm1]
        simp
    · rw [if_neg hhas0]
      have hterm0 : (∑ σ : Equiv.Perm (Fin p),
          if lbls = (permToList p σ).take (σ.symm iFin).1 ++ [0] ++
              (permToList p σ).drop ((σ.symm iFin).1 + 1) then
            ((permSgn q (permToList p σ) : ℕ) : ZMod q)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun σ _ => ?_
        rw [if_neg]
        intro heq
        exact hhas0 (List.any_eq_true.2 ⟨0, heq ▸ (hsplit_not_perm σ).1, rfl⟩)
      by_cases hcase3 : (lbls.all (fun x => (1 ≤ x) && (x ≤ p) && !(x == iStar)) &&
          (pRange.filter (fun x => !(x == iStar))).all (fun x => lbls.any (· == x))) = true
      · rw [if_pos hcase3]
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          beq_eq_false_iff_ne, List.mem_filter, List.any_eq_true, beq_iff_eq] at hcase3
        rcases hcase3 with ⟨hall1_raw, hall2_raw⟩
        have hall1 : ∀ x ∈ lbls, 1 ≤ x ∧ x ≤ p ∧ x ≠ iStar := fun x hx =>
          ⟨(hall1_raw x hx).1.1, (hall1_raw x hx).1.2, (hall1_raw x hx).2⟩
        have hall2 : ∀ x, 1 ≤ x → x ≤ p → x ≠ iStar → x ∈ lbls := by
          intro x hx1 hxp hxne
          have hxm : x ∈ pRange := List.mem_map.2 ⟨x - 1, List.mem_range.2 (by omega), by omega⟩
          obtain ⟨y, hy, hyx⟩ := hall2_raw x ⟨hxm, hxne⟩
          exact hyx ▸ hy
        obtain ⟨a₀, b₀, hlt_ab, heq_ab, huniq⟩ :=
          case3_pigeonhole p iStar hi1 hip lbls hlen hall1 hall2
        set j := pIdx.findIdx (fun a => pIdx.any (fun b => (a < b) && (lbls.getD a 0 == lbls.getD b 0)))
        set k := pIdx.findIdx (fun b => (j < b) && (lbls.getD j 0 == lbls.getD b 0))
        have hj_eq : j = a₀.1 := by
          apply findIdx_range_unique p a₀.1 a₀.2
          intro a ha
          simp only [pIdx, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          constructor
          · rintro ⟨b, hb, hlt, heq⟩
            exact congrArg Fin.val (huniq ⟨a, ha⟩ ⟨b, hb⟩ hlt heq).1
          · intro ha_eq
            subst ha_eq
            exact ⟨b₀.1, b₀.2, hlt_ab, heq_ab⟩
        have hk_eq : k = b₀.1 := by
          apply findIdx_range_unique p b₀.1 b₀.2
          intro b hb
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hj_eq]
          constructor
          · rintro ⟨hlt, heq⟩
            exact congrArg Fin.val (huniq a₀ ⟨b, hb⟩ hlt heq).2
          · intro hb_eq
            subst hb_eq
            exact ⟨hlt_ab, heq_ab⟩
        set lbls' := pIdx.map (fun idx => if idx == j then iStar else lbls.getD idx 0)
        have hlbls'_len : lbls'.length = p := by simp [lbls', pIdx]
        have hlbls'_getD : ∀ idx < p, lbls'.getD idx 0 = if idx = j then iStar else lbls.getD idx 0 := by
          intro idx hidx
          rw [List.getD_eq_getElem lbls' 0 (by rw [hlbls'_len]; exact hidx)]
          simp [lbls', pIdx]
        have hperm' : pRange.all (fun i => lbls'.any (· == i)) = true := by
          rw [List.all_eq_true]
          intro i hi
          obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hi
          rw [List.mem_range] at hr
          rw [List.any_eq_true]
          by_cases hir : r + 1 = iStar
          · refine ⟨iStar, ?_, by simp [hir]⟩
            have hvk : lbls'.getD j 0 = iStar := by
              rw [hlbls'_getD j (hj_eq ▸ a₀.2), if_pos rfl]
            rw [← hvk, List.getD_eq_getElem _ 0 (by rw [hlbls'_len, hj_eq]; exact a₀.2)]
            exact List.getElem_mem _
          · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 (hall2 (r + 1) (by omega) (by omega) hir)
            have hidxp : idx < p := by rw [hlen] at hidx; exact hidx
            by_cases hij : idx = j
            · have hk_lt : k < p := hk_eq ▸ b₀.2
              have hkj : k ≠ j := by omega
              refine ⟨r + 1, ?_, by simp⟩
              have hvk : lbls'.getD k 0 = r + 1 := by
                rw [hlbls'_getD k hk_lt, if_neg hkj, hk_eq, ← heq_ab, ← hj_eq, ← hij,
                  List.getD_eq_getElem _ 0 hidx, hget]
              rw [← hvk, List.getD_eq_getElem _ 0 (by rw [hlbls'_len]; exact hk_lt)]
              exact List.getElem_mem _
            · refine ⟨r + 1, ?_, by simp⟩
              have hvi : lbls'.getD idx 0 = r + 1 := by
                rw [hlbls'_getD idx hidxp, if_neg hij, List.getD_eq_getElem _ 0 hidx, hget]
              rw [← hvi, List.getD_eq_getElem _ 0 (by rw [hlbls'_len]; exact hidxp)]
              exact List.getElem_mem _
        obtain ⟨σ₁, hσ₁, hσ₁_uniq⟩ := isPerm_iff_exists_perm p lbls' hlbls'_len hperm'
        have hab_ne : a₀ ≠ b₀ := Fin.ne_of_val_ne (by omega)
        set σ₂ := σ₁ * Equiv.swap a₀ b₀
        have hσ₁_symm : (σ₁.symm iFin).1 = a₀.1 := by
          have h1 : (permToList p σ₁).getD a₀.1 0 = iStar := by
            rw [hσ₁, hlbls'_getD a₀.1 a₀.2, if_pos hj_eq.symm]
          rw [permToList_getD p σ₁ a₀.2, Fin.eta] at h1
          have hfin : σ₁ a₀ = iFin := Fin.ext (by dsimp [iFin]; omega)
          exact (congrArg Fin.val (congrArg σ₁.symm hfin)).symm.trans (by simp)
        have hσ₂_symm : (σ₂.symm iFin).1 = b₀.1 := by
          have hs1 : σ₁.symm iFin = a₀ := Fin.ext hσ₁_symm
          have hs2 : σ₂.symm iFin = b₀ := by
            simp only [σ₂, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap,
              hs1, Equiv.swap_apply_left]
          exact congrArg Fin.val hs2
        have hσ_ne : σ₁ ≠ σ₂ := fun heq => hab_ne (Fin.ext (by rw [← hσ₁_symm, ← hσ₂_symm, heq]))
        have hσ₂_list : ∀ idx < p, (permToList p σ₂).getD idx 0 =
            if idx = b₀.1 then iStar else lbls.getD idx 0 := by
          intro idx hidx
          rw [setAt_permToList_swap p σ₁ a₀ b₀,
            List.getD_eq_getElem _ 0 (by simp [hidx]), List.getElem_map, List.getElem_range]
          simp only [beq_iff_eq]
          rw [hσ₁]
          by_cases hia : idx = a₀.1
          · rw [if_pos hia, if_neg (by omega), hlbls'_getD b₀.1 b₀.2, if_neg (by omega), ← heq_ab, hia]
          · rw [if_neg hia]
            by_cases hib : idx = b₀.1
            · rw [if_pos hib, if_pos hib, hlbls'_getD a₀.1 a₀.2, if_pos hj_eq.symm]
            · rw [if_neg hib, if_neg hib, hlbls'_getD idx hidx, if_neg (by omega)]
        have ha₀_mem : lbls.getD a₀.1 0 ∈ lbls := by
          rw [List.getD_eq_getElem _ 0 (by rw [hlen]; exact a₀.2)]
          exact List.getElem_mem _
        have ha₀_b := hall1 _ ha₀_mem
        set y₀ := lbls.getD a₀.1 0 - 1
        have hy₀_mem : y₀ ∈ (Finset.range p).erase (iStar - 1) :=
          Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 (by omega)⟩
        have huniq_sol : ∀ σ : Equiv.Perm (Fin p), ∀ y0 ∈ (Finset.range p).erase (iStar - 1),
            lbls = (permToList p σ).take (σ.symm iFin).1 ++ [y0 + 1] ++
              (permToList p σ).drop ((σ.symm iFin).1 + 1) ↔
            (σ = σ₁ ∧ y0 = y₀) ∨ (σ = σ₂ ∧ y0 = y₀) := by
          intro σ y0 hy0
          obtain ⟨hyne, hyr⟩ := Finset.mem_erase.1 hy0
          rw [Finset.mem_range] at hyr
          have hm : (σ.symm iFin).1 < (permToList p σ).length := by
            rw [permToList_length]; exact (σ.symm iFin).2
          constructor
          · intro heq
            let yFin : Fin p := ⟨y0, hyr⟩
            have hyi : yFin ≠ iFin := Fin.ne_of_val_ne (by dsimp [yFin, iFin]; omega)
            let m₀ := σ.symm iFin
            let n₀ := σ.symm yFin
            have hmn : m₀ ≠ n₀ := by
              intro h
              have h' := congrArg σ h
              simp only [m₀, n₀, Equiv.apply_symm_apply] at h'
              exact hyi h'.symm
            have hget_m : lbls.getD m₀.1 0 = y0 + 1 := by
              have hg := congrArg (fun l => l.getD m₀.1 0) heq
              rw [list_split_at_getD_val _ hm (y0 + 1) (by rw [permToList_length]; exact m₀.2),
                if_pos rfl] at hg
              exact hg
            have hget_n : lbls.getD n₀.1 0 = y0 + 1 := by
              have hg := congrArg (fun l => l.getD n₀.1 0) heq
              rw [list_split_at_getD_val _ hm (y0 + 1) (by rw [permToList_length]; exact n₀.2),
                if_neg (Fin.val_ne_of_ne hmn.symm), permToList_getD p σ n₀.2, Fin.eta,
                Equiv.apply_symm_apply] at hg
              exact hg
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hmn) with hlt_mn | hlt_nm
            · have hm_eq := huniq m₀ n₀ hlt_mn (hget_m.trans hget_n.symm)
              have hm1 : (σ.symm iFin).1 = a₀.1 := congrArg Fin.val hm_eq.1
              have hy_eq : y0 = y₀ := by
                have hgm : lbls.getD (σ.symm iFin).1 0 = y0 + 1 := hget_m
                rw [hm1] at hgm; omega
              have hperm_eq : permToList p σ = lbls' := by
                apply List.ext_getElem (by rw [permToList_length, hlbls'_len])
                intro idx h1 h2
                have hidx : idx < p := by rw [permToList_length] at h1; exact h1
                rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2, hlbls'_getD idx hidx]
                by_cases hij : idx = j
                · rw [if_pos hij, hij, hj_eq, ← hm1, permToList_getD p σ m₀.2, Fin.eta,
                    Equiv.apply_symm_apply]
                  dsimp [iFin]; omega
                · rw [if_neg hij]
                  have hg := congrArg (fun l => l.getD idx 0) heq
                  rw [list_split_at_getD_val _ hm (y0 + 1) (by rw [permToList_length]; exact hidx),
                    if_neg (by rw [hm1, ← hj_eq]; exact hij)] at hg
                  exact hg.symm
              exact Or.inl ⟨hσ₁_uniq σ hperm_eq, hy_eq⟩
            · have hn_eq := huniq n₀ m₀ hlt_nm (hget_n.trans hget_m.symm)
              have hm2 : (σ.symm iFin).1 = b₀.1 := congrArg Fin.val hn_eq.2
              have hy_eq : y0 = y₀ := by
                have hgm : lbls.getD (σ.symm iFin).1 0 = y0 + 1 := hget_m
                rw [hm2, ← heq_ab] at hgm; omega
              have hperm_eq : permToList p σ = permToList p σ₂ := by
                apply List.ext_getElem (by rw [permToList_length, permToList_length])
                intro idx h1 h2
                have hidx : idx < p := by rw [permToList_length] at h1; exact h1
                rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2, hσ₂_list idx hidx]
                by_cases hib : idx = b₀.1
                · rw [if_pos hib, hib, ← hm2, permToList_getD p σ m₀.2, Fin.eta, Equiv.apply_symm_apply]
                  dsimp [iFin]; omega
                · rw [if_neg hib]
                  have hg := congrArg (fun l => l.getD idx 0) heq
                  rw [list_split_at_getD_val _ hm (y0 + 1) (by rw [permToList_length]; exact hidx),
                    if_neg (by rw [hm2]; exact hib)] at hg
                  exact hg.symm
              exact Or.inr ⟨permToList_inj p hperm_eq, hy_eq⟩
          · rintro (⟨hσ_eq, hy_eq⟩ | ⟨hσ_eq, hy_eq⟩)
            · rw [hσ_eq, hy_eq]
              have hm1 : (σ₁.symm iFin).1 < (permToList p σ₁).length := by
                rw [permToList_length]; exact (σ₁.symm iFin).2
              apply List.ext_getElem (by rw [hlen, list_split_at_len _ hm1, permToList_length])
              intro idx h1 h2
              have hidx : idx < p := by omega
              rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2,
                list_split_at_getD_val _ hm1 _ (by rw [permToList_length]; exact hidx), hσ₁_symm]
              by_cases hia : idx = a₀.1
              · rw [if_pos hia, hia]; dsimp [y₀]; omega
              · rw [if_neg hia, hσ₁, hlbls'_getD idx hidx, if_neg (by omega)]
            · rw [hσ_eq, hy_eq]
              have hm2 : (σ₂.symm iFin).1 < (permToList p σ₂).length := by
                rw [permToList_length]; exact (σ₂.symm iFin).2
              apply List.ext_getElem (by rw [hlen, list_split_at_len _ hm2, permToList_length])
              intro idx h1 h2
              have hidx : idx < p := by omega
              rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2,
                list_split_at_getD_val _ hm2 _ (by rw [permToList_length]; exact hidx), hσ₂_symm]
              by_cases hib : idx = b₀.1
              · rw [if_pos hib, hib, ← heq_ab]; dsimp [y₀]; omega
              · rw [if_neg hib, hσ₂_list idx hidx, if_neg hib]
        have hsgn2 : ((permSgn q (permToList p σ₂) : ℕ) : ZMod q) =
            -((permSgn q lbls' : ℕ) : ZMod q) := by
          rw [← hσ₁]
          exact permSgn_permToList_swap (by omega : 3 ≤ q) σ₁ hab_ne
        have hterm1 : (∑ σ : Equiv.Perm (Fin p), ∑ y0 ∈ (Finset.range p).erase (iStar - 1),
            if lbls = (permToList p σ).take (σ.symm iFin).1 ++ [y0 + 1] ++
                (permToList p σ).drop ((σ.symm iFin).1 + 1) then
              ((deltaAt q reps lf (σ.symm iFin).1 : ℕ) : ZMod q) * ((permSgn q (permToList p σ) : ℕ) : ZMod q)
            else 0) =
            ((deltaAt q reps lf j : ℕ) : ZMod q) * ((permSgn q lbls' : ℕ) : ZMod q) -
            ((deltaAt q reps lf k : ℕ) : ZMod q) * ((permSgn q lbls' : ℕ) : ZMod q) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σ₁),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hσ_ne.symm, Finset.mem_univ _⟩)]
          have ht1 : (∑ y0 ∈ (Finset.range p).erase (iStar - 1),
              if lbls = (permToList p σ₁).take (σ₁.symm iFin).1 ++ [y0 + 1] ++
                  (permToList p σ₁).drop ((σ₁.symm iFin).1 + 1) then
                ((deltaAt q reps lf (σ₁.symm iFin).1 : ℕ) : ZMod q) * ((permSgn q (permToList p σ₁) : ℕ) : ZMod q)
              else 0) = ((deltaAt q reps lf j : ℕ) : ZMod q) * ((permSgn q lbls' : ℕ) : ZMod q) := by
            rw [Finset.sum_eq_single y₀]
            · rw [if_pos ((huniq_sol σ₁ y₀ hy₀_mem).2 (Or.inl ⟨rfl, rfl⟩)), hσ₁_symm, hj_eq, hσ₁]
            · intro y0 hy0 hne
              rw [if_neg (fun heq => by rcases (huniq_sol σ₁ y0 hy0).1 heq with ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd h (by omega))]
            · intro hnot; exact absurd hy₀_mem hnot
          have ht2 : (∑ y0 ∈ (Finset.range p).erase (iStar - 1),
              if lbls = (permToList p σ₂).take (σ₂.symm iFin).1 ++ [y0 + 1] ++
                  (permToList p σ₂).drop ((σ₂.symm iFin).1 + 1) then
                ((deltaAt q reps lf (σ₂.symm iFin).1 : ℕ) : ZMod q) * ((permSgn q (permToList p σ₂) : ℕ) : ZMod q)
              else 0) = -(((deltaAt q reps lf k : ℕ) : ZMod q) * ((permSgn q lbls' : ℕ) : ZMod q)) := by
            rw [Finset.sum_eq_single y₀]
            · rw [if_pos ((huniq_sol σ₂ y₀ hy₀_mem).2 (Or.inr ⟨rfl, rfl⟩)), hσ₂_symm, hk_eq, hsgn2]
              ring
            · intro y0 hy0 hne
              rw [if_neg (fun heq => by rcases (huniq_sol σ₂ y0 hy0).1 heq with ⟨h, _⟩ | ⟨_, h⟩ <;> exact absurd h (by omega))]
            · intro hnot; exact absurd hy₀_mem hnot
          have ht3 : (∑ σ ∈ (Finset.univ.erase σ₁).erase σ₂, ∑ y0 ∈ (Finset.range p).erase (iStar - 1),
              if lbls = (permToList p σ).take (σ.symm iFin).1 ++ [y0 + 1] ++
                  (permToList p σ).drop ((σ.symm iFin).1 + 1) then
                ((deltaAt q reps lf (σ.symm iFin).1 : ℕ) : ZMod q) * ((permSgn q (permToList p σ) : ℕ) : ZMod q)
              else 0) = 0 := by
            refine Finset.sum_eq_zero fun σ hσ => Finset.sum_eq_zero fun y0 hy0 => ?_
            have h1 := Finset.mem_erase.1 hσ
            have h2 := Finset.mem_erase.1 h1.2
            rw [if_neg (fun heq => by rcases (huniq_sol σ y0 hy0).1 heq with ⟨h, _⟩ | ⟨h, _⟩; exact h2.1 h; exact h1.1 h)]
          rw [ht1, ht2, ht3]
          ring
        have hwf_j := hwf j (hj_eq ▸ a₀.2)
        have hwf_k := hwf k (hk_eq ▸ b₀.2)
        have hb_mem : lbls.getD b₀.1 0 ∈ lbls := by
          rw [List.getD_eq_getElem _ 0 (by rw [hlen]; exact b₀.2)]
          exact List.getElem_mem _
        have hdJ := deltaAt_zero_or_one hq hreps lf j hwf_j.1 hwf_j.2.1
          (by change 1 ≤ lbls.getD j 0; rw [hj_eq]; exact ha₀_b.1) hwf_j.2.2
        have hdK := deltaAt_zero_or_one hq hreps lf k hwf_k.1 hwf_k.2.1
          (by change 1 ≤ lbls.getD k 0; rw [hk_eq]; exact (hall1 _ hb_mem).1) hwf_k.2.2
        rw [htermStar, hterm0, hterm1]
        dsimp only [pB]
        rcases hdJ with hdJ0 | hdJ1 <;> rcases hdK with hdK0 | hdK1
        · rw [hdJ0, hdK0]; simp [mulq, hq0]
        · rw [hdJ0, hdK1]
          rw [if_neg (by decide), if_neg (by decide), cast_mulq hq0, cast_mulq hq0]
          ring
        · rw [hdJ1, hdK0]
          rw [if_neg (by decide), if_pos (by decide), cast_mulq hq0, cast_negq hq0, cast_mulq hq0]
          ring
        · rw [hdJ1, hdK1]; simp [mulq, hq0]
      · rw [if_neg hcase3]
        have hterm1 : (∑ σ : Equiv.Perm (Fin p), ∑ y0 ∈ (Finset.range p).erase (iStar - 1),
            if lbls = (permToList p σ).take (σ.symm iFin).1 ++ [y0 + 1] ++
                (permToList p σ).drop ((σ.symm iFin).1 + 1) then
              ((deltaAt q reps lf (σ.symm iFin).1 : ℕ) : ZMod q) * ((permSgn q (permToList p σ) : ℕ) : ZMod q)
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun y0 hy0 => ?_
          rw [if_neg]
          intro heq
          apply hcase3
          have hsp := hsplit_y_props σ y0 hy0
          rw [← heq] at hsp
          simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
            beq_eq_false_iff_ne, List.mem_filter, List.any_eq_true, beq_iff_eq]
          refine ⟨fun x hx => ⟨⟨(hsp.1 x hx).1, (hsp.1 x hx).2.1⟩, (hsp.1 x hx).2.2⟩,
            fun x ⟨hxm, hxne⟩ => ?_⟩
          obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hxm
          rw [List.mem_range] at hr
          exact ⟨r + 1, hsp.2 (r + 1) (by omega) (by omega) hxne, rfl⟩
        rw [htermStar, hterm0, hterm1]
        simp

theorem coeffCU_spec {q d' L : ℕ} [Fact q.Prime]
    (hq : 5 ≤ q) (hd' : 1 ≤ d') (hqL : q ≤ L) (hbatchL : batchSzNat q d' ≤ L)
    (V : List (List ℕ)) (hVlen : V.length = batchSzNat q d')
    (hV : ∀ idx < V.length, (V.getD idx []).length = d' ∧ ∀ a ∈ V.getD idx [], a < q)
    {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c < q) :
    let p := (q + 3) / 4 - 1
    let reps := aReps (List.range q) q
    let res := buildReducible (List.range L) (List.range q) q p d' reps V
    let cb := classify q c
    let cPos := mulq q c cb.2
    ∀ j < d',
      (c : ZMod q) * toV q res.1 j =
        (res.2.map (fun lf =>
          ((leafCoeffCU q p reps cb.1 cPos cb.2 lf : ℕ) : ZMod q) * toV q (V.getD lf.1 []) j)).sum := by
  dsimp only
  set p := (q + 3) / 4 - 1
  set reps := aReps (List.range q) q
  set cb := classify q c
  set cPos := mulq q c cb.2
  have hq0 : q ≠ 0 := by omega
  have hspec := buildReducible_spec hq hd' hqL hbatchL V hVlen hV
  rcases hspec with ⟨hinv, hres2, _, _, hres_sum⟩
  intro j hj
  by_cases hi0 : cb.1 = 0
  · have hzc : ((cb.2 : ℕ) : ZMod q) = (c : ZMod q) := classify_zero_coeff hq hc1 hc2 hi0
    rw [hres_sum j hj, ← hzc, list_sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun lf _ => ?_
    unfold leafCoeffCU
    simp only [hi0, beq_self_eq_true, ↓reduceIte, cast_mulq hq0, mul_assoc]
    dsimp only [p]
  · have hcs := classify_spec hq hc1 hc2
    have hi1 : 1 ≤ cb.1 := Nat.pos_of_ne_zero hi0
    have hip : cb.1 ≤ p := by
      have h1 : cb.1 < (q + 3) / 4 := hcs.1
      omega
    have hLspec := hcs.2.2.2.2.2.2.2.2.2 q le_rfl hi1
    dsimp only at hLspec
    have hL1 : reps.getD cb.1 0 ≤ cPos := hLspec.1
    have hL2 : cPos ≤ reps.getD cb.1 0 + 1 := hLspec.2.1
    have hdC : cPos - reps.getD cb.1 0 = 0 ∨ cPos - reps.getD cb.1 0 = 1 := by omega
    have hcPos_eq : ((cPos : ℕ) : ZMod q) =
        (((aReps (List.range q) q).getD cb.1 0 : ℕ) : ZMod q) +
          ((cPos - reps.getD cb.1 0 : ℕ) : ZMod q) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le hL1]
    have hmain := coeffCU_eq_leafSum hq hd' hqL hbatchL V hVlen hV hi1 hip hcPos_eq j hj
    dsimp only at hmain
    have hfinal_len1 : (((List.range L).take p).foldl (redStepNode (List.range L) (List.range q) q p reps L)
        (((List.range L).take V.length).map (fun idx => (V.getD idx [], [(idx, [], [], [])])), d')).1.length = 1 := by
      rw [hinv.2.1, remBatchProd_self]
    have hfinal_mem : (((List.range L).take p).foldl (redStepNode (List.range L) (List.range q) q p reps L)
        (((List.range L).take V.length).map (fun idx => (V.getD idx [], [(idx, [], [], [])])), d')).1.getD 0 ([], []) ∈
        (((List.range L).take p).foldl (redStepNode (List.range L) (List.range q) q p reps L)
          (((List.range L).take V.length).map (fun idx => (V.getD idx [], [(idx, [], [], [])])), d')).1 := by
      rw [List.getD_eq_getElem _ ([], []) (by omega)]
      exact List.getElem_mem _
    have hcast_c : (c : ZMod q) = ((cb.2 : ℕ) : ZMod q) * ((cPos : ℕ) : ZMod q) := hcs.2.2.2.2.2.2.2.2.1
    rw [hcast_c, mul_assoc, hmain, list_sum_map_mul_left, hres2]
    congr 1
    refine List.map_congr_left fun lf hlf => ?_
    have hlf_wf := (hinv.2.2.1 _ hfinal_mem).2.2 lf hlf
    have hcu := leafCoeffCU_eq_leafSum hq (p := p) rfl rfl hi1 hip hcs.2.1 hdC lf
      hlf_wf.2.1 hlf_wf.2.2.1 hlf_wf.2.2.2.1 hlf_wf.2.2.2.2.1 hlf_wf.2.2.2.2.2.1 hlf_wf.2.2.2.2.2.2
    rw [hcu, leafTerm]
    ring

theorem leafCoeffCU_nonzero_of_c {q d' L : ℕ} [Fact q.Prime]
    (hq : 5 ≤ q) (hd' : 1 ≤ d') (hqL : q ≤ L) (hbatchL : batchSzNat q d' ≤ L)
    (V : List (List ℕ)) (hVlen : V.length = batchSzNat q d')
    (hV : ∀ idx < V.length, (V.getD idx []).length = d' ∧ ∀ a ∈ V.getD idx [], a < q)
    {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c < q) :
    let p := (q + 3) / 4 - 1
    let reps := aReps (List.range q) q
    let res := buildReducible (List.range L) (List.range q) q p d' reps V
    let cb := classify q c
    let cPos := mulq q c cb.2
    ∃ lf ∈ res.2,
      leafCoeffCU q p reps cb.1 cPos cb.2 lf = 1 ∨
      leafCoeffCU q p reps cb.1 cPos cb.2 lf = q - 1 := by
  dsimp only
  set p := (q + 3) / 4 - 1
  set reps := aReps (List.range q) q
  set cb := classify q c
  set cPos := mulq q c cb.2
  have hcs := classify_spec hq hc1 hc2
  by_cases hi0 : cb.1 = 0
  · obtain ⟨lf, hlf, _, hu⟩ := leafCoeffU_nonzero_of_id hq hd' hqL hbatchL V hVlen hV
    refine ⟨lf, hlf, ?_⟩
    unfold leafCoeffCU
    simp only [hi0, beq_self_eq_true, ↓reduceIte]
    exact mulq_one_or_sub_one hq hcs.2.1 hu
  · have hi1 : 1 ≤ cb.1 := Nat.pos_of_ne_zero hi0
    have hip : cb.1 ≤ p := by
      have h1 : cb.1 < (q + 3) / 4 := hcs.1
      omega
    have hspec := buildReducible_spec hq hd' hqL hbatchL V hVlen hV
    rcases hspec with ⟨hinv, hres2, _, _, _⟩
    set finalSt := ((List.range L).take p).foldl (redStepNode (List.range L) (List.range q) q p reps L)
      (((List.range L).take V.length).map (fun idx => (V.getD idx [], [(idx, [], [], [])])), d')
    set finalNode := finalSt.1.getD 0 ([], [])
    have hfinal_len1 : finalSt.1.length = 1 := by rw [hinv.2.1, remBatchProd_self]
    have hfinal_mem : finalNode ∈ finalSt.1 := by
      dsimp only [finalNode]
      rw [List.getD_eq_getElem finalSt.1 ([], []) (by omega)]
      exact List.getElem_mem _
    set targetLbls := (List.range p).map (fun idx => if idx == cb.1 - 1 then 0 else idx + 1)
    have ht_len : targetLbls.length = p := by simp [targetLbls]
    have ht_b : ∀ x ∈ targetLbls, x ≤ p := by
      intro x hx
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.1 hx
      rw [List.mem_range] at hidx
      split_ifs <;> omega
    obtain ⟨lf, hlf_mem, hlf_lbl⟩ := hinv.2.2.2.2.1 finalNode hfinal_mem targetLbls ht_len ht_b
    have hlf_wf := (hinv.2.2.1 finalNode hfinal_mem).2.2 lf hlf_mem
    refine ⟨lf, by rw [hres2]; exact hlf_mem, ?_⟩
    have ht_getD : ∀ idx < p, targetLbls.getD idx 0 = if idx = cb.1 - 1 then 0 else idx + 1 := by
      intro idx hidx
      rw [List.getD_eq_getElem targetLbls 0 (by rw [ht_len]; exact hidx)]
      simp [targetLbls]
    have ht_not_perm : ¬(((List.range p).map (· + 1)).all (fun i => targetLbls.any (· == i)) = true) := by
      intro hall
      rw [List.all_eq_true] at hall
      have hcb_in : cb.1 ∈ (List.range p).map (· + 1) :=
        List.mem_map.2 ⟨cb.1 - 1, List.mem_range.2 (by omega), by omega⟩
      have hany := hall cb.1 hcb_in
      rw [List.any_eq_true] at hany
      obtain ⟨x, hx, hxeq⟩ := hany
      simp only [beq_iff_eq] at hxeq
      subst hxeq
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hx
      have hidxp : idx < p := by rw [ht_len] at hidx; exact hidx
      rw [← List.getD_eq_getElem _ 0 hidx, ht_getD idx hidxp] at hget
      split_ifs at hget <;> omega
    have ht_has0 : targetLbls.any (· == 0) = true := by
      rw [List.any_eq_true]
      refine ⟨0, ?_, rfl⟩
      have htz : targetLbls.getD (cb.1 - 1) 0 = 0 := by
        rw [ht_getD (cb.1 - 1) (by omega), if_pos rfl]
      rw [← htz, List.getD_eq_getElem _ 0 (by rw [ht_len]; omega)]
      exact List.getElem_mem _
    have ht_find0 : targetLbls.findIdx (· == 0) = cb.1 - 1 := by
      apply list_findIdx_unique targetLbls (· == 0) (by rw [ht_len]; omega)
      intro x hx
      rw [ht_len] at hx
      rw [ht_getD x hx, beq_iff_eq]
      split_ifs with h <;> simp [h]
    have ht_repl : (List.range p).map (fun idx =>
        if idx == cb.1 - 1 then cb.1 else targetLbls.getD idx 0) = permToList p 1 := by
      apply List.ext_getElem (by simp [permToList_length])
      intro idx h1 h2
      have hidx : idx < p := by simpa using h1
      rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2,
        List.getD_eq_getElem _ 0 (by simp [hidx]), List.getElem_map, List.getElem_range,
        permToList_getD p 1 hidx, ht_getD idx hidx]
      simp only [Equiv.Perm.coe_one, id_eq, beq_iff_eq]
      split_ifs <;> omega
    unfold leafCoeffCU
    dsimp only
    rw [if_neg (by simp only [beq_iff_eq]; omega), hlf_lbl, ht_len, beq_self_eq_true, Bool.not_true,
      if_neg Bool.false_ne_true, if_neg ht_not_perm, if_pos ht_has0, ht_find0, ht_repl,
      if_pos (permToList_isPerm p 1)]
    exact negq_one_or_sub_one hq (mulq_one_or_sub_one hq hcs.2.1
      (mulq_one_or_sub_one hq (permSgn_values (by omega) _) (prodBts_eq_prod (by omega) _ hlf_wf.2.2.2.2.2.1).1))

private theorem eq_of_mem_of_nodup_map_fst {α β : Type*} (l : List (α × β)) (hnd : (l.map Prod.fst).Nodup)
    {a b : α × β} (ha : a ∈ l) (hb : b ∈ l) (heq : a.1 = b.1) : a = b := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd (heq ▸ List.mem_map.2 ⟨b, hb', rfl⟩) hnd.1
    · exact absurd (heq.symm ▸ List.mem_map.2 ⟨a, ha', rfl⟩) hnd.1
    · exact ih hnd.2 ha' hb'

private theorem finset_sum_filter_map_fst {m : ℕ} {R : Type*} [AddCommMonoid R]
    (l : List (ℕ × ℕ)) (hnd : (l.map Prod.fst).Nodup) (hlt : ∀ p ∈ l, p.1 < m)
    (v : Fin m → R) (val : ℕ) :
    ∑ i ∈ ((l.filter (fun p => p.2 == val)).map Prod.fst).toFinset,
      (if hi : i < m then v ⟨i, hi⟩ else 0) =
    (l.map (fun p => if p.2 = val then if hp : p.1 < m then v ⟨p.1, hp⟩ else 0 else 0)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    have ih' := ih hnd.2 (fun p hp => hlt p (List.mem_cons_of_mem _ hp))
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases hx : x.2 = val
    · rw [if_pos (by simp [hx]), List.map_cons, List.toFinset_cons, Finset.sum_insert,
        if_pos hx, dif_pos (hlt x List.mem_cons_self), ih']
      intro hmem
      rw [List.mem_toFinset, List.mem_map] at hmem
      obtain ⟨p, hp, hpf⟩ := hmem
      rw [List.mem_filter] at hp
      exact hnd.1 (hpf ▸ List.mem_map.2 ⟨p, hp.1, rfl⟩)
    · rw [if_neg (by simp [hx]), if_neg hx, zero_add, ih']

theorem signedZeroSum_correct {q d' L : ℕ} [Fact q.Prime]
    (hq : 5 ≤ q) (hqL : q ≤ L) (hmL : mBlkNat q d' ≤ L)
    (v : Fin (mBlkNat q d') → Fin d' → ZMod q) :
    let V := (List.finRange (mBlkNat q d')).map (fun i => (List.finRange d').map (fun j => (v i j).val))
    let res := signedZeroSum (List.range L) (List.range q) q d' V
    res.1.Nodup ∧ res.2.Nodup ∧ List.Disjoint res.1 res.2 ∧
    (∀ i ∈ res.1, i < mBlkNat q d') ∧
    (∀ i ∈ res.2, i < mBlkNat q d') ∧
    (res.1 ≠ [] ∨ res.2 ≠ []) ∧
    (∀ j : Fin d',
      (∑ i ∈ res.1.toFinset, (if hi : i < mBlkNat q d' then v ⟨i, hi⟩ j else 0)) -
      (∑ i ∈ res.2.toFinset, (if hi : i < mBlkNat q d' then v ⟨i, hi⟩ j else 0)) = 0) := by
  dsimp only
  have hm_pos : 0 < mBlkNat q d' := by
    rw [mBlkNat_eq]
    exact Nat.mul_pos (Nat.succ_pos d') (batchSzNat_pos q d')
  by_cases hd0 : d' = 0
  · subst hd0
    unfold signedZeroSum
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨List.nodup_singleton 0, List.nodup_nil, List.disjoint_nil_right [0],
      fun i hi => by rw [List.mem_singleton] at hi; rw [hi]; exact hm_pos,
      fun i hi => by simp at hi, Or.inl (by simp), fun j => Fin.elim0 j⟩
  · have hd' : 1 ≤ d' := Nat.pos_of_ne_zero hd0
    have hq0 : q ≠ 0 := by omega
    have _ : NeZero q := ⟨hq0⟩
    set V := (List.finRange (mBlkNat q d')).map (fun i => (List.finRange d').map (fun j => (v i j).val))
    have hVlen : V.length = mBlkNat q d' := by simp [V]
    have hV_spec : ∀ idx < mBlkNat q d', (V.getD idx []).length = d' ∧ ∀ a ∈ V.getD idx [], a < q := by
      intro idx hidx
      have hget : V.getD idx [] = (List.finRange d').map (fun j => (v ⟨idx, hidx⟩ j).val) := by
        rw [List.getD_eq_getElem V [] (by rw [hVlen]; exact hidx)]
        simp only [V, List.getElem_map, List.getElem_finRange]
        rfl
      rw [hget]
      refine ⟨by simp, fun a ha => ?_⟩
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha
      exact ZMod.val_lt _
    have hV_toV : ∀ idx (hidx : idx < mBlkNat q d') (j : Fin d'),
        toV q (V.getD idx []) j.1 = v ⟨idx, hidx⟩ j := by
      intro idx hidx j
      have hget : V.getD idx [] = (List.finRange d').map (fun j' => (v ⟨idx, hidx⟩ j').val) := by
        rw [List.getD_eq_getElem V [] (by rw [hVlen]; exact hidx)]
        simp only [V, List.getElem_map, List.getElem_finRange]
        rfl
      simp only [toV, hget]
      rw [List.getD_eq_getElem _ 0 (by simp [j.2]), List.getElem_map, List.getElem_finRange,
        ZMod.natCast_zmod_val]
      exact congrArg (v ⟨idx, hidx⟩) (Fin.ext rfl)
    set p := (q + 3) / 4 - 1
    set reps := aReps (List.range q) q
    have hbatchSz : V.length / (d' + 1) = batchSzNat q d' := by
      rw [hVlen, mBlkNat_eq, Nat.mul_div_cancel_left _ (Nat.succ_pos d')]
    have hbatchL : batchSzNat q d' ≤ L := (batchSzNat_le_mBlkNat q d').trans hmL
    have hdp1L : d' + 1 ≤ L := by
      have h1 : d' + 1 ≤ (d' + 1) * batchSzNat q d' := Nat.le_mul_of_pos_right _ (batchSzNat_pos q d')
      rw [← mBlkNat_eq] at h1
      exact h1.trans hmL
    have htake_d : (List.range L).take (d' + 1) = List.range (d' + 1) := by
      rw [List.take_range, min_eq_left hdp1L]
    let Vb : ℕ → List (List ℕ) := fun b => (V.drop (b * batchSzNat q d')).take (batchSzNat q d')
    have hVb_len : ∀ b < d' + 1, (Vb b).length = batchSzNat q d' := by
      intro b hb
      dsimp only [Vb]
      rw [List.length_take, List.length_drop, hVlen, mBlkNat_eq, min_eq_left]
      have hmul : (b + 1) * batchSzNat q d' ≤ (d' + 1) * batchSzNat q d' :=
        Nat.mul_le_mul_right _ hb
      rw [Nat.succ_mul] at hmul
      omega
    have hVb_getD : ∀ b < d' + 1, ∀ idx < batchSzNat q d',
        (Vb b).getD idx [] = V.getD (b * batchSzNat q d' + idx) [] := by
      intro b hb idx hidx
      have hlt_m : b * batchSzNat q d' + idx < mBlkNat q d' := by
        rw [mBlkNat_eq]
        have hmul : (b + 1) * batchSzNat q d' ≤ (d' + 1) * batchSzNat q d' :=
          Nat.mul_le_mul_right _ hb
        rw [Nat.succ_mul] at hmul
        omega
      rw [List.getD_eq_getElem (Vb b) [] (by rw [hVb_len b hb]; exact hidx),
        List.getElem_take, List.getElem_drop, ← List.getD_eq_getElem V [] (by rw [hVlen]; exact hlt_m)]
    have hVb_spec : ∀ b < d' + 1, ∀ idx < (Vb b).length,
        ((Vb b).getD idx []).length = d' ∧ ∀ a ∈ (Vb b).getD idx [], a < q := by
      intro b hb idx hidx
      rw [hVb_len b hb] at hidx
      rw [hVb_getD b hb idx hidx]
      have hlt_m : b * batchSzNat q d' + idx < mBlkNat q d' := by
        rw [mBlkNat_eq]
        have hmul : (b + 1) * batchSzNat q d' ≤ (d' + 1) * batchSzNat q d' :=
          Nat.mul_le_mul_right _ hb
        rw [Nat.succ_mul] at hmul
        omega
      exact hV_spec _ hlt_m
    let batches := (List.range (d' + 1)).map (fun b =>
      buildReducible (List.range L) (List.range q) q p d' reps (Vb b))
    have hbatches_len : batches.length = d' + 1 := by simp [batches]
    have hbatches_getD : ∀ b < d' + 1,
        batches.getD b ([], []) = buildReducible (List.range L) (List.range q) q p d' reps (Vb b) := by
      intro b hb
      rw [List.getD_eq_getElem batches ([], []) (by rw [hbatches_len]; exact hb)]
      simp [batches]
    let U := batches.map Prod.fst
    have hUlen : U.length = d' + 1 := by simp [U, hbatches_len]
    have hU_spec : ∀ b < d' + 1, (U.getD b []).length = d' ∧ ∀ a ∈ U.getD b [], a < q := by
      intro b hb
      have hget : U.getD b [] = (buildReducible (List.range L) (List.range q) q p d' reps (Vb b)).1 := by
        rw [List.getD_eq_getElem U [] (by rw [hUlen]; exact hb)]
        simp only [U, List.getElem_map, ← List.getD_eq_getElem batches ([], []) (by rw [hbatches_len]; exact hb),
          hbatches_getD b hb]
      rw [hget]
      have hbs := buildReducible_spec hq hd' hqL hbatchL (Vb b) (hVb_len b hb) (hVb_spec b hb)
      exact ⟨hbs.2.2.1, hbs.2.2.2.1⟩
    set gamma := findDep (List.range L) (List.range q) q U
    have hfd := findDep_spec (by omega : 3 ≤ q) hqL hdp1L (by omega : d' < d' + 1) U hUlen hU_spec
    rcases hfd with ⟨hglen, hglt, hgsum, b₀, hb0_lt, hb0_eq⟩
    let allLeaves := (List.range (d' + 1)).flatMap (fun b =>
      let c := gamma.getD b 0
      if c == 0 then []
      else
        let cb := classify q c
        let cPos := mulq q c cb.2
        ((batches.getD b ([], [])).2).map (fun lf =>
          (b * batchSzNat q d' + lf.1, leafCoeffCU q p reps cb.1 cPos cb.2 lf)))
    have hnegq1 : negq q 1 = q - 1 := by
      unfold negq
      rw [if_neg (by simp [hq0]), Nat.mod_eq_of_lt (by omega : 1 < q),
        Nat.mod_eq_of_lt (by omega : q - 1 < q)]
    have hpiece_bd : ∀ b < d' + 1,
        ∀ pr ∈ (let c := gamma.getD b 0
          if c == 0 then []
          else
            let cb := classify q c
            let cPos := mulq q c cb.2
            ((batches.getD b ([], [])).2).map (fun lf =>
              (b * batchSzNat q d' + lf.1, leafCoeffCU q p reps cb.1 cPos cb.2 lf))),
          b * batchSzNat q d' ≤ pr.1 ∧ pr.1 < (b + 1) * batchSzNat q d' ∧
          (pr.2 = 0 ∨ pr.2 = 1 ∨ pr.2 = q - 1) := by
      intro b hb pr hpr
      dsimp only at hpr
      by_cases hc0 : gamma.getD b 0 = 0
      · rw [if_pos (by simp only [beq_iff_eq]; exact hc0)] at hpr
        simp at hpr
      · rw [if_neg (by simp only [beq_iff_eq]; exact hc0)] at hpr
        obtain ⟨lf, hlf, rfl⟩ := List.mem_map.1 hpr
        rw [hbatches_getD b hb] at hlf
        have hbs := buildReducible_spec hq hd' hqL hbatchL (Vb b) (hVb_len b hb) (hVb_spec b hb)
        rcases hbs with ⟨hinv, hres2, _, _, _⟩
        have hfinal_len1 : (((List.range L).take p).foldl (redStepNode (List.range L) (List.range q) q p reps L)
            (((List.range L).take (Vb b).length).map (fun idx => ((Vb b).getD idx [], [(idx, [], [], [])])), d')).1.length = 1 := by
          rw [hinv.2.1, remBatchProd_self]
        have hfinal_mem : (((List.range L).take p).foldl (redStepNode (List.range L) (List.range q) q p reps L)
            (((List.range L).take (Vb b).length).map (fun idx => ((Vb b).getD idx [], [(idx, [], [], [])])), d')).1.getD 0 ([], []) ∈
            (((List.range L).take p).foldl (redStepNode (List.range L) (List.range q) q p reps L)
              (((List.range L).take (Vb b).length).map (fun idx => ((Vb b).getD idx [], [(idx, [], [], [])])), d')).1 := by
          rw [List.getD_eq_getElem _ ([], []) (by omega)]
          exact List.getElem_mem _
        rw [hres2] at hlf
        have hlf_wf := (hinv.2.2.1 _ hfinal_mem).2.2 lf hlf
        have hlf_lt : lf.1 < batchSzNat q d' := by rw [← hVb_len b hb]; exact hlf_wf.1
        have hc1 : 1 ≤ gamma.getD b 0 := Nat.pos_of_ne_zero hc0
        have hc2 : gamma.getD b 0 < q := by
          rw [List.getD_eq_getElem gamma 0 (by rw [hglen]; exact hb)]
          exact hglt _ (List.getElem_mem _)
        have hcs := classify_spec hq hc1 hc2
        have hval := leafCoeffCU_values (p := p) hq reps (classify q (gamma.getD b 0)).1
          (mulq q (gamma.getD b 0) (classify q (gamma.getD b 0)).2)
          (classify q (gamma.getD b 0)).2 hcs.2.1 lf hlf_wf.2.2.2.2.2.1
        refine ⟨by omega, by rw [Nat.succ_mul]; omega, hval⟩
    have hpiece_nd : ∀ b ∈ List.range (d' + 1),
        ((let c := gamma.getD b 0
          if c == 0 then []
          else
            let cb := classify q c
            let cPos := mulq q c cb.2
            ((batches.getD b ([], [])).2).map (fun lf =>
              (b * batchSzNat q d' + lf.1, leafCoeffCU q p reps cb.1 cPos cb.2 lf))).map Prod.fst).Nodup := by
      intro b hb
      rw [List.mem_range] at hb
      dsimp only
      by_cases hc0 : gamma.getD b 0 = 0
      · rw [if_pos (by simp only [beq_iff_eq]; exact hc0)]
        simp
      · rw [if_neg (by simp only [beq_iff_eq]; exact hc0), List.map_map]
        have hbs := buildReducible_spec hq hd' hqL hbatchL (Vb b) (hVb_len b hb) (hVb_spec b hb)
        rcases hbs with ⟨hinv, hres2, _, _, _⟩
        have hfinal_len1 : (((List.range L).take p).foldl (redStepNode (List.range L) (List.range q) q p reps L)
            (((List.range L).take (Vb b).length).map (fun idx => ((Vb b).getD idx [], [(idx, [], [], [])])), d')).1.length = 1 := by
          rw [hinv.2.1, remBatchProd_self]
        have hnd_node : (((((List.range L).take p).foldl (redStepNode (List.range L) (List.range q) q p reps L)
            (((List.range L).take (Vb b).length).map (fun idx => ((Vb b).getD idx [], [(idx, [], [], [])])), d')).1.getD 0 ([], [])).2.map
            Prod.fst).Nodup := by
          have hnd_all := hinv.2.2.2.1
          have hsub : ((((List.range L).take p).foldl (redStepNode (List.range L) (List.range q) q p reps L)
              (((List.range L).take (Vb b).length).map (fun idx => ((Vb b).getD idx [], [(idx, [], [], [])])), d')).1.getD 0 ([], [])).2 =
              ((((List.range L).take p).foldl (redStepNode (List.range L) (List.range q) q p reps L)
                (((List.range L).take (Vb b).length).map (fun idx => ((Vb b).getD idx [], [(idx, [], [], [])])), d')).1.flatMap Prod.snd) := by
            obtain ⟨nd0, hlen1⟩ : ∃ nd0, (((List.range L).take p).foldl (redStepNode (List.range L) (List.range q) q p reps L)
                (((List.range L).take (Vb b).length).map (fun idx => ((Vb b).getD idx [], [(idx, [], [], [])])), d')).1 = [nd0] :=
              List.length_eq_one_iff.1 hfinal_len1
            rw [hlen1]
            simp
          rw [hsub]
          exact hnd_all
        rw [hbatches_getD b hb, hres2]
        have hcomp : (Prod.fst ∘ fun lf : Leaf => (b * batchSzNat q d' + lf.1,
            leafCoeffCU q p reps (classify q (gamma.getD b 0)).1
              (mulq q (gamma.getD b 0) (classify q (gamma.getD b 0)).2)
              (classify q (gamma.getD b 0)).2 lf)) =
            (fun x => b * batchSzNat q d' + x) ∘ Prod.fst := rfl
        rw [hcomp, ← List.map_map]
        exact hnd_node.map (fun x y hxy => Nat.add_left_cancel hxy)
    have hnd_all : (allLeaves.map Prod.fst).Nodup := by
      dsimp only [allLeaves]
      rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun b hb => hpiece_nd b hb, List.nodup_range.imp_of_mem fun {b₁ b₂} hb₁ hb₂ hne x hx₁ hx₂ => ?_⟩
      rw [List.mem_range] at hb₁ hb₂
      obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.1 hx₁
      obtain ⟨p₂, hp₂, hp₂eq⟩ := List.mem_map.1 hx₂
      have hbd₁ := hpiece_bd b₁ hb₁ p₁ hp₁
      have hbd₂ := hpiece_bd b₂ hb₂ p₂ hp₂
      rw [hp₂eq] at hbd₂
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : (b₁ + 1) * batchSzNat q d' ≤ b₂ * batchSzNat q d' := Nat.mul_le_mul_right _ hlt
        omega
      · have : (b₂ + 1) * batchSzNat q d' ≤ b₁ * batchSzNat q d' := Nat.mul_le_mul_right _ hlt
        omega
    have hall_lt : ∀ pr ∈ allLeaves, pr.1 < mBlkNat q d' := by
      intro pr hpr
      obtain ⟨b, hb, hmem⟩ := List.mem_flatMap.1 hpr
      rw [List.mem_range] at hb
      have hbd := hpiece_bd b hb pr hmem
      calc pr.1 < (b + 1) * batchSzNat q d' := hbd.2.1
        _ ≤ (d' + 1) * batchSzNat q d' := Nat.mul_le_mul_right _ hb
        _ = mBlkNat q d' := (mBlkNat_eq q d').symm
    have hall_vals : ∀ pr ∈ allLeaves, pr.2 = 0 ∨ pr.2 = 1 ∨ pr.2 = q - 1 := by
      intro pr hpr
      obtain ⟨b, hb, hmem⟩ := List.mem_flatMap.1 hpr
      rw [List.mem_range] at hb
      exact (hpiece_bd b hb pr hmem).2.2
    set P := (allLeaves.filter (fun pr => pr.2 == 1)).map Prod.fst
    set N := (allLeaves.filter (fun pr => pr.2 == negq q 1)).map Prod.fst
    have hPnd : P.Nodup := hnd_all.sublist ((List.filter_sublist).map Prod.fst)
    have hNnd : N.Nodup := hnd_all.sublist ((List.filter_sublist).map Prod.fst)
    have hDisj : List.Disjoint P N := by
      intro x hxP hxN
      obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.1 hxP
      obtain ⟨p₂, hp₂, hp₂eq⟩ := List.mem_map.1 hxN
      rw [List.mem_filter, beq_iff_eq] at hp₁ hp₂
      have heq := eq_of_mem_of_nodup_map_fst allLeaves hnd_all hp₁.1 hp₂.1 hp₂eq.symm
      have hv : p₁.2 = p₂.2 := congrArg Prod.snd heq
      rw [hp₁.2, hp₂.2, hnegq1] at hv
      omega
    have hPbd : ∀ i ∈ P, i < mBlkNat q d' := by
      intro i hi
      obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hi
      rw [List.mem_filter] at hpr
      exact hall_lt pr hpr.1
    have hNbd : ∀ i ∈ N, i < mBlkNat q d' := by
      intro i hi
      obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hi
      rw [List.mem_filter] at hpr
      exact hall_lt pr hpr.1
    have hne : P ≠ [] ∨ N ≠ [] := by
      have hb0_pos : 1 ≤ gamma.getD b₀ 0 := by rw [hb0_eq]
      have hb0_ltq : gamma.getD b₀ 0 < q := by rw [hb0_eq]; omega
      obtain ⟨lf, hlf, hval⟩ :=
        leafCoeffCU_nonzero_of_c hq hd' hqL hbatchL (Vb b₀) (hVb_len b₀ hb0_lt) (hVb_spec b₀ hb0_lt)
          hb0_pos hb0_ltq
      have hmem_all : (b₀ * batchSzNat q d' + lf.1,
          leafCoeffCU q p reps (classify q (gamma.getD b₀ 0)).1
            (mulq q (gamma.getD b₀ 0) (classify q (gamma.getD b₀ 0)).2)
            (classify q (gamma.getD b₀ 0)).2 lf) ∈ allLeaves := by
        refine List.mem_flatMap.2 ⟨b₀, List.mem_range.2 hb0_lt, ?_⟩
        rw [if_neg (by simp only [beq_iff_eq]; rw [hb0_eq]; omega)]
        exact List.mem_map.2 ⟨lf, by rw [hbatches_getD b₀ hb0_lt]; exact hlf, rfl⟩
      rcases hval with h1 | hq1
      · left
        apply List.ne_nil_of_mem (a := b₀ * batchSzNat q d' + lf.1)
        exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hmem_all, by simp only [beq_iff_eq]; exact h1⟩, rfl⟩
      · right
        apply List.ne_nil_of_mem (a := b₀ * batchSzNat q d' + lf.1)
        exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hmem_all, by rw [hnegq1]; simp only [beq_iff_eq]; exact hq1⟩, rfl⟩
    have hsum : ∀ j : Fin d',
        (∑ i ∈ P.toFinset, (if hi : i < mBlkNat q d' then v ⟨i, hi⟩ j else 0)) -
        (∑ i ∈ N.toFinset, (if hi : i < mBlkNat q d' then v ⟨i, hi⟩ j else 0)) = 0 := by
      intro j
      have hSP := finset_sum_filter_map_fst allLeaves hnd_all hall_lt (fun i => v i j) 1
      have hSN := finset_sum_filter_map_fst allLeaves hnd_all hall_lt (fun i => v i j) (q - 1)
      have hN_eq : N = (allLeaves.filter (fun pr => pr.2 == q - 1)).map Prod.fst := by
        simp [N, hnegq1]
      rw [← hN_eq] at hSN
      rw [hSP, hSN, sub_eq_add_neg, list_sum_map_neg, ← list_sum_map_add]
      have hmap_eq : (allLeaves.map (fun pr =>
          (if pr.2 = 1 then if hp : pr.1 < mBlkNat q d' then v ⟨pr.1, hp⟩ j else 0 else 0) +
          -(if pr.2 = q - 1 then if hp : pr.1 < mBlkNat q d' then v ⟨pr.1, hp⟩ j else 0 else 0))).sum =
          (allLeaves.map (fun pr =>
            ((pr.2 : ℕ) : ZMod q) * (if hp : pr.1 < mBlkNat q d' then v ⟨pr.1, hp⟩ j else 0))).sum := by
        congr 1
        refine List.map_congr_left fun pr hpr => ?_
        rcases hall_vals pr hpr with h0 | h1 | hqm1
        · rw [h0, if_neg (by omega), if_neg (by omega)]; simp
        · rw [h1, if_pos rfl, if_neg (by omega)]; simp
        · rw [hqm1, if_neg (by omega), if_pos rfl, Nat.cast_sub (by omega : 1 ≤ q),
            ZMod.natCast_self, zero_sub, Nat.cast_one]
          ring
      rw [hmap_eq]
      dsimp only [allLeaves]
      rw [list_map_flatMap_sum, list_map_range_sum]
      have hbatch_sum : ∀ b ∈ Finset.range (d' + 1),
          ((let c := gamma.getD b 0
            if c == 0 then []
            else
              let cb := classify q c
              let cPos := mulq q c cb.2
              ((batches.getD b ([], [])).2).map (fun lf =>
                (b * batchSzNat q d' + lf.1, leafCoeffCU q p reps cb.1 cPos cb.2 lf))).map
            (fun pr => ((pr.2 : ℕ) : ZMod q) *
              (if hp : pr.1 < mBlkNat q d' then v ⟨pr.1, hp⟩ j else 0))).sum =
          ((gamma.getD b 0 : ℕ) : ZMod q) * toV q (U.getD b []) j.1 := by
        intro b hb
        rw [Finset.mem_range] at hb
        dsimp only
        by_cases hc0 : gamma.getD b 0 = 0
        · rw [if_pos (by simp only [beq_iff_eq]; exact hc0), hc0]; simp
        · rw [if_neg (by simp only [beq_iff_eq]; exact hc0), List.map_map]
          have hc1 : 1 ≤ gamma.getD b 0 := Nat.pos_of_ne_zero hc0
          have hc2 : gamma.getD b 0 < q := by
            rw [List.getD_eq_getElem gamma 0 (by rw [hglen]; exact hb)]
            exact hglt _ (List.getElem_mem _)
          have hcu := coeffCU_spec hq hd' hqL hbatchL (Vb b) (hVb_len b hb) (hVb_spec b hb) hc1 hc2 j.1 j.2
          have hU_b : U.getD b [] = (buildReducible (List.range L) (List.range q) q p d' reps (Vb b)).1 := by
            rw [List.getD_eq_getElem U [] (by rw [hUlen]; exact hb)]
            simp only [U, List.getElem_map, ← List.getD_eq_getElem batches ([], []) (by rw [hbatches_len]; exact hb),
              hbatches_getD b hb]
          rw [hU_b, hcu, hbatches_getD b hb]
          congr 1
          refine List.map_congr_left fun lf hlf => ?_
          dsimp only [Function.comp_apply]
          have hbs := buildReducible_spec hq hd' hqL hbatchL (Vb b) (hVb_len b hb) (hVb_spec b hb)
          rcases hbs with ⟨hinv, hres2, _, _, _⟩
          have hfinal_len1 : (((List.range L).take p).foldl (redStepNode (List.range L) (List.range q) q p reps L)
              (((List.range L).take (Vb b).length).map (fun idx => ((Vb b).getD idx [], [(idx, [], [], [])])), d')).1.length = 1 := by
            rw [hinv.2.1, remBatchProd_self]
          have hfinal_mem : (((List.range L).take p).foldl (redStepNode (List.range L) (List.range q) q p reps L)
              (((List.range L).take (Vb b).length).map (fun idx => ((Vb b).getD idx [], [(idx, [], [], [])])), d')).1.getD 0 ([], []) ∈
              (((List.range L).take p).foldl (redStepNode (List.range L) (List.range q) q p reps L)
                (((List.range L).take (Vb b).length).map (fun idx => ((Vb b).getD idx [], [(idx, [], [], [])])), d')).1 := by
            rw [List.getD_eq_getElem _ ([], []) (by omega)]
            exact List.getElem_mem _
          rw [hres2] at hlf
          have hlf_lt : lf.1 < batchSzNat q d' := by
            rw [← hVb_len b hb]
            exact ((hinv.2.2.1 _ hfinal_mem).2.2 lf hlf).1
          have hidx_m : b * batchSzNat q d' + lf.1 < mBlkNat q d' := by
            rw [mBlkNat_eq]
            have hmul : (b + 1) * batchSzNat q d' ≤ (d' + 1) * batchSzNat q d' :=
              Nat.mul_le_mul_right _ hb
            rw [Nat.succ_mul] at hmul
            omega
          rw [dif_pos hidx_m, hVb_getD b hb lf.1 hlf_lt, hV_toV _ hidx_m j]
      rw [Finset.sum_congr rfl hbatch_sum]
      exact hgsum j.1 j.2
    have hres_eq : signedZeroSum (List.range L) (List.range q) q d' V = (P, N) := by
      unfold signedZeroSum
      rw [if_neg (by simp [hd0]), htake_d, hbatchSz]
    rw [hres_eq]
    exact ⟨hPnd, hNnd, hDisj, hPbd, hNbd, hne, hsum⟩

end SignedZeroSum


end T10Signed




namespace T10Algo

open T10Signed

/-! ## 1. Parsing, Bounded Parameter Helpers, Wrappers, and `evalUniv` -/

def stepP (acc : ℕ × List ℕ) (bit : Bool) : ℕ × List ℕ :=
  if bit then (acc.1 + 1, acc.2) else (0, acc.2 ++ [acc.1])

def parseNums (w : List Bool) : List ℕ := (w.foldl stepP (0, [])).2

def natSize (qRange : List ℕ) (q : ℕ) : ℕ :=
  (qRange.foldl (fun (st : ℕ × ℕ) _ =>
    if (st.2 ≤ q) && (st.1 ≤ q) then (st.1 + 1, min (st.2 * 2) (q + 1)) else st) (0, 1)).1

def mulCap (cap a b : ℕ) : ℕ := min (a * b) cap

def mBlkCap (qRange : List ℕ) (q d' cap : ℕ) : ℕ :=
  let k := (q + 3) / 4
  let p := k - 1
  let prod := ((qRange.take p).foldl (fun (st : ℕ × ℕ) _ =>
    (mulCap cap st.1 (min (mulCap cap st.2 d' + k) cap), mulCap cap st.2 p)) (1, 1)).1
  mulCap cap (d' + 1) prod

def sumModQ (q : ℕ) (xs : List ℕ) : ℕ := xs.foldl (addq q) 0

def extractBasisStepP (qRange nRange : List ℕ) (q n : ℕ) (basIn : List (List ℕ))
    (st : ExtractState) (i : ℕ) : ExtractState :=
  let next := extractBasisStep qRange nRange q n basIn st i
  if okExtract q (min n nRange.length) basIn.length next then next else ([], [])

def extractBasisP (allRange qRange nRange : List ℕ) (q n : ℕ) (basIn : List (List ℕ)) :
    ExtractState :=
  (allRange.take basIn.length).foldl (extractBasisStepP qRange nRange q n basIn) ([], [])

def depBasisStepP (allRange qRange : List ℕ) (q D : ℕ) (V : List (List ℕ))
    (st : DepBasisState) (idx : ℕ) : DepBasisState :=
  let next := depBasisStep allRange qRange q D V st idx
  if okFindBasis q (min D V.length) V.length next then next else ([], [])

def findANontrivDepP (allRange qRange : List ℕ) (q D : ℕ) (V : List (List ℕ)) (reps : List ℕ) : List ℕ :=
  let eRange := allRange.take V.length
  let dRange := allRange.take D
  let kRange := allRange.take reps.length
  let st := eRange.foldl (depBasisStepP allRange qRange q D V) ([], [])
  let E_bas := st.1
  let ext := st.2.take reps.length
  let u := kRange.foldl (fun acc r =>
    vadd q acc (smul q (reps.getD r 0) (V.getD (ext.getD r 0) []))) (vzero dRange)
  let alphaInit := eRange.map (fun j =>
    let pos := ext.findIdx (fun x => x == j)
    if pos < ext.length then reps.getD pos 0 else 0)
  (reduce q E_bas (u, alphaInit)).2

def dpStepP (qRange : List ℕ) (q m : ℕ) (dp : List (Bool × List ℕ)) (jb : ℕ × ℕ) :
    List (Bool × List ℕ) :=
  let next := dpStep qRange q m dp jb
  if okDP (min q qRange.length) m next then next else []

def subsetSumDPP (qRange : List ℕ) (q : ℕ) (betas : List ℕ) : List (Bool × List ℕ) :=
  let dp0 := qRange.map (fun r => (r == 0, []))
  ((List.range betas.length).zip betas).foldl (dpStepP qRange q betas.length) dp0

def redChunkP (allRange qRange : List ℕ) (q p D : ℕ) (reps : List ℕ) (chunk : List Node) : Node :=
  let vecs := chunk.map Prod.fst
  let alpha := findANontrivDepP allRange qRange q D vecs reps
  let cRange := allRange.take chunk.length
  let dRange := allRange.take D
  let pRange := (allRange.take p).map (· + 1)
  let newVec := pRange.flatMap (fun i =>
    let terms := (cRange.filter (fun idx =>
      let a := alpha.getD idx 0
      !(a == 0) && ((classify q a).1 == i))).map (fun idx =>
      let a := alpha.getD idx 0
      let bt := (classify q a).2
      smul q bt (chunk.getD idx ([], [])).1)
    vsum q dRange terms)
  let newLeaves := cRange.flatMap (fun idx =>
    let a := alpha.getD idx 0
    if a == 0 then []
    else
      let cb := classify q a
      (chunk.getD idx ([], [])).2.map (fun lf =>
        (lf.1, cb.1 :: lf.2.1, a :: lf.2.2.1, cb.2 :: lf.2.2.2)))
  (newVec, newLeaves)

def redStepNodeP (allRange qRange : List ℕ) (q p : ℕ) (reps : List ℕ) (L : ℕ)
    (st : List Node × ℕ) (_step : ℕ) : List Node × ℕ :=
  let nodes := st.1
  let D := st.2
  let chunkSz := D + (p + 1)
  let numChunks := if chunkSz == 0 then 0 else nodes.length / chunkSz
  let nextNodes := (allRange.take numChunks).map (fun c =>
    redChunkP allRange qRange q p D reps ((nodes.drop (c * chunkSz)).take chunkSz))
  let nextD := D * p
  let L' := min L allRange.length
  let p' := min p allRange.length
  if okNodes L' q p' nextNodes && (nextD ≤ L') then (nextNodes, nextD) else ([], 0)

def buildReducibleP (allRange qRange : List ℕ) (q p d' : ℕ) (reps : List ℕ)
    (V : List (List ℕ)) : Node :=
  let initNodes : List Node := (allRange.take V.length).map (fun idx => (V.getD idx [], [(idx, [], [], [])]))
  let finalSt := (allRange.take p).foldl (redStepNodeP allRange qRange q p reps allRange.length) (initNodes, d')
  let leaves := (finalSt.1.getD 0 ([], [])).2
  let u := leaves.foldl (fun acc lf =>
    let nxt := vadd q acc (smul q (leafCoeffU q p lf) (V.getD lf.1 []))
    if (nxt.length ≤ allRange.length) && nxt.all (· ≤ q) then nxt else []) (vzero (allRange.take d'))
  (u, leaves)

def signedZeroSumP (allRange qRange : List ℕ) (q d' : ℕ) (V : List (List ℕ)) :
    List ℕ × List ℕ :=
  if d' == 0 then ([0], [])
  else
    let k := (q + 3) / 4
    let p := k - 1
    let reps := aReps qRange q
    let batchSz := V.length / (d' + 1)
    let batches := (allRange.take (d' + 1)).map (fun b =>
      let Vb := (V.drop (b * batchSz)).take batchSz
      buildReducibleP allRange qRange q p d' reps Vb)
    let U := batches.map Prod.fst
    let gamma := findDep allRange qRange q U
    let allLeaves := (allRange.take (d' + 1)).flatMap (fun b =>
      let c := gamma.getD b 0
      if c == 0 then []
      else
        let cb := classify q c
        let cPos := mulq q c cb.2
        ((batches.getD b ([], [])).2).map (fun lf =>
          (b * batchSz + lf.1, leafCoeffCU q p reps cb.1 cPos cb.2 lf)))
    let P := (allLeaves.filter (fun p => p.2 == 1)).map Prod.fst
    let N := (allLeaves.filter (fun p => p.2 == negq q 1)).map Prod.fst
    (P, N)

abbrev FwdRec := ℕ × ℕ × ℕ × List (List ℕ × List ℕ) × List (Bool × List ℕ) × ℕ
abbrev FwdState := ℕ × List ℕ × List FwdRec
abbrev BwdState := List ℕ × List ℕ

def okFwd (L q : ℕ) (st : FwdState) : Bool :=
  (st.1 ≤ L) &&
  (st.2.1.length ≤ L) && st.2.1.all (· ≤ q) &&
  (st.2.2.length ≤ L) &&
  st.2.2.all (fun rec =>
    (rec.1 ≤ L) && (rec.2.1 ≤ L) && (rec.2.2.1 ≤ L) &&
    (rec.2.2.2.1.length ≤ L) &&
    rec.2.2.2.1.all (fun pn =>
      (pn.1.length ≤ L) && pn.1.all (· ≤ L) &&
      (pn.2.length ≤ L) && pn.2.all (· ≤ L)) &&
    (rec.2.2.2.2.1.length ≤ L) &&
    rec.2.2.2.2.1.all (fun e =>
      (e.2.length ≤ L) && e.2.all (· ≤ L)) &&
    (rec.2.2.2.2.2 ≤ q))

def okBwd (L q : ℕ) (st : BwdState) : Bool :=
  (st.1.length ≤ L) && st.1.all (· ≤ L) &&
  (st.2.length ≤ L) && st.2.all (· ≤ q)

def fwdStep (mRange qRange nRange : List ℕ) (q B m_n1 : ℕ) (V' : List (List ℕ))
    (st : FwdState) (j : ℕ) : FwdState :=
  let m := mRange.length
  let next : FwdState :=
    if st.1 == 0 then st
    else
      let d := st.1
      let d' := d - 1
      let mb := mBlkCap qRange q d' (m + 1)
      let sliceV := (V'.drop (j * (B * m_n1))).take (B * mb)
      let bRange := mRange.take B
      let PNs := bRange.map (fun r =>
        let blk := ((sliceV.drop (r * mb)).take mb).map (·.take d')
        signedZeroSumP mRange qRange q d' blk)
      let betas := bRange.map (fun r =>
        let pn := PNs.getD r ([], [])
        let posS := sumModQ q (pn.1.map (fun i => (sliceV.getD (r * mb + i) []).getD d' 0))
        let negS := sumModQ q (pn.2.map (fun i => (sliceV.getD (r * mb + i) []).getD d' 0))
        subq q posS negS)
      let dp := subsetSumDPP qRange q betas
      if (dp.length == q) && dp.all Prod.fst then
        let negVecs := bRange.flatMap (fun r =>
          (PNs.getD r ([], [])).2.map (fun i => sliceV.getD (r * mb + i) []))
        let c_vec := vsum q nRange negVecs
        let target_d' := subq q (st.2.1.getD d' 0) (c_vec.getD d' 0)
        let t_next := (nRange.take d').map (fun x =>
          subq q (st.2.1.getD x 0) (c_vec.getD x 0))
        (d', t_next, (d, j, mb, PNs, dp, target_d') :: st.2.2)
      else st
  if okFwd (m + 1) q next then next else (0, [], [])

def bwdStep (mRange : List ℕ) (q n B m_n1 : ℕ) (V' : List (List ℕ))
    (st : BwdState) (rec : FwdRec) : BwdState :=
  let d := rec.1
  let d' := d - 1
  let j := rec.2.1
  let mb := rec.2.2.1
  let PNs := rec.2.2.2.1
  let dp := rec.2.2.2.2.1
  let target_d' := rec.2.2.2.2.2
  let a_d := subq q target_d' (st.2.getD d' 0)
  let T_a := (dp.getD a_d (false, [])).2
  let bRange := mRange.take B
  let base := 2 * n + j * (B * m_n1)
  let R_a := bRange.flatMap (fun r =>
    let pn := PNs.getD r ([], [])
    let sub := if T_a.any (· == r) then pn.1 else pn.2
    sub.map (fun i => base + r * mb + i))
  let sum_R := vsum q (mRange.take n) (R_a.map (fun idx => V'.getD (idx - 2 * n) []))
  let next : BwdState := (st.1 ++ R_a, vadd q st.2 sum_R)
  if okBwd (mRange.length + 1) q next then next else ([], [])

def runQ5 (mRange qRange nRange : List ℕ) (q n B T m_n1 pos0 : ℕ)
    (H : List (List ℕ)) : List ℕ :=
  let basRes := extractBasisP mRange qRange nRange q n (H.take (2 * n))
  if !(basRes.2.length == n) then []
  else
    let V' := (H.drop (2 * n)).map (applyInvBasis nRange q basRes.1)
    let initFwd : FwdState := (nRange.length, vzero nRange, [])
    let finalFwd := (mRange.take T).foldl (fwdStep mRange qRange nRange q B m_n1 V') initFwd
    if !(finalFwd.1 == 0) then []
    else
      let initBwd : BwdState := ([pos0], V'.getD (pos0 - 2 * n) [])
      (finalFwd.2.2.foldl (bwdStep mRange q n B m_n1 V') initBwd).1

def evalUniv (raw : List Bool) : List Bool :=
  let L := raw.length
  let allRange := List.range L
  let nums := parseNums raw
  if nums.getD 0 0 == 0 then
    let m := nums.getD 1 0
    (allRange.take m).map (fun _ => false)
  else
    let q := nums.getD 0 0
    let n := nums.getD 1 0
    let m := nums.getD 2 0
    let ent := nums.drop 3
    let qRange := allRange.take q
    let nRange := allRange.take n
    let mRange := allRange.take m
    let H := mRange.map (fun i => (ent.drop (i * n)).take n)
    let baseValid :=
      (3 ≤ q) && (1 ≤ n) && (q < L) && (n < L) && (m < L) &&
      (H.length == m) && H.all (fun r => (r.length == n) && r.all (· < q))
    if !baseValid then
      mRange.map (fun _ => false)
    else if q == 3 then
      if (n + 1) * (n + 1) ≤ m then
        let sel := solveQ3 mRange qRange nRange n H
        mRange.map (fun i => sel.any (· == i))
      else
        mRange.map (fun _ => false)
    else
      let B := 2 * natSize qRange q + 2
      let T := 4 * n + 2
      let m_n1 := mBlkCap qRange q (n - 1) (m + 1)
      let pos0 := 2 * n + T * (B * m_n1)
      if (5 ≤ q) && (B < L) && (pos0 + 1 ≤ m) then
        let sel := runQ5 mRange qRange nRange q n B T m_n1 pos0 H
        mRange.map (fun i => sel.any (· == i))
      else
        mRange.map (fun _ => false)

/-! ## 2. Poly Automation, Size Bounds, and `Poly evalUniv` -/

section PolySection

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic Polynomial

section FoldAndArith
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]

omit [Coding α] [Coding β] [Coding γ] in
theorem foldl_env (f : α → β → γ → β) (x : α) (l : List γ) (b : β) :
    l.foldl (fun (p : α × β) a => (p.1, f p.1 p.2 a)) (x, b) = (x, l.foldl (f x) b) := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => exact ih _

theorem fold_size (f : α → β → γ → β) (G : Polynomial ℕ)
    (hG : ∀ x b a, (enc (f x b a)).length ≤ (enc b).length + G.eval ((enc x).length + (enc a).length))
    (x : α) (M : ℕ) (pre : List γ) (hpre : ∀ a ∈ pre, (enc a).length ≤ M) (acc : β) :
    (enc (pre.foldl (f x) acc)).length ≤ (enc acc).length + pre.length * G.eval ((enc x).length + M) := by
  induction pre generalizing acc with
  | nil => simp
  | cons a pre ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (fun a' ha' => hpre a' (List.mem_cons_of_mem _ ha')) (f x acc a)
    have h2 := hG x acc a
    have h3 := polynomial_eval_mono G (show (enc x).length + (enc a).length ≤ (enc x).length + M by
      have := hpre a (List.mem_cons_self); omega)
    nlinarith

theorem Poly.list_foldl [Inhabited γ] {f : α → β → γ → β} {as : α → List γ} {b0 : α → β}
    (hf : Poly (fun y : (α × β) × γ => f y.1.1 y.1.2 y.2)) (has : Poly as) (hb0 : Poly b0)
    (G : Polynomial ℕ)
    (hG : ∀ x b a, (enc (f x b a)).length ≤ (enc b).length + G.eval ((enc x).length + (enc a).length)) :
    Poly (fun x => (as x).foldl (f x) (b0 x)) := by
  have hop : Poly (fun y : (α × β) × γ => (y.1.1, f y.1.1 y.1.2 y.2)) :=
    Poly.pair (Poly.comp Poly.fst Poly.fst) hf
  let P : PolyProgram (encodePair (encodePair enc enc) enc) (encodePair enc enc)
      (fun y : (α × β) × γ => (y.1.1, f y.1.1 y.1.2 y.2)) := hop.program
  let FP := PolyProgram.listFold (ea := (enc : γ → List Bool))
    (eb := encodePair (enc : α → List Bool) (enc : β → List Bool))
    P default (X + X * G) (by
      intro as' b' pre suf hsplit
      obtain ⟨x, acc⟩ := b'
      rw [foldl_env]
      have hpre : ∀ a ∈ pre, (enc a).length ≤ (encodeList enc as').length := by
        intro a ha
        exact EncodedList.member_length _ as' a (by rw [hsplit]; exact List.mem_append_left _ ha)
      have hs := fold_size f G hG x _ pre hpre acc
      have hlen : pre.length ≤ (encodeList enc as').length := by
        have h1 := EncodedList.length_le (enc : γ → List Bool) as'
        have h2 : pre.length ≤ as'.length := by rw [hsplit, List.length_append]; omega
        omega
      simp only [encodePair_length, eval_add, eval_X, eval_mul]
      set L := 2 * (encodeList enc as').length + 1 + (2 * (enc x).length + 1 + (enc acc).length)
      have hG' := polynomial_eval_mono G (show (enc x).length + (encodeList enc as').length ≤ L by omega)
      have hm : pre.length * G.eval ((enc x).length + (encodeList enc as').length) ≤ L * G.eval L :=
        Nat.mul_le_mul (by omega) hG'
      change 2 * (enc x).length + 1 + (enc (pre.foldl (f x) acc)).length ≤ L + L * G.eval L
      omega)
  have hFP : Poly (fun z : List γ × (α × β) =>
      z.1.foldl (fun b a => (fun y : (α × β) × γ => (y.1.1, f y.1.1 y.1.2 y.2)) (b, a)) z.2) := ⟨FP⟩
  have hin : Poly (fun x => (as x, (x, b0 x))) := by fun_prop
  have h := Poly.comp Poly.snd (Poly.comp hFP hin)
  simp only [foldl_env] at h
  exact h

theorem fold_size_max (f : α → β → γ → β) (G : Polynomial ℕ)
    (hG : ∀ x b a, (enc (f x b a)).length ≤ max (enc b).length (G.eval ((enc x).length + (enc a).length)))
    (x : α) (M : ℕ) (pre : List γ) (hpre : ∀ a ∈ pre, (enc a).length ≤ M) (acc : β) :
    (enc (pre.foldl (f x) acc)).length ≤ max (enc acc).length (G.eval ((enc x).length + M)) := by
  induction pre generalizing acc with
  | nil => simp
  | cons a pre ih =>
    simp only [List.foldl_cons]
    have h1 := ih (fun a' ha' => hpre a' (List.mem_cons_of_mem _ ha')) (f x acc a)
    have h2 := hG x acc a
    have h3 := polynomial_eval_mono G (show (enc x).length + (enc a).length ≤ (enc x).length + M by
      have := hpre a (List.mem_cons_self); omega)
    omega

theorem Poly.list_foldl_max [Inhabited γ] {f : α → β → γ → β} {as : α → List γ} {b0 : α → β}
    (hf : Poly (fun y : (α × β) × γ => f y.1.1 y.1.2 y.2)) (has : Poly as) (hb0 : Poly b0)
    (G : Polynomial ℕ)
    (hG : ∀ x b a, (enc (f x b a)).length ≤ max (enc b).length (G.eval ((enc x).length + (enc a).length))) :
    Poly (fun x => (as x).foldl (f x) (b0 x)) := by
  have hop : Poly (fun y : (α × β) × γ => (y.1.1, f y.1.1 y.1.2 y.2)) :=
    Poly.pair (Poly.comp Poly.fst Poly.fst) hf
  let P : PolyProgram (encodePair (encodePair enc enc) enc) (encodePair enc enc)
      (fun y : (α × β) × γ => (y.1.1, f y.1.1 y.1.2 y.2)) := hop.program
  let FP := PolyProgram.listFold (ea := (enc : γ → List Bool))
    (eb := encodePair (enc : α → List Bool) (enc : β → List Bool))
    P default (X + G) (by
      intro as' b' pre suf hsplit
      obtain ⟨x, acc⟩ := b'
      rw [foldl_env]
      have hpre : ∀ a ∈ pre, (enc a).length ≤ (encodeList enc as').length := by
        intro a ha
        exact EncodedList.member_length _ as' a (by rw [hsplit]; exact List.mem_append_left _ ha)
      have hs := fold_size_max f G hG x _ pre hpre acc
      simp only [encodePair_length, eval_add, eval_X]
      set L := 2 * (encodeList enc as').length + 1 + (2 * (enc x).length + 1 + (enc acc).length)
      have hG' := polynomial_eval_mono G (show (enc x).length + (encodeList enc as').length ≤ L by omega)
      change 2 * (enc x).length + 1 + (enc (pre.foldl (f x) acc)).length ≤ L + G.eval L
      omega)
  have hFP : Poly (fun z : List γ × (α × β) =>
      z.1.foldl (fun b a => (fun y : (α × β) × γ => (y.1.1, f y.1.1 y.1.2 y.2)) (b, a)) z.2) := ⟨FP⟩
  have hin : Poly (fun x => (as x, (x, b0 x))) := by fun_prop
  have h := Poly.comp Poly.snd (Poly.comp hFP hin)
  simp only [foldl_env] at h
  exact h

end FoldAndArith

section Arith
variable {α β : Type} [Coding α] [Coding β]

@[fun_prop] theorem Poly.nat_mod : Poly (fun x : ℕ × ℕ => x.1 % x.2) := ⟨PolyProgram.natMod⟩
@[fun_prop] theorem Poly.nat_div : Poly (fun x : ℕ × ℕ => x.1 / x.2) := ⟨PolyProgram.natDiv⟩
@[fun_prop] theorem Poly.nat_mod_comp {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x % g x) := Poly.comp Poly.nat_mod (Poly.pair hf hg)
@[fun_prop] theorem Poly.nat_div_comp {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x / g x) := Poly.comp Poly.nat_div (Poly.pair hf hg)
@[fun_prop] theorem Poly.nat_add_comp {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x + g x) := Poly.comp Poly.nat_add (Poly.pair hf hg)
@[fun_prop] theorem Poly.nat_mul_comp {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x * g x) := Poly.comp Poly.nat_mul (Poly.pair hf hg)
@[fun_prop] theorem Poly.nat_sub_comp {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x - g x) := Poly.comp Poly.nat_sub (Poly.pair hf hg)
@[fun_prop] theorem Poly.bool_and_comp {f g : α → Bool} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x && g x) := Poly.comp Poly.bool_and (Poly.pair hf hg)
@[fun_prop] theorem Poly.bool_or_comp {f g : α → Bool} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x || g x) := Poly.comp Poly.bool_or (Poly.pair hf hg)
@[fun_prop] theorem Poly.bool_not_comp {f : α → Bool} (hf : Poly f) :
    Poly (fun x => !f x) := Poly.comp Poly.bool_not hf
@[fun_prop] theorem Poly.nat_beq_comp {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x == g x) := by
  have h := Poly.nat_eq_comp hf hg
  have he : (fun x => decide (f x = g x)) = (fun x => f x == g x) := by
    funext x; cases h : (f x == g x) <;> simp_all
  rwa [he] at h
@[fun_prop] theorem Poly.nat_bne_comp {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x != g x) := by
  have he : (fun x => f x != g x) = (fun x => !(f x == g x)) := by funext x; rfl
  rw [he]; fun_prop

theorem list_all_eq_findIdx {γ : Type} (l : List γ) (p : γ → Bool) :
    l.all p = (l.findIdx (fun b => !p b) == l.length) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.all_cons, List.findIdx_cons, List.length_cons]
    cases h : p a <;> simp [ih]

@[fun_prop] theorem Poly.list_all [Inhabited β] {p : α → β → Bool} {as : α → List β}
    (hp : Poly (fun x : α × β => p x.1 x.2)) (ha : Poly as) : Poly (fun x => (as x).all (p x)) := by
  have h : Poly (fun x => ((as x).findIdx (fun b => !p x b) == (as x).length)) := by fun_prop
  simpa only [← list_all_eq_findIdx] using h

theorem list_any_eq_all {γ : Type} (l : List γ) (p : γ → Bool) :
    l.any p = !(l.all (fun b => !p b)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.any_cons, List.all_cons, Bool.not_and, Bool.not_not, ih]

@[fun_prop] theorem Poly.list_any [Inhabited β] {p : α → β → Bool} {as : α → List β}
    (hp : Poly (fun x : α × β => p x.1 x.2)) (ha : Poly as) : Poly (fun x => (as x).any (p x)) := by
  have h : Poly (fun x => !((as x).all (fun b => !p x b))) := by fun_prop
  simpa only [← list_any_eq_all] using h

@[fun_prop] theorem Poly.list_take [Inhabited β] : Poly (fun x : List β × ℕ => x.1.take x.2) :=
  ⟨PolyProgram.listTake enc default⟩
@[fun_prop] theorem Poly.list_drop [Inhabited β] : Poly (fun x : List β × ℕ => x.1.drop x.2) :=
  ⟨PolyProgram.listDrop enc default⟩
@[fun_prop] theorem Poly.list_take_comp [Inhabited β] {l : α → List β} {k : α → ℕ} (hl : Poly l) (hk : Poly k) :
    Poly (fun x => (l x).take (k x)) := Poly.comp Poly.list_take (Poly.pair hl hk)
@[fun_prop] theorem Poly.list_drop_comp [Inhabited β] {l : α → List β} {k : α → ℕ} (hl : Poly l) (hk : Poly k) :
    Poly (fun x => (l x).drop (k x)) := Poly.comp Poly.list_drop (Poly.pair hl hk)
@[fun_prop] theorem Poly.list_append_comp [Inhabited β] {l l' : α → List β} (hl : Poly l) (hl' : Poly l') :
    Poly (fun x => l x ++ l' x) := Poly.comp Poly.list_append (Poly.pair hl hl')
@[fun_prop] theorem Poly.list_length_comp [Inhabited β] {l : α → List β} (hl : Poly l) :
    Poly (fun x => (l x).length) := Poly.comp Poly.list_length hl
@[fun_prop] theorem Poly.list_indices_comp [Inhabited β] {l : α → List β} (hl : Poly l) :
    Poly (fun x => List.range (l x).length) :=
  Poly.comp (f := fun xs : List β => List.range xs.length) Poly.list_indices hl
@[fun_prop] theorem Poly.list_zip_comp [Inhabited β] {γ : Type} [Coding γ] [Inhabited γ]
    {l : α → List β} {l' : α → List γ} (hl : Poly l) (hl' : Poly l') :
    Poly (fun x => (l x).zip (l' x)) := Poly.comp Poly.list_zip (Poly.pair hl hl')
@[fun_prop] theorem Poly.list_cons_comp {a : α → β} {l : α → List β} (ha : Poly a) (hl : Poly l) :
    Poly (fun x => a x :: l x) := Poly.comp Poly.list_cons (Poly.pair ha hl)

@[fun_prop] theorem Poly.list_isEmpty_comp [Inhabited β] {l : α → List β} (hl : Poly l) :
    Poly (fun x => (l x).isEmpty) := Poly.comp Poly.list_empty hl

theorem getD_var {γ : Type} [Inhabited γ] (l : List γ) (i : ℕ) (d : γ) :
    l.getD i d = if i < l.length then l[i]?.getD default else d := by
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ h, ← List.getD_eq_getElem?_getD, List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ (by omega)]

@[fun_prop] theorem Poly.list_getD_var [Inhabited β] {l : α → List β} {i : α → ℕ} {d : α → β}
    (hl : Poly l) (hi : Poly i) (hd : Poly d) : Poly (fun x => (l x).getD (i x) (d x)) := by
  simp only [getD_var (l _) (i _) (d _)]
  fun_prop

@[fun_prop] theorem Poly.nat_min_comp {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => min (f x) (g x)) := by
  have : (fun x => min (f x) (g x)) = (fun x => if f x ≤ g x then f x else g x) := by
    funext x; split_ifs with h <;> omega
  rw [this]; fun_prop

theorem list_sum_eq_foldl (l : List ℕ) : l.sum = l.foldl (· + ·) 0 := by
  have h : ∀ init, init + l.sum = l.foldl (· + ·) init := by
    induction l with
    | nil => intro init; simp
    | cons a l ih => intro init; rw [List.sum_cons, List.foldl_cons, ← add_assoc, ih]
  simpa using h 0

theorem list_flatten_eq_foldl {γ : Type} (l : List (List γ)) :
    l.flatten = l.foldl (· ++ ·) [] := by
  have h : ∀ init : List γ, init ++ l.flatten = l.foldl (· ++ ·) init := by
    induction l with
    | nil => intro init; simp
    | cons a l ih => intro init; rw [List.flatten_cons, List.foldl_cons, ← List.append_assoc]; exact ih (init ++ a)
  simpa using h []

theorem list_flatMap_eq {γ δ : Type} (l : List γ) (f : γ → List δ) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.flatten_cons, ih]

end Arith

section Size

theorem enc_nat (a : ℕ) : (enc a).length = a.size := Nat.size_eq_bits_len a
theorem enc_bool (b : Bool) : (enc b).length = 1 := by cases b <;> rfl
theorem size_le_self (a : ℕ) : a.size ≤ a := Nat.size_le.2 Nat.lt_two_pow_self

theorem size_add (a b : ℕ) : (a + b).size ≤ a.size + b.size + 1 := by
  apply Nat.size_le.2
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h1 : 2 ^ a.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ b.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]; omega

theorem enc_list_nat_le (l : List ℕ) (S : ℕ) (h : ∀ a ∈ l, a.size ≤ S) :
    (enc l).length ≤ l.length * (2 * S + 1) :=
  EncodedList.length_bound _ l S (fun a ha => by rw [enc_nat]; exact h a ha)

theorem length_le_enc {β : Type} [Coding β] (l : List β) : l.length ≤ (enc l).length :=
  EncodedList.length_le _ l

theorem enc_pair {α β : Type} [Coding α] [Coding β] (x : α × β) :
    (enc x).length = 2 * (enc x.1).length + 1 + (enc x.2).length := encodePair_length _ _ _

theorem enc_list_append {β : Type} [Coding β] (l l' : List β) :
    (enc (l ++ l')).length = (enc l).length + (enc l').length := by
  change (encodeList enc (l ++ l')).length = _
  rw [EncodedList.append, List.length_append]; rfl

theorem enc_list_cons {β : Type} [Coding β] (a : β) (l : List β) :
    (enc (a :: l)).length = 2 * (enc a).length + 1 + (enc l).length := EncodedList.cons_length _ _ _

theorem enc_list_sum_eq {β : Type} [Coding β] (l : List β) :
    (enc l).length = 2 * (l.map (fun x => (enc x).length)).sum + l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [enc_list_cons, ih, List.map_cons, List.sum_cons, List.length_cons]
    ring

theorem enc_list_map_le {β : Type} [Coding β] (l : List β) (B : ℕ)
    (hB : ∀ x ∈ l, (enc x).length ≤ B) :
    (enc l).length ≤ l.length * (2 * B + 1) := by
  have hs : (l.map (fun x => (enc x).length)).sum ≤ l.length * B := by
    have : ∀ m ∈ l.map (fun x => (enc x).length), m ≤ B := by
      intro m hm; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm; exact hB x hx
    calc (l.map (fun x => (enc x).length)).sum
        ≤ (l.map (fun x => (enc x).length)).length * B := List.sum_le_card_nsmul _ _ this
      _ = l.length * B := by simp
  calc (enc l).length
      = 2 * (l.map (fun x => (enc x).length)).sum + l.length := enc_list_sum_eq l
    _ ≤ 2 * (l.length * B) + l.length := by omega
    _ = l.length * (2 * B + 1) := by ring

theorem enc_mem_le {β : Type} [Coding β] (l : List β) (a : β) (h : a ∈ l) :
    (enc a).length ≤ (enc l).length := EncodedList.member_length _ l a h

theorem enc_list_nat_bound (l : List ℕ) (M : ℕ) (hl : l.length ≤ M) (ha : ∀ a ∈ l, a ≤ M) :
    (enc l).length ≤ M * (2 * M + 1) := by
  have h1 := enc_list_nat_le l M (fun a h => (size_le_self a).trans (ha a h))
  exact h1.trans (Nat.mul_le_mul_right _ hl)

theorem enc_list_nat_bound_q (l : List ℕ) (M q : ℕ) (hl : l.length ≤ M) (ha : ∀ a ∈ l, a ≤ q) :
    (enc l).length ≤ M * (2 * q.size + 1) := by
  have h1 := enc_list_nat_le l q.size (fun a h => Nat.size_le_size (ha a h))
  exact h1.trans (Nat.mul_le_mul_right _ hl)

end Size

section PolyLemmas
variable {α : Type} [Coding α]

@[fun_prop] theorem Poly.list_sum_comp {l : α → List ℕ} (hl : Poly l) :
    Poly (fun x => (l x).sum) := by
  simp_rw [list_sum_eq_foldl]
  refine Poly.list_foldl (f := fun (_ : α) acc a => acc + a) (as := l) (b0 := fun _ => 0)
    (by fun_prop) hl (by fun_prop) (X + 1) (fun _ b a => ?_)
  have := size_add b a
  rw [enc_nat, enc_nat, enc_nat, eval_add, eval_X, eval_one]
  omega

@[fun_prop] theorem Poly.list_flatten_comp {β : Type} [Coding β] [Inhabited β]
    {l : α → List (List β)} (hl : Poly l) : Poly (fun x => (l x).flatten) := by
  simp_rw [list_flatten_eq_foldl]
  refine Poly.list_foldl (f := fun (_ : α) acc a => acc ++ a) (as := l) (b0 := fun _ => [])
    (by fun_prop) hl (by fun_prop) X (fun _ b a => ?_)
  rw [enc_list_append, eval_X]
  omega

@[fun_prop] theorem Poly.list_flatMap_comp {β γ : Type} [Coding β] [Inhabited β]
    [Coding γ] [Inhabited γ] {l : α → List β} {f : α → β → List γ}
    (hl : Poly l) (hf : Poly (fun p : α × β => f p.1 p.2)) :
    Poly (fun x => (l x).flatMap (f x)) := by
  simp_rw [list_flatMap_eq]
  fun_prop

@[fun_prop] theorem Poly.parseNums_p : Poly parseNums := by
  unfold parseNums
  refine Poly.comp Poly.snd ?_
  refine Poly.list_foldl (f := fun (_ : List Bool) (acc : ℕ × List ℕ) (bit : Bool) => stepP acc bit)
    (as := fun w => w) (b0 := fun _ => (0, [])) (by unfold stepP; fun_prop) (by fun_prop) (by fun_prop)
    (Polynomial.C 5) (fun w acc bit => ?_)
  unfold stepP
  split_ifs
  · simp only [enc_pair, enc_nat, eval_C]
    have := size_add acc.1 1
    have : (1 : ℕ).size = 1 := rfl
    omega
  · simp only [enc_pair, enc_nat, enc_list_append, enc_list_cons, eval_C, Nat.size_zero]
    have : (enc ([] : List ℕ)).length = 0 := rfl
    omega

@[fun_prop] theorem Poly.mulCap_comp {c f g : α → ℕ} (hc : Poly c) (hf : Poly f) (hg : Poly g) :
    Poly (fun x => mulCap (c x) (f x) (g x)) := by unfold mulCap; fun_prop

@[fun_prop] theorem Poly.addq_comp {q f g : α → ℕ} (hq : Poly q) (hf : Poly f) (hg : Poly g) :
    Poly (fun x => addq (q x) (f x) (g x)) := by unfold addq; fun_prop

@[fun_prop] theorem Poly.mulq_comp {q f g : α → ℕ} (hq : Poly q) (hf : Poly f) (hg : Poly g) :
    Poly (fun x => mulq (q x) (f x) (g x)) := by unfold mulq; fun_prop

@[fun_prop] theorem Poly.negq_comp {q f : α → ℕ} (hq : Poly q) (hf : Poly f) :
    Poly (fun x => negq (q x) (f x)) := by unfold negq; fun_prop

@[fun_prop] theorem Poly.subq_comp {q f g : α → ℕ} (hq : Poly q) (hf : Poly f) (hg : Poly g) :
    Poly (fun x => subq (q x) (f x) (g x)) := by unfold subq; fun_prop

@[fun_prop] theorem Poly.invq_comp {qR : α → List ℕ} {q f : α → ℕ} (hqR : Poly qR) (hq : Poly q) (hf : Poly f) :
    Poly (fun x => invq (qR x) (q x) (f x)) := by unfold invq; fun_prop

@[fun_prop] theorem Poly.axpy_comp {q c : α → ℕ} {x y : α → List ℕ} (hq : Poly q) (hc : Poly c)
    (hx : Poly x) (hy : Poly y) : Poly (fun a => axpy (q a) (c a) (x a) (y a)) := by
  unfold axpy; fun_prop

@[fun_prop] theorem Poly.smul_comp {q c : α → ℕ} {x : α → List ℕ} (hq : Poly q) (hc : Poly c) (hx : Poly x) :
    Poly (fun a => smul (q a) (c a) (x a)) := by unfold smul; fun_prop

@[fun_prop] theorem Poly.vadd_comp {q : α → ℕ} {x y : α → List ℕ} (hq : Poly q) (hx : Poly x) (hy : Poly y) :
    Poly (fun a => vadd (q a) (x a) (y a)) := by unfold vadd; fun_prop

@[fun_prop] theorem Poly.vzero_comp {nR : α → List ℕ} (hnR : Poly nR) :
    Poly (fun a => vzero (nR a)) := by unfold vzero; fun_prop

theorem addq_le (q a b : ℕ) : addq q a b ≤ q := by
  unfold addq; split_ifs with h
  · omega
  · have hq : 0 < q := by simp at h; omega
    exact (Nat.mod_lt _ hq).le

theorem mulq_le (q a b : ℕ) : mulq q a b ≤ q := by
  unfold mulq; split_ifs with h
  · omega
  · have hq : 0 < q := by simp at h; omega
    exact (Nat.mod_lt _ hq).le

theorem Poly.vsum_raw :
    Poly (fun p : (ℕ × List ℕ) × List (List ℕ) => vsum p.1.1 p.1.2 p.2) := by
  unfold vsum
  refine Poly.list_foldl_max (f := fun (z : (ℕ × List ℕ) × List (List ℕ)) acc v => vadd z.1.1 acc v)
    (as := fun z => z.2) (b0 := fun z => vzero z.1.2)
    (by fun_prop) (by fun_prop) (by fun_prop) (X * (C 2 * X + 1)) (fun z acc v => ?_)
  have hlen : (vadd z.1.1 acc v).length ≤ v.length := by simp [vadd]
  have hv_le : v.length ≤ (enc v).length := length_le_enc v
  have hq_le : z.1.1.size ≤ (enc z).length := by
    rw [← enc_nat, enc_pair z, enc_pair z.1]; omega
  have hbd := enc_list_nat_bound_q (vadd z.1.1 acc v) v.length z.1.1 hlen (fun a ha => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
    exact addq_le z.1.1 _ _)
  set S := (enc z).length + (enc v).length
  have h1 : v.length ≤ S := hv_le.trans (by omega)
  have h2 : z.1.1.size ≤ S := hq_le.trans (by omega)
  have h3 : v.length * (2 * z.1.1.size + 1) ≤ S * (2 * S + 1) := Nat.mul_le_mul h1 (by omega)
  simp only [eval_mul, eval_X, eval_add, eval_C, eval_one]
  exact hbd.trans (le_trans h3 (le_max_right _ _))

@[fun_prop] theorem Poly.vsum_comp {qf : α → ℕ} {nRf : α → List ℕ} {vsf : α → List (List ℕ)}
    (hq : Poly qf) (hnR : Poly nRf) (hvs : Poly vsf) :
    Poly (fun a => vsum (qf a) (nRf a) (vsf a)) :=
  Poly.comp Poly.vsum_raw (Poly.pair (Poly.pair hq hnR) hvs)

theorem pivotOf_eq (q : ℕ) (x : List ℕ) :
    pivotOf q x = x.findIdx (fun a => !(q == 0) && !(a % q == 0)) := by
  unfold pivotOf; congr 1; funext a; cases (q == 0) <;> simp [bne]

@[fun_prop] theorem Poly.pivotOf_comp {q : α → ℕ} {x : α → List ℕ} (hq : Poly q) (hx : Poly x) :
    Poly (fun a => pivotOf (q a) (x a)) := by
  simp_rw [pivotOf_eq]; fun_prop

theorem axpy_le (q c : ℕ) (x y : List ℕ) : ∀ a ∈ axpy q c x y, a ≤ q := by
  intro a ha; obtain ⟨p, _, rfl⟩ := List.mem_map.1 ha; exact addq_le q _ _

theorem redStep_size (q : ℕ) (xw : List ℕ × List ℕ) (r : Row) :
    (enc (redStep q xw r)).length ≤ 3 * (2 * q.size + 1) * (enc r).length + 1 := by
  simp only [redStep]
  rw [enc_pair]
  have h1 := enc_list_nat_bound_q (axpy q (xw.1.getD r.1 0) xw.1 r.2.1) r.2.1.length q
    (by simp [axpy]) (axpy_le q _ _ _)
  have h2 := enc_list_nat_bound_q (axpy q (xw.1.getD r.1 0) xw.2 r.2.2) r.2.2.length q
    (by simp [axpy]) (axpy_le q _ _ _)
  have h5 := length_le_enc r.2.1
  have h6 := length_le_enc r.2.2
  have e1 : (enc r).length = 2 * (enc r.1).length + 1 + (2 * (enc r.2.1).length + 1 + (enc r.2.2).length) := by
    rw [enc_pair, enc_pair]
  have m1 : r.2.1.length * (2 * q.size + 1) ≤ (enc r).length * (2 * q.size + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have m2 : r.2.2.length * (2 * q.size + 1) ≤ (enc r).length * (2 * q.size + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

theorem Poly.reduce_raw : Poly (fun p : (ℕ × List Row) × (List ℕ × List ℕ) => reduce p.1.1 p.1.2 p.2) := by
  unfold reduce
  have hstep : Poly (fun y : (((ℕ × List Row) × (List ℕ × List ℕ)) × (List ℕ × List ℕ)) × Row =>
      redStep y.1.1.1.1 y.1.2 y.2) := by
    unfold redStep; fun_prop
  refine Poly.list_foldl hstep (by fun_prop) (by fun_prop)
    (C 3 * (C 2 * X + 1) * X + 1) (fun x b r => ?_)
  have hs := redStep_size x.1.1 b r
  have hq : x.1.1.size ≤ (enc x).length := by
    rw [← enc_nat]; simp only [enc_pair]; omega
  have hr : (enc r).length ≤ (enc x).length + (enc r).length := by omega
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_one]
  nlinarith

@[fun_prop] theorem Poly.reduce_comp {qf : α → ℕ} {Bf : α → List Row} {xwf : α → List ℕ × List ℕ}
    (hq : Poly qf) (hB : Poly Bf) (hxw : Poly xwf) :
    Poly (fun a => reduce (qf a) (Bf a) (xwf a)) :=
  Poly.comp Poly.reduce_raw (Poly.pair (Poly.pair hq hB) hxw)

theorem okDep_size_bound (q e d : ℕ) (st : DepState) (hok : okDep q e d st = true) :
    (enc st).length ≤
      2 * (d * (2 * (2 * d.size + 1 + 2 * (d * (2 * q.size + 1)) + 1 + e * (2 * q.size + 1)) + 1) + d) + 4 +
      e * (2 * q.size + 1) := by
  unfold okDep at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  rcases hok with ⟨⟨⟨h1len, h1all⟩, h2len⟩, h2all⟩
  have hrow_le : ∀ row ∈ st.1,
      (enc row).length ≤ 2 * d.size + 1 + 2 * (d * (2 * q.size + 1)) + 1 + e * (2 * q.size + 1) := by
    intro row hrow
    obtain ⟨⟨⟨⟨hr1, hr21⟩, hr22⟩, ha1⟩, ha2⟩ := h1all row hrow
    have h1 := enc_list_nat_bound_q row.2.1 d q hr21 ha1
    have h2 := enc_list_nat_bound_q row.2.2 e q hr22 ha2
    have hr1s : (enc row.1).length ≤ d.size := by rw [enc_nat]; exact Nat.size_le_size hr1
    simp only [enc_pair]
    omega
  have hst1 : (enc st.1).length ≤
      d * (2 * (2 * d.size + 1 + 2 * (d * (2 * q.size + 1)) + 1 + e * (2 * q.size + 1)) + 1) :=
    (enc_list_map_le st.1 _ hrow_le).trans (Nat.mul_le_mul_right _ h1len)
  have hst22 : (enc st.2.2).length ≤ e * (2 * q.size + 1) :=
    enc_list_nat_bound_q st.2.2 e q h2len h2all
  have hb : (enc st.2.1).length = 1 := enc_bool st.2.1
  rw [enc_pair, enc_pair, hb]
  omega

theorem okDep_ite_size_bound (q e d : ℕ) (next : DepState) :
    (enc (if okDep q e d next then next else ([], false, []))).length ≤
      2 * (d * (2 * (2 * d.size + 1 + 2 * (d * (2 * q.size + 1)) + 1 + e * (2 * q.size + 1)) + 1) + d) + 4 +
      e * (2 * q.size + 1) := by
  by_cases hok : okDep q e d next = true
  · rw [if_pos hok]; exact okDep_size_bound q e d next hok
  · rw [if_neg hok]
    have hnil : (enc (([] : List Row), false, ([] : List ℕ))).length ≤ 4 := by
      simp only [enc_pair, enc_bool]
      have : (enc ([] : List Row)).length = 0 := rfl
      have : (enc ([] : List ℕ)).length = 0 := rfl
      omega
    omega

theorem Poly.depStep_raw :
    Poly (fun y : (((List ℕ × List ℕ) × (ℕ × List (List ℕ))) × DepState) × ℕ =>
      depStep (y.1.1.1.1.take y.1.1.2.2.length) y.1.1.1.2 y.1.1.2.1
        (y.1.1.2.2.getD 0 []).length y.1.1.2.2 y.1.2 y.2) := by
  unfold depStep okDep; fun_prop

theorem Poly.findDep_raw :
    Poly (fun p : (List ℕ × List ℕ) × (ℕ × List (List ℕ)) => findDep p.1.1 p.1.2 p.2.1 p.2.2) := by
  unfold findDep
  have hfold : Poly (fun p : (List ℕ × List ℕ) × (ℕ × List (List ℕ)) =>
      (p.1.1.take p.2.2.length).foldl
        (depStep (p.1.1.take p.2.2.length) p.1.2 p.2.1 (p.2.2.getD 0 []).length p.2.2)
        ([], false, [])) := by
    let G : Polynomial ℕ :=
      C 2 * (X * (C 2 * (C 2 * X + 1 + C 2 * (X * (C 2 * X + 1)) + 1 + X * (C 2 * X + 1)) + 1) + X) + C 4 +
      X * (C 2 * X + 1) + C 20
    refine Poly.list_foldl_max Poly.depStep_raw (by fun_prop) (by fun_prop) G (fun x b k => ?_)
    set e := x.2.2.length
    set d := (x.2.2.getD 0 []).length
    set q := x.2.1
    have he_le : e ≤ (enc x).length := by
      have h1 := length_le_enc x.2.2
      have h2 : (enc x.2.2).length ≤ (enc x).length := by rw [enc_pair x, enc_pair x.2]; omega
      omega
    have hd_le : d ≤ (enc x).length := by
      cases hw : x.2.2 with
      | nil => simp [d, hw]
      | cons w ws =>
        have h1 := length_le_enc w
        have h2 : (enc w).length ≤ (enc (w :: ws)).length := by simp only [enc_list_cons]; omega
        rw [← hw] at h2
        have h3 : (enc x.2.2).length ≤ (enc x).length := by rw [enc_pair x, enc_pair x.2]; omega
        dsimp [d]; rw [hw]; simp only [List.getD_cons_zero]; omega
    have hq_le : q.size ≤ (enc x).length := by
      rw [← enc_nat]; dsimp only [q]; rw [enc_pair x, enc_pair x.2]; omega
    have hds_le : d.size ≤ (enc x).length := (size_le_self d).trans hd_le
    dsimp only [depStep]
    have hbd := okDep_ite_size_bound q e d (if b.2.1 then b else
      let e_k := (x.1.1.take e).map (fun j => if j == k then 1 else 0)
      let W_k := x.2.2.getD k []
      let r := reduce q b.1 (W_k, e_k)
      let p := pivotOf q r.1
      if p < r.1.length then
        let c := invq x.1.2 q (r.1.getD p 0)
        (b.1 ++ [(p, smul q c r.1, smul q c r.2)], false, [])
      else ([], true, r.2))
    set S := (enc x).length + (enc k).length
    have h1 : d ≤ S := hd_le.trans (by omega)
    have h2 : e ≤ S := he_le.trans (by omega)
    have h3 : q.size ≤ S := hq_le.trans (by omega)
    have h4 : d.size ≤ S := hds_le.trans (by omega)
    simp only [G, eval_add, eval_mul, eval_C, eval_X, eval_one]
    have h5 : 2 * d.size + 1 + 2 * (d * (2 * q.size + 1)) + 1 + e * (2 * q.size + 1) ≤
        2 * S + 1 + 2 * (S * (2 * S + 1)) + 1 + S * (2 * S + 1) := by nlinarith
    have h6 : d * (2 * (2 * d.size + 1 + 2 * (d * (2 * q.size + 1)) + 1 + e * (2 * q.size + 1)) + 1) + d ≤
        S * (2 * (2 * S + 1 + 2 * (S * (2 * S + 1)) + 1 + S * (2 * S + 1)) + 1) + S := by
      calc d * (2 * (2 * d.size + 1 + 2 * (d * (2 * q.size + 1)) + 1 + e * (2 * q.size + 1)) + 1) + d
          ≤ S * (2 * (2 * d.size + 1 + 2 * (d * (2 * q.size + 1)) + 1 + e * (2 * q.size + 1)) + 1) + S := by
            have := Nat.mul_le_mul_right (2 * (2 * d.size + 1 + 2 * (d * (2 * q.size + 1)) + 1 + e * (2 * q.size + 1)) + 1) h1
            omega
        _ ≤ S * (2 * (2 * S + 1 + 2 * (S * (2 * S + 1)) + 1 + S * (2 * S + 1)) + 1) + S := by
            have := Nat.mul_le_mul_left S (by omega : 2 * (2 * d.size + 1 + 2 * (d * (2 * q.size + 1)) + 1 + e * (2 * q.size + 1)) + 1 ≤
              2 * (2 * S + 1 + 2 * (S * (2 * S + 1)) + 1 + S * (2 * S + 1)) + 1)
            omega
    have h7 : e * (2 * q.size + 1) ≤ S * (2 * S + 1) := Nat.mul_le_mul h2 (by omega)
    exact (hbd.trans (by omega)).trans (le_max_right _ _)
  exact Poly.comp Poly.snd (Poly.comp Poly.snd hfold)

@[fun_prop] theorem Poly.findDep_comp {aR qR : α → List ℕ} {qf : α → ℕ} {Wf : α → List (List ℕ)}
    (haR : Poly aR) (hqR : Poly qR) (hq : Poly qf) (hW : Poly Wf) :
    Poly (fun a => findDep (aR a) (qR a) (qf a) (Wf a)) :=
  Poly.comp (f := fun p : (List ℕ × List ℕ) × (ℕ × List (List ℕ)) => findDep p.1.1 p.1.2 p.2.1 p.2.2)
    (g := fun a => ((aR a, qR a), (qf a, Wf a)))
    Poly.findDep_raw (Poly.pair (Poly.pair haR hqR) (Poly.pair hq hW))

theorem okExtract_ite_size_bound (q n M : ℕ) (next : ExtractState) :
    (enc (if okExtract q n M next then next else ([], []))).length ≤
      2 * (n * (2 * (2 * n.size + 1 + 2 * (n * (2 * q.size + 1)) + 1 + n * (2 * q.size + 1)) + 1)) +
      1 + n * (2 * M.size + 1) := by
  by_cases hok : okExtract q n M next = true
  · rw [if_pos hok]
    unfold okExtract at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
    rcases hok with ⟨⟨⟨h1len, h2len⟩, h1all⟩, h2all⟩
    have hrow_le : ∀ row ∈ next.1,
        (enc row).length ≤ 2 * n.size + 1 + 2 * (n * (2 * q.size + 1)) + 1 + n * (2 * q.size + 1) := by
      intro row hrow
      obtain ⟨⟨⟨⟨hr1, hr21⟩, hr22⟩, ha1⟩, ha2⟩ := h1all row hrow
      have h1 := enc_list_nat_bound_q row.2.1 n q hr21 ha1
      have h2 := enc_list_nat_bound_q row.2.2 n q hr22 ha2
      have hr1s : (enc row.1).length ≤ n.size := by rw [enc_nat]; exact Nat.size_le_size hr1
      simp only [enc_pair]
      omega
    have hst1 : (enc next.1).length ≤
        n * (2 * (2 * n.size + 1 + 2 * (n * (2 * q.size + 1)) + 1 + n * (2 * q.size + 1)) + 1) :=
      (enc_list_map_le next.1 _ hrow_le).trans (Nat.mul_le_mul_right _ h1len)
    have hst2 : (enc next.2).length ≤ n * (2 * M.size + 1) :=
      enc_list_nat_bound_q next.2 n M h2len h2all
    rw [enc_pair]
    omega
  · rw [if_neg hok]
    have hnil : (enc (([] : List Row), ([] : List ℕ))).length = 1 := by
      rw [enc_pair]; rfl
    omega

abbrev T_ex := (((List ℕ × List ℕ × List ℕ) × (ℕ × ℕ × List (List ℕ))) × ExtractState) × ℕ

theorem Poly.extractBasisStep_raw :
    Poly (fun y : T_ex =>
      extractBasisStep y.1.1.1.2.1 y.1.1.1.2.2 y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2 y.1.2 y.2) := by
  let fv : T_ex → List ℕ := fun y => y.1.1.2.2.2.getD y.2 []
  let fer : T_ex → List ℕ := fun y => y.1.1.1.2.2.map (fun j => if j == y.1.2.1.length then 1 else 0)
  let fr : T_ex → List ℕ × List ℕ := fun y => reduce y.1.1.2.1 y.1.2.1 (fv y, fer y)
  let fr1 : T_ex → List ℕ := fun y => (fr y).1
  let fr2 : T_ex → List ℕ := fun y => (fr y).2
  let fp : T_ex → ℕ := fun y => pivotOf y.1.1.2.1 (fr1 y)
  let fc : T_ex → ℕ := fun y => invq y.1.1.1.2.1 y.1.1.2.1 ((fr1 y).getD (fp y) 0)
  let fbr : T_ex → ExtractState := fun y =>
    (y.1.2.1 ++ [(fp y, smul y.1.1.2.1 (fc y) (fr1 y), smul y.1.1.2.1 (fc y) (fr2 y))], y.1.2.2 ++ [y.2])
  let fnext : T_ex → ExtractState := fun y =>
    if y.1.1.2.2.1 ≤ y.1.2.1.length then y.1.2
    else if fp y < (fr1 y).length then fbr y else y.1.2
  have hv : Poly fv := by dsimp only [fv]; fun_prop
  have he_r : Poly fer := by dsimp only [fer]; fun_prop
  have hr : Poly fr := Poly.reduce_comp (by fun_prop) (by fun_prop) (Poly.pair hv he_r)
  have hr1 : Poly fr1 := Poly.comp Poly.fst hr
  have hr2 : Poly fr2 := Poly.comp Poly.snd hr
  have hp : Poly fp := Poly.pivotOf_comp (by fun_prop) hr1
  have hc : Poly fc :=
    Poly.invq_comp (by fun_prop) (by fun_prop)
      (Poly.list_getD_var hr1 hp (OAI.MetricKMedian.Binary.Automatic.Poly.const 0))
  have hbr : Poly fbr :=
    Poly.pair (Poly.list_append_comp (by fun_prop) (Poly.list_cons_comp
      (Poly.pair hp (Poly.pair (Poly.smul_comp (by fun_prop) hc hr1) (Poly.smul_comp (by fun_prop) hc hr2)))
      (OAI.MetricKMedian.Binary.Automatic.Poly.const []))) (by fun_prop)
  have hcond1 : Poly (fun y : T_ex => decide (y.1.1.2.2.1 ≤ y.1.2.1.length)) := by fun_prop
  have hcond2 : Poly (fun y : T_ex => decide (fp y < (fr1 y).length)) := Poly.nat_lt_comp hp (Poly.list_length_comp hr1)
  have hnext : Poly fnext := Poly.ite_prop hcond1 (by fun_prop) (Poly.ite_prop hcond2 hbr (by fun_prop))
  have hok : Poly (fun y : T_ex => okExtract y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2.length (fnext y)) := by
    have : ∀ (f : T_ex → ExtractState), Poly f →
        Poly (fun y : T_ex => okExtract y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2.length (f y)) := by
      intro f hf; unfold okExtract; fun_prop
    exact this fnext hnext
  exact Poly.ite hok hnext (OAI.MetricKMedian.Binary.Automatic.Poly.const ([], []))

theorem Poly.extractBasisStepP_raw :
    Poly (fun y : T_ex =>
      extractBasisStepP y.1.1.1.2.1 y.1.1.1.2.2 y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2 y.1.2 y.2) := by
  have hs := Poly.extractBasisStep_raw
  have hok : Poly (fun y : T_ex =>
      okExtract y.1.1.2.1 (min y.1.1.2.2.1 y.1.1.1.2.2.length) y.1.1.2.2.2.length
        (extractBasisStep y.1.1.1.2.1 y.1.1.1.2.2 y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2 y.1.2 y.2)) := by
    have : ∀ (f : T_ex → ExtractState), Poly f →
        Poly (fun y : T_ex => okExtract y.1.1.2.1 (min y.1.1.2.2.1 y.1.1.1.2.2.length) y.1.1.2.2.2.length (f y)) := by
      intro f hf; unfold okExtract; fun_prop
    exact this _ hs
  unfold extractBasisStepP
  exact Poly.ite hok hs (OAI.MetricKMedian.Binary.Automatic.Poly.const ([], []))

theorem Poly.extractBasisP_raw :
    Poly (fun p : (List ℕ × List ℕ × List ℕ) × (ℕ × ℕ × List (List ℕ)) =>
      extractBasisP p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold extractBasisP
  let G : Polynomial ℕ :=
    C 2 * (X * (C 2 * (C 2 * X + 1 + C 2 * (X * (C 2 * X + 1)) + 1 + X * (C 2 * X + 1)) + 1)) +
    1 + X * (C 2 * X + 1)
  refine Poly.list_foldl_max Poly.extractBasisStepP_raw (by fun_prop) (by fun_prop) G (fun x b i => ?_)
  set n' := min x.2.2.1 x.1.2.2.length
  set M := x.2.2.2.length
  set q := x.2.1
  have hn_le : n' ≤ (enc x).length := by
    have h1 : n' ≤ x.1.2.2.length := min_le_right _ _
    have h2 : x.1.2.2.length ≤ (enc x.1.2.2).length := length_le_enc _
    have h3 : (enc x.1.2.2).length ≤ (enc x).length := by
      rw [enc_pair x, enc_pair x.1, enc_pair x.1.2]; omega
    omega
  have hM_le : M ≤ (enc x).length := by
    have h1 := length_le_enc x.2.2.2
    have h2 : (enc x.2.2.2).length ≤ (enc x).length := by
      rw [enc_pair x, enc_pair x.2, enc_pair x.2.2]; omega
    omega
  have hq_le : q.size ≤ (enc x).length := by
    rw [← enc_nat]; dsimp only [q]; rw [enc_pair x, enc_pair x.2]; omega
  have hns : n'.size ≤ (enc x).length := (size_le_self n').trans hn_le
  have hMs : M.size ≤ (enc x).length := (size_le_self M).trans hM_le
  set S := (enc x).length + (enc i).length
  have hbd := okExtract_ite_size_bound q n' M (extractBasisStep x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 x.2.2.2 b i)
  have h1 : n' ≤ S := hn_le.trans (by omega)
  have h2 : n'.size ≤ S := hns.trans (by omega)
  have h3 : q.size ≤ S := hq_le.trans (by omega)
  have h4 : M.size ≤ S := hMs.trans (by omega)
  simp only [extractBasisStepP, G, eval_add, eval_mul, eval_C, eval_X, eval_one]
  have ha : 2 * n'.size + 1 + 2 * (n' * (2 * q.size + 1)) + 1 + n' * (2 * q.size + 1) ≤
      2 * S + 1 + 2 * (S * (2 * S + 1)) + 1 + S * (2 * S + 1) := by nlinarith
  have hb : n' * (2 * (2 * n'.size + 1 + 2 * (n' * (2 * q.size + 1)) + 1 + n' * (2 * q.size + 1)) + 1) ≤
      S * (2 * (2 * S + 1 + 2 * (S * (2 * S + 1)) + 1 + S * (2 * S + 1)) + 1) :=
    Nat.mul_le_mul h1 (by omega)
  have hc : n' * (2 * M.size + 1) ≤ S * (2 * S + 1) := Nat.mul_le_mul h1 (by omega)
  exact (hbd.trans (by omega)).trans (le_max_right _ _)

@[fun_prop] theorem Poly.extractBasisP_comp {aR qR nR : α → List ℕ} {qf nf : α → ℕ} {bf : α → List (List ℕ)}
    (haR : Poly aR) (hqR : Poly qR) (hnR : Poly nR) (hq : Poly qf) (hn : Poly nf) (hb : Poly bf) :
    Poly (fun a => extractBasisP (aR a) (qR a) (nR a) (qf a) (nf a) (bf a)) :=
  Poly.comp (f := fun p : (List ℕ × List ℕ × List ℕ) × (ℕ × ℕ × List (List ℕ)) =>
      extractBasisP p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2)
    (g := fun a => ((aR a, qR a, nR a), (qf a, nf a, bf a)))
    Poly.extractBasisP_raw (Poly.pair (Poly.pair haR (Poly.pair hqR hnR)) (Poly.pair hq (Poly.pair hn hb)))

@[fun_prop] theorem Poly.applyInvBasis_comp {nR : α → List ℕ} {qf : α → ℕ} {Ef : α → List Row} {vf : α → List ℕ}
    (hnR : Poly nR) (hq : Poly qf) (hE : Poly Ef) (hv : Poly vf) :
    Poly (fun a => applyInvBasis (nR a) (qf a) (Ef a) (vf a)) := by
  unfold applyInvBasis; fun_prop

theorem okFindBasis_ite_size_bound (q D E : ℕ) (next : DepBasisState) :
    (enc (if okFindBasis q D E next then next else ([], []))).length ≤
      2 * (D * (2 * (2 * D.size + 1 + 2 * (D * (2 * q.size + 1)) + 1 + E * (2 * q.size + 1)) + 1)) +
      1 + E * (2 * E.size + 1) := by
  by_cases hok : okFindBasis q D E next = true
  · rw [if_pos hok]
    unfold okFindBasis at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
    rcases hok with ⟨⟨⟨h1len, h1all⟩, h2len⟩, h2all⟩
    have hrow_le : ∀ row ∈ next.1,
        (enc row).length ≤ 2 * D.size + 1 + 2 * (D * (2 * q.size + 1)) + 1 + E * (2 * q.size + 1) := by
      intro row hrow
      obtain ⟨⟨⟨⟨hr1, hr21⟩, hr22⟩, ha1⟩, ha2⟩ := h1all row hrow
      have h1 := enc_list_nat_bound_q row.2.1 D q hr21 ha1
      have h2 := enc_list_nat_bound_q row.2.2 E q hr22 ha2
      have hr1s : (enc row.1).length ≤ D.size := by rw [enc_nat]; exact Nat.size_le_size hr1
      simp only [enc_pair]
      omega
    have hst1 : (enc next.1).length ≤
        D * (2 * (2 * D.size + 1 + 2 * (D * (2 * q.size + 1)) + 1 + E * (2 * q.size + 1)) + 1) :=
      (enc_list_map_le next.1 _ hrow_le).trans (Nat.mul_le_mul_right _ h1len)
    have hst2 : (enc next.2).length ≤ E * (2 * E.size + 1) :=
      enc_list_nat_bound_q next.2 E E h2len h2all
    rw [enc_pair]
    omega
  · rw [if_neg hok]
    have hnil : (enc (([] : List Row), ([] : List ℕ))).length = 1 := by
      rw [enc_pair]; rfl
    omega

abbrev T_db := (((List ℕ × List ℕ) × (ℕ × ℕ × List (List ℕ) × List ℕ)) × DepBasisState) × ℕ

theorem Poly.depBasisStepP_raw :
    Poly (fun y : T_db =>
      depBasisStepP y.1.1.1.1 y.1.1.1.2 y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2.1 y.1.2 y.2) := by
  let fe_idx : T_db → List ℕ := fun y =>
    (y.1.1.1.1.take y.1.1.2.2.2.1.length).map (fun j => if j == y.2 then 1 else 0)
  let fv_idx : T_db → List ℕ := fun y => y.1.1.2.2.2.1.getD y.2 []
  let fr : T_db → List ℕ × List ℕ := fun y => reduce y.1.1.2.1 y.1.2.1 (fv_idx y, fe_idx y)
  let fr1 : T_db → List ℕ := fun y => (fr y).1
  let fr2 : T_db → List ℕ := fun y => (fr y).2
  let fp : T_db → ℕ := fun y => pivotOf y.1.1.2.1 (fr1 y)
  let fc : T_db → ℕ := fun y => invq y.1.1.1.2 y.1.1.2.1 ((fr1 y).getD (fp y) 0)
  let fbr1 : T_db → DepBasisState := fun y =>
    (y.1.2.1 ++ [(fp y, smul y.1.1.2.1 (fc y) (fr1 y), smul y.1.1.2.1 (fc y) (fr2 y))], y.1.2.2)
  let fbr2 : T_db → DepBasisState := fun y => (y.1.2.1, y.1.2.2 ++ [y.2])
  let fnext : T_db → DepBasisState := fun y => if fp y < (fr1 y).length then fbr1 y else fbr2 y
  have he_idx : Poly fe_idx := by dsimp only [fe_idx]; fun_prop
  have hv_idx : Poly fv_idx := by dsimp only [fv_idx]; fun_prop
  have hr : Poly fr := Poly.reduce_comp (by fun_prop) (by fun_prop) (Poly.pair hv_idx he_idx)
  have hr1 : Poly fr1 := Poly.comp Poly.fst hr
  have hr2 : Poly fr2 := Poly.comp Poly.snd hr
  have hp : Poly fp := Poly.pivotOf_comp (by fun_prop) hr1
  have hc : Poly fc :=
    Poly.invq_comp (by fun_prop) (by fun_prop)
      (Poly.list_getD_var hr1 hp (OAI.MetricKMedian.Binary.Automatic.Poly.const 0))
  have hbr1 : Poly fbr1 :=
    Poly.pair (Poly.list_append_comp (by fun_prop) (Poly.list_cons_comp
      (Poly.pair hp (Poly.pair (Poly.smul_comp (by fun_prop) hc hr1) (Poly.smul_comp (by fun_prop) hc hr2)))
      (OAI.MetricKMedian.Binary.Automatic.Poly.const []))) (by fun_prop)
  have hbr2 : Poly fbr2 := by dsimp only [fbr2]; fun_prop
  have hcond : Poly (fun y : T_db => decide (fp y < (fr1 y).length)) := Poly.nat_lt_comp hp (Poly.list_length_comp hr1)
  have hnext : Poly fnext := Poly.ite_prop hcond hbr1 hbr2
  have hstep : Poly (fun y : T_db =>
      depBasisStep y.1.1.1.1 y.1.1.1.2 y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2.1 y.1.2 y.2) := by
    have hok1 : Poly (fun y : T_db =>
        okFindBasis y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2.1.length (fnext y)) := by
      have : ∀ (f : T_db → DepBasisState), Poly f →
          Poly (fun y : T_db => okFindBasis y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2.1.length (f y)) := by
        intro f hf; unfold okFindBasis; fun_prop
      exact this fnext hnext
    exact Poly.ite hok1 hnext (OAI.MetricKMedian.Binary.Automatic.Poly.const ([], []))
  have hok2 : Poly (fun y : T_db =>
      okFindBasis y.1.1.2.1 (min y.1.1.2.2.1 y.1.1.2.2.2.1.length) y.1.1.2.2.2.1.length
        (depBasisStep y.1.1.1.1 y.1.1.1.2 y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2.1 y.1.2 y.2)) := by
    have : ∀ (f : T_db → DepBasisState), Poly f →
        Poly (fun y : T_db => okFindBasis y.1.1.2.1 (min y.1.1.2.2.1 y.1.1.2.2.2.1.length) y.1.1.2.2.2.1.length (f y)) := by
      intro f hf; unfold okFindBasis; fun_prop
    exact this _ hstep
  unfold depBasisStepP
  exact Poly.ite hok2 hstep (OAI.MetricKMedian.Binary.Automatic.Poly.const ([], []))

theorem Poly.findANontrivDepP_u_raw :
    Poly (fun p : (List ℕ × ℕ × ℕ × List (List ℕ) × List ℕ) × List ℕ =>
      (p.1.1.take p.1.2.2.2.2.length).foldl (fun acc r =>
        vadd p.1.2.1 acc (smul p.1.2.1 (p.1.2.2.2.2.getD r 0) (p.1.2.2.2.1.getD (p.2.getD r 0) [])))
        (vzero (p.1.1.take p.1.2.2.1))) := by
  have hstep : Poly (fun y : (((List ℕ × ℕ × ℕ × List (List ℕ) × List ℕ) × List ℕ) × List ℕ) × ℕ =>
      vadd y.1.1.1.2.1 y.1.2 (smul y.1.1.1.2.1 (y.1.1.1.2.2.2.2.getD y.2 0)
        (y.1.1.1.2.2.2.1.getD (y.1.1.2.getD y.2 0) []))) := by fun_prop
  refine Poly.list_foldl_max hstep (by fun_prop) (by fun_prop) (X * (C 2 * X + 1)) (fun x acc r => ?_)
  set vec := x.1.2.2.2.1.getD (x.2.getD r 0) []
  have hlen : (vadd x.1.2.1 acc (smul x.1.2.1 (x.1.2.2.2.2.getD r 0) vec)).length ≤ vec.length := by
    simp [vadd, smul]
  have hvec_le : vec.length ≤ (enc x).length := by
    have he : (enc x.1.2.2.2.1).length ≤ (enc x).length := by
      rw [enc_pair x, enc_pair x.1, enc_pair x.1.2, enc_pair x.1.2.2, enc_pair x.1.2.2.2]; omega
    by_cases hi : x.2.getD r 0 < x.1.2.2.2.1.length
    · have h1 := length_le_enc vec
      have h2 : (enc vec).length ≤ (enc x.1.2.2.2.1).length := by
        dsimp [vec]; rw [List.getD_eq_getElem _ _ hi]; exact enc_mem_le _ _ (List.getElem_mem hi)
      omega
    · have : vec = [] := List.getD_eq_default _ _ (by omega)
      simp [this]
  have hq_le : x.1.2.1.size ≤ (enc x).length := by
    rw [← enc_nat, enc_pair x, enc_pair x.1, enc_pair x.1.2]; omega
  have hbd := enc_list_nat_bound_q (vadd x.1.2.1 acc (smul x.1.2.1 (x.1.2.2.2.2.getD r 0) vec))
    vec.length x.1.2.1 hlen (fun a ha => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha; exact addq_le x.1.2.1 _ _)
  set S := (enc x).length + (enc r).length
  have h1 : vec.length ≤ S := hvec_le.trans (by omega)
  have h2 : x.1.2.1.size ≤ S := hq_le.trans (by omega)
  have h3 : vec.length * (2 * x.1.2.1.size + 1) ≤ S * (2 * S + 1) := Nat.mul_le_mul h1 (by omega)
  simp only [eval_mul, eval_X, eval_add, eval_C, eval_one]
  exact hbd.trans (le_trans h3 (le_max_right _ _))

theorem Poly.findANontrivDepP_alpha_raw :
    Poly (fun p : List ℕ × List ℕ × List ℕ =>
      p.1.map (fun j => let pos := p.2.1.findIdx (fun x => x == j); if pos < p.2.1.length then p.2.2.getD pos 0 else 0)) := by
  let fpos : (List ℕ × List ℕ × List ℕ) × ℕ → ℕ := fun q => q.1.2.1.findIdx (fun x => x == q.2)
  have hpos : Poly fpos := by dsimp only [fpos]; fun_prop
  have hval : Poly (fun q : (List ℕ × List ℕ × List ℕ) × ℕ =>
      if fpos q < q.1.2.1.length then q.1.2.2.getD (fpos q) 0 else 0) :=
    Poly.ite_prop (Poly.nat_lt_comp hpos (by fun_prop))
      (Poly.list_getD_var (by fun_prop) hpos (OAI.MetricKMedian.Binary.Automatic.Poly.const 0))
      (OAI.MetricKMedian.Binary.Automatic.Poly.const 0)
  exact Poly.list_map hval (by fun_prop)

abbrev T_fnd := (List ℕ × List ℕ) × (ℕ × ℕ × List (List ℕ) × List ℕ)

theorem Poly.findANontrivDepP_raw :
    Poly (fun p : T_fnd => findANontrivDepP p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold findANontrivDepP
  let fst : T_fnd → DepBasisState := fun p =>
    (p.1.1.take p.2.2.2.1.length).foldl
      (depBasisStepP p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1) ([], [])
  have hst : Poly fst := by
    let G : Polynomial ℕ :=
      C 2 * (X * (C 2 * (C 2 * X + 1 + C 2 * (X * (C 2 * X + 1)) + 1 + X * (C 2 * X + 1)) + 1)) +
      1 + X * (C 2 * X + 1)
    refine Poly.list_foldl_max Poly.depBasisStepP_raw (by fun_prop) (by fun_prop) G (fun x b idx => ?_)
    set E := x.2.2.2.1.length
    set D' := min x.2.2.1 E
    set q := x.2.1
    have hE_le : E ≤ (enc x).length := by
      have h1 := length_le_enc x.2.2.2.1
      have h2 : (enc x.2.2.2.1).length ≤ (enc x).length := by
        rw [enc_pair x, enc_pair x.2, enc_pair x.2.2, enc_pair x.2.2.2]; omega
      omega
    have hD_le : D' ≤ (enc x).length := (min_le_right _ _).trans hE_le
    have hq_le : q.size ≤ (enc x).length := by
      rw [← enc_nat]; dsimp only [q]; rw [enc_pair x, enc_pair x.2]; omega
    have hDs : D'.size ≤ (enc x).length := (size_le_self D').trans hD_le
    have hEs : E.size ≤ (enc x).length := (size_le_self E).trans hE_le
    set S := (enc x).length + (enc idx).length
    have hbd := okFindBasis_ite_size_bound q D' E (depBasisStep x.1.1 x.1.2 q x.2.2.1 x.2.2.2.1 b idx)
    have h1 : D' ≤ S := hD_le.trans (by omega)
    have h2 : E ≤ S := hE_le.trans (by omega)
    have h3 : D'.size ≤ S := hDs.trans (by omega)
    have h4 : E.size ≤ S := hEs.trans (by omega)
    have h5 : q.size ≤ S := hq_le.trans (by omega)
    simp only [depBasisStepP, G, eval_add, eval_mul, eval_C, eval_X, eval_one]
    have ha : 2 * D'.size + 1 + 2 * (D' * (2 * q.size + 1)) + 1 + E * (2 * q.size + 1) ≤
        2 * S + 1 + 2 * (S * (2 * S + 1)) + 1 + S * (2 * S + 1) := by nlinarith
    have hb : D' * (2 * (2 * D'.size + 1 + 2 * (D' * (2 * q.size + 1)) + 1 + E * (2 * q.size + 1)) + 1) ≤
        S * (2 * (2 * S + 1 + 2 * (S * (2 * S + 1)) + 1 + S * (2 * S + 1)) + 1) :=
      Nat.mul_le_mul h1 (by omega)
    have hc : E * (2 * E.size + 1) ≤ S * (2 * S + 1) := Nat.mul_le_mul h2 (by omega)
    exact (hbd.trans (by omega)).trans (le_max_right _ _)
  let fext : T_fnd → List ℕ := fun p => (fst p).2.take p.2.2.2.2.length
  have hext : Poly fext := Poly.list_take_comp (Poly.comp Poly.snd hst) (by fun_prop)
  let fu : T_fnd → List ℕ := fun p =>
    (p.1.1.take p.2.2.2.2.length).foldl (fun acc r =>
      vadd p.2.1 acc (smul p.2.1 (p.2.2.2.2.getD r 0) (p.2.2.2.1.getD ((fext p).getD r 0) [])))
      (vzero (p.1.1.take p.2.2.1))
  have hu : Poly fu :=
    Poly.comp (f := fun p : (List ℕ × ℕ × ℕ × List (List ℕ) × List ℕ) × List ℕ =>
        (p.1.1.take p.1.2.2.2.2.length).foldl (fun acc r =>
          vadd p.1.2.1 acc (smul p.1.2.1 (p.1.2.2.2.2.getD r 0) (p.1.2.2.2.1.getD (p.2.getD r 0) [])))
          (vzero (p.1.1.take p.1.2.2.1)))
      (g := fun p : T_fnd => ((p.1.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2), fext p))
      Poly.findANontrivDepP_u_raw (Poly.pair (by fun_prop) hext)
  let falpha : T_fnd → List ℕ := fun p =>
    (p.1.1.take p.2.2.2.1.length).map (fun j =>
      let pos := (fext p).findIdx (fun x => x == j)
      if pos < (fext p).length then p.2.2.2.2.getD pos 0 else 0)
  have halpha : Poly falpha :=
    Poly.comp (f := fun p : List ℕ × List ℕ × List ℕ =>
        p.1.map (fun j => let pos := p.2.1.findIdx (fun x => x == j); if pos < p.2.1.length then p.2.2.getD pos 0 else 0))
      (g := fun p : T_fnd => (p.1.1.take p.2.2.2.1.length, fext p, p.2.2.2.2))
      Poly.findANontrivDepP_alpha_raw (Poly.pair (by fun_prop) (Poly.pair hext (by fun_prop)))
  exact Poly.comp Poly.snd (Poly.reduce_comp (by fun_prop) (Poly.comp Poly.fst hst) (Poly.pair hu halpha))

@[fun_prop] theorem Poly.findANontrivDepP_comp {aR qR : α → List ℕ} {qf Df : α → ℕ}
    {Vf : α → List (List ℕ)} {rf : α → List ℕ}
    (haR : Poly aR) (hqR : Poly qR) (hq : Poly qf) (hD : Poly Df) (hV : Poly Vf) (hr : Poly rf) :
    Poly (fun a => findANontrivDepP (aR a) (qR a) (qf a) (Df a) (Vf a) (rf a)) :=
  Poly.comp (f := fun p : T_fnd => findANontrivDepP p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (g := fun a => ((aR a, qR a), (qf a, Df a, Vf a, rf a)))
    Poly.findANontrivDepP_raw (Poly.pair (Poly.pair haR hqR) (Poly.pair hq (Poly.pair hD (Poly.pair hV hr))))

abbrev T_q3b := (List ℕ × List ℕ) × ℕ × List (List ℕ)

theorem Poly.solveQ3_blocks_raw :
    Poly (fun p : T_q3b =>
      let bRange := p.1.1.take (p.2.1 + 1)
      bRange.map (fun b =>
        let W := bRange.map (fun i => p.2.2.getD (b * (p.2.1 + 1) + i) [])
        let dep := findDep p.1.1 p.1.2 3 W
        let P := (bRange.filter (fun i => dep.getD i 0 == 1)).map (fun i => b * (p.2.1 + 1) + i)
        let N := (bRange.filter (fun i => dep.getD i 0 == 2)).map (fun i => b * (p.2.1 + 1) + i)
        (P, N))) := by
  let fW : T_q3b × ℕ → List (List ℕ) := fun q =>
    (q.1.1.1.take (q.1.2.1 + 1)).map (fun i => q.1.2.2.getD (q.2 * (q.1.2.1 + 1) + i) [])
  have hW : Poly fW := by dsimp only [fW]; fun_prop
  let fdep : T_q3b × ℕ → List ℕ := fun q => findDep q.1.1.1 q.1.1.2 3 (fW q)
  have hdep : Poly fdep :=
    Poly.findDep_comp (by fun_prop) (by fun_prop) (OAI.MetricKMedian.Binary.Automatic.Poly.const 3) hW
  let fP : (T_q3b × ℕ) × List ℕ → List ℕ := fun r =>
    ((r.1.1.1.1.take (r.1.1.2.1 + 1)).filter (fun i => r.2.getD i 0 == 1)).map
      (fun i => r.1.2 * (r.1.1.2.1 + 1) + i)
  let fN : (T_q3b × ℕ) × List ℕ → List ℕ := fun r =>
    ((r.1.1.1.1.take (r.1.1.2.1 + 1)).filter (fun i => r.2.getD i 0 == 2)).map
      (fun i => r.1.2 * (r.1.1.2.1 + 1) + i)
  have hP_f : Poly fP := by dsimp only [fP]; fun_prop
  have hN_f : Poly fN := by dsimp only [fN]; fun_prop
  have hblk : Poly (fun q : T_q3b × ℕ => (fP (q, fdep q), fN (q, fdep q))) :=
    Poly.comp (f := fun r : (T_q3b × ℕ) × List ℕ => (fP r, fN r))
      (g := fun q : T_q3b × ℕ => (q, fdep q))
      (Poly.pair hP_f hN_f) (Poly.pair Poly.identity hdep)
  exact Poly.list_map hblk (by fun_prop)

abbrev T_q3 := (List ℕ × List ℕ × List ℕ) × (ℕ × List (List ℕ))

theorem Poly.solveQ3_raw :
    Poly (fun p : T_q3 => solveQ3 p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  let fblks : T_q3 → List (List ℕ × List ℕ) := fun p =>
    let bRange := p.1.1.take (p.2.1 + 1)
    bRange.map (fun b =>
      let W := bRange.map (fun i => p.2.2.getD (b * (p.2.1 + 1) + i) [])
      let dep := findDep p.1.1 p.1.2.1 3 W
      let P := (bRange.filter (fun i => dep.getD i 0 == 1)).map (fun i => b * (p.2.1 + 1) + i)
      let N := (bRange.filter (fun i => dep.getD i 0 == 2)).map (fun i => b * (p.2.1 + 1) + i)
      (P, N))
  have hblks : Poly fblks :=
    Poly.comp (g := fun p : T_q3 => ((p.1.1, p.1.2.1), (p.2.1, p.2.2)))
      Poly.solveQ3_blocks_raw (Poly.pair (Poly.pair (by fun_prop) (by fun_prop)) (by fun_prop))
  let femptyP : T_q3 → ℕ := fun p => (fblks p).findIdx (fun pn => pn.1.isEmpty)
  let femptyN : T_q3 → ℕ := fun p => (fblks p).findIdx (fun pn => pn.2.isEmpty)
  have hemptyP : Poly femptyP := Poly.list_findIdx (by fun_prop) hblks
  have hemptyN : Poly femptyN := Poly.list_findIdx (by fun_prop) hblks
  let fU_aux : T_q3 × List (List ℕ × List ℕ) → List (List ℕ) := fun q =>
    q.2.map (fun pn => vsum 3 q.1.1.2.2 (pn.1.map (fun idx => q.1.2.2.getD idx [])))
  have hU_aux : Poly fU_aux := by
    have hv : Poly (fun r : (T_q3 × List (List ℕ × List ℕ)) × (List ℕ × List ℕ) =>
        vsum 3 r.1.1.1.2.2 (r.2.1.map (fun idx => r.1.1.2.2.getD idx []))) := by fun_prop
    exact Poly.list_map hv (by fun_prop)
  let fU : T_q3 → List (List ℕ) := fun p => fU_aux (p, fblks p)
  have hU : Poly fU := Poly.comp (g := fun p : T_q3 => (p, fblks p)) hU_aux (Poly.pair Poly.identity hblks)
  let fbeta : T_q3 → List ℕ := fun p => findDep p.1.1 p.1.2.1 3 (fU p)
  have hbeta : Poly fbeta :=
    Poly.findDep_comp (by fun_prop) (by fun_prop) (OAI.MetricKMedian.Binary.Automatic.Poly.const 3) hU
  let fflat_aux : T_q3 × List (List ℕ × List ℕ) × List ℕ → List ℕ := fun q =>
    (q.1.1.1.take (q.1.2.1 + 1)).flatMap (fun b =>
      let pn := q.2.1.getD b ([], [])
      let c := q.2.2.getD b 0
      if c == 1 then pn.1 else if c == 2 then pn.1 ++ pn.2 else [])
  have hflat_aux : Poly fflat_aux := by
    have hbody : Poly (fun r : (T_q3 × List (List ℕ × List ℕ) × List ℕ) × ℕ =>
        let pn := r.1.2.1.getD r.2 ([], [])
        let c := r.1.2.2.getD r.2 0
        if c == 1 then pn.1 else if c == 2 then pn.1 ++ pn.2 else []) := by fun_prop
    exact Poly.list_flatMap hbody (by fun_prop)
  let fflat : T_q3 → List ℕ := fun p => fflat_aux (p, fblks p, fbeta p)
  have hflat : Poly fflat :=
    Poly.comp (g := fun p : T_q3 => (p, fblks p, fbeta p))
      hflat_aux (Poly.pair Poly.identity (Poly.pair hblks hbeta))
  have h2 : Poly (fun p : T_q3 =>
      if femptyN p < (fblks p).length then ((fblks p).getD (femptyN p) ([], [])).1 else fflat p) :=
    Poly.ite_prop (Poly.nat_lt_comp hemptyN (Poly.list_length_comp hblks))
      (Poly.comp Poly.fst (Poly.list_getD_var hblks hemptyN (OAI.MetricKMedian.Binary.Automatic.Poly.const ([], []))))
      hflat
  have h1 : Poly (fun p : T_q3 =>
      if femptyP p < (fblks p).length then ((fblks p).getD (femptyP p) ([], [])).2
      else if femptyN p < (fblks p).length then ((fblks p).getD (femptyN p) ([], [])).1 else fflat p) :=
    Poly.ite_prop (Poly.nat_lt_comp hemptyP (Poly.list_length_comp hblks))
      (Poly.comp Poly.snd (Poly.list_getD_var hblks hemptyP (OAI.MetricKMedian.Binary.Automatic.Poly.const ([], []))))
      h2
  exact h1

@[fun_prop] theorem Poly.solveQ3_comp {aR qR nR : α → List ℕ} {nf : α → ℕ} {Hf : α → List (List ℕ)}
    (haR : Poly aR) (hqR : Poly qR) (hnR : Poly nR) (hn : Poly nf) (hH : Poly Hf) :
    Poly (fun a => solveQ3 (aR a) (qR a) (nR a) (nf a) (Hf a)) :=
  Poly.comp (f := fun p : T_q3 => solveQ3 p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
    (g := fun a => ((aR a, qR a, nR a), (nf a, Hf a)))
    Poly.solveQ3_raw (Poly.pair (Poly.pair haR (Poly.pair hqR hnR)) (Poly.pair hn hH))

theorem okDP_ite_size_bound (q m : ℕ) (next : List (Bool × List ℕ)) :
    (enc (if okDP q m next then next else [])).length ≤
      q * (2 * (3 + m * (2 * m.size + 1)) + 1) := by
  by_cases hok : okDP q m next = true
  · rw [if_pos hok]
    unfold okDP at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
    rcases hok with ⟨hlen, hall⟩
    have hel : ∀ e ∈ next, (enc e).length ≤ 3 + m * (2 * m.size + 1) := by
      intro e he
      obtain ⟨he1, he2⟩ := hall e he
      have h1 := enc_list_nat_bound_q e.2 m m he1 he2
      rw [enc_pair, enc_bool]
      omega
    exact (enc_list_map_le next _ hel).trans (Nat.mul_le_mul_right _ hlen)
  · rw [if_neg hok]
    have : (enc ([] : List (Bool × List ℕ))).length = 0 := rfl
    omega

abbrev T_dp := (((List ℕ × ℕ) × List ℕ) × List (Bool × List ℕ)) × (ℕ × ℕ)

theorem Poly.dpStepP_raw :
    Poly (fun y : T_dp => dpStepP y.1.1.1.1 y.1.1.1.2 y.1.1.2.length y.1.2 y.2) := by
  let fcur : T_dp × ℕ → Bool × List ℕ := fun q => q.1.1.2.getD q.2 (false, [])
  let fpi : T_dp × ℕ → ℕ := fun q =>
    if q.1.1.1.1.2 == 0 then 0 else (q.2 + q.1.1.1.1.2 - q.1.2.2 % q.1.1.1.1.2) % q.1.1.1.1.2
  let fprev : T_dp × ℕ → Bool × List ℕ := fun q => q.1.1.2.getD (fpi q) (false, [])
  let fbody : T_dp × ℕ → Bool × List ℕ := fun q =>
    if (fcur q).1 then fcur q else if (fprev q).1 then (true, (fprev q).2 ++ [q.1.2.1]) else (false, [])
  have hcur : Poly fcur := by dsimp only [fcur]; fun_prop
  have hpi : Poly fpi := by dsimp only [fpi]; fun_prop
  have hprev : Poly fprev :=
    Poly.list_getD_var (by fun_prop) hpi (OAI.MetricKMedian.Binary.Automatic.Poly.const (false, []))
  have hbody : Poly fbody :=
    Poly.ite (Poly.comp Poly.fst hcur) hcur
      (Poly.ite (Poly.comp Poly.fst hprev)
        (Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.const true)
          (Poly.list_append_comp (Poly.comp Poly.snd hprev) (by fun_prop)))
        (OAI.MetricKMedian.Binary.Automatic.Poly.const (false, [])))
  let fnext : T_dp → List (Bool × List ℕ) := fun y => y.1.1.1.1.map (fun r => fbody (y, r))
  have hnext : Poly fnext := Poly.list_map hbody (by fun_prop)
  have hstep : Poly (fun y : T_dp => dpStep y.1.1.1.1 y.1.1.1.2 y.1.1.2.length y.1.2 y.2) := by
    have hok : Poly (fun y : T_dp => okDP y.1.1.1.2 y.1.1.2.length (fnext y)) := by
      have : ∀ (f : T_dp → List (Bool × List ℕ)), Poly f →
          Poly (fun y : T_dp => okDP y.1.1.1.2 y.1.1.2.length (f y)) := by
        intro f hf; unfold okDP; fun_prop
      exact this fnext hnext
    exact Poly.ite hok hnext (OAI.MetricKMedian.Binary.Automatic.Poly.const [])
  have hok2 : Poly (fun y : T_dp => okDP (min y.1.1.1.2 y.1.1.1.1.length) y.1.1.2.length
      (dpStep y.1.1.1.1 y.1.1.1.2 y.1.1.2.length y.1.2 y.2)) := by
    have : ∀ (f : T_dp → List (Bool × List ℕ)), Poly f →
        Poly (fun y : T_dp => okDP (min y.1.1.1.2 y.1.1.1.1.length) y.1.1.2.length (f y)) := by
      intro f hf; unfold okDP; fun_prop
    exact this _ hstep
  unfold dpStepP
  exact Poly.ite hok2 hstep (OAI.MetricKMedian.Binary.Automatic.Poly.const [])

theorem Poly.subsetSumDPP_raw :
    Poly (fun p : (List ℕ × ℕ) × List ℕ => subsetSumDPP p.1.1 p.1.2 p.2) := by
  unfold subsetSumDPP
  let G : Polynomial ℕ := X * (C 2 * (C 3 + X * (C 2 * X + 1)) + 1)
  refine Poly.list_foldl_max Poly.dpStepP_raw (by fun_prop) (by fun_prop) G (fun x b jb => ?_)
  set q' := min x.1.2 x.1.1.length
  set m := x.2.length
  have hq_le : q' ≤ (enc x).length := by
    have h1 : q' ≤ x.1.1.length := min_le_right _ _
    have h2 : x.1.1.length ≤ (enc x.1.1).length := length_le_enc _
    have h3 : (enc x.1.1).length ≤ (enc x).length := by rw [enc_pair x, enc_pair x.1]; omega
    omega
  have hm_le : m ≤ (enc x).length := by
    have h1 := length_le_enc x.2
    have h2 : (enc x.2).length ≤ (enc x).length := by rw [enc_pair x]; omega
    omega
  have hms : m.size ≤ (enc x).length := (size_le_self m).trans hm_le
  set S := (enc x).length + (enc jb).length
  have hbd := okDP_ite_size_bound q' m (dpStep x.1.1 x.1.2 m b jb)
  have h1 : q' ≤ S := hq_le.trans (by omega)
  have h2 : m ≤ S := hm_le.trans (by omega)
  have h3 : m.size ≤ S := hms.trans (by omega)
  simp only [dpStepP, G, eval_mul, eval_X, eval_add, eval_C, eval_one]
  have ha : 3 + m * (2 * m.size + 1) ≤ 3 + S * (2 * S + 1) := by nlinarith
  have hb : q' * (2 * (3 + m * (2 * m.size + 1)) + 1) ≤ S * (2 * (3 + S * (2 * S + 1)) + 1) :=
    Nat.mul_le_mul h1 (by omega)
  exact hbd.trans (le_trans hb (le_max_right _ _))

@[fun_prop] theorem Poly.subsetSumDPP_comp {qRf : α → List ℕ} {qf : α → ℕ} {bf : α → List ℕ}
    (hqR : Poly qRf) (hq : Poly qf) (hb : Poly bf) :
    Poly (fun a => subsetSumDPP (qRf a) (qf a) (bf a)) :=
  Poly.comp (f := fun p : (List ℕ × ℕ) × List ℕ => subsetSumDPP p.1.1 p.1.2 p.2)
    (g := fun a => ((qRf a, qf a), bf a))
    Poly.subsetSumDPP_raw (Poly.pair (Poly.pair hqR hq) hb)

@[fun_prop] theorem Poly.classifyHalf_comp {qf yf : α → ℕ} (hq : Poly qf) (hy : Poly yf) :
    Poly (fun a => classifyHalf (qf a) (yf a)) := by unfold classifyHalf; fun_prop

@[fun_prop] theorem Poly.classify_comp {qf vf : α → ℕ} (hq : Poly qf) (hv : Poly vf) :
    Poly (fun a => classify (qf a) (vf a)) := by unfold classify; fun_prop

@[fun_prop] theorem Poly.aReps_comp {qRf : α → List ℕ} {qf : α → ℕ} (hqR : Poly qRf) (hq : Poly qf) :
    Poly (fun a => aReps (qRf a) (qf a)) := by unfold aReps; fun_prop

theorem Poly.invCount_raw : Poly invCount := by
  unfold invCount
  have hinner : Poly (fun p : List ℕ × ℕ =>
      ((p.1.drop (p.2 + 1)).filter (fun y => decide (y < p.1.getD p.2 0))).length) := by
    have hflt := Poly.list_filter (f := fun (p : List ℕ × ℕ) (y : ℕ) => decide (y < p.1.getD p.2 0))
      (as := fun p => p.1.drop (p.2 + 1)) (by fun_prop) (by fun_prop)
    exact Poly.list_length_comp hflt
  exact Poly.list_sum_comp (Poly.list_map hinner Poly.list_indices)

@[fun_prop] theorem Poly.invCount_comp {Lf : α → List ℕ} (hL : Poly Lf) :
    Poly (fun a => invCount (Lf a)) := Poly.comp Poly.invCount_raw hL

@[fun_prop] theorem Poly.permSgn_comp {qf : α → ℕ} {Lf : α → List ℕ} (hq : Poly qf) (hL : Poly Lf) :
    Poly (fun a => permSgn (qf a) (Lf a)) := by unfold permSgn; fun_prop

theorem Poly.prodBts_raw : Poly (fun p : ℕ × List ℕ => prodBts p.1 p.2) := by
  unfold prodBts
  refine Poly.list_foldl_max (f := fun (z : ℕ × List ℕ) acc b => mulq z.1 acc b)
    (as := fun z => z.2) (b0 := fun _ => 1)
    (by fun_prop) (by fun_prop) (by fun_prop) X (fun z acc b => ?_)
  have hm : (mulq z.1 acc b).size ≤ z.1.size := Nat.size_le_size (mulq_le z.1 acc b)
  have hq : z.1.size ≤ (enc z).length := by rw [← enc_nat, enc_pair z]; omega
  rw [enc_nat, eval_X]
  omega

@[fun_prop] theorem Poly.prodBts_comp {qf : α → ℕ} {bf : α → List ℕ} (hq : Poly qf) (hb : Poly bf) :
    Poly (fun a => prodBts (qf a) (bf a)) :=
  Poly.comp (f := fun p : ℕ × List ℕ => prodBts p.1 p.2) (g := fun a => (qf a, bf a))
    Poly.prodBts_raw (Poly.pair hq hb)

@[fun_prop] theorem Poly.deltaAt_comp {qf : α → ℕ} {rf : α → List ℕ} {lff : α → Leaf} {jf : α → ℕ}
    (hq : Poly qf) (hr : Poly rf) (hlf : Poly lff) (hj : Poly jf) :
    Poly (fun a => deltaAt (qf a) (rf a) (lff a) (jf a)) := by unfold deltaAt; fun_prop

@[fun_prop] theorem Poly.leafCoeffU_comp {qf pf : α → ℕ} {lff : α → Leaf}
    (hq : Poly qf) (hp : Poly pf) (hlf : Poly lff) :
    Poly (fun a => leafCoeffU (qf a) (pf a) (lff a)) := by unfold leafCoeffU; fun_prop

abbrev T_cu := (ℕ × ℕ × List ℕ) × (ℕ × ℕ × ℕ) × Leaf

theorem Poly.leafCoeffCU_raw :
    Poly (fun p : T_cu => leafCoeffCU p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2) := by
  let fpIdx : T_cu → List ℕ := fun p => List.range p.2.2.2.1.length
  let fpRange : T_cu → List ℕ := fun p => (fpIdx p).map (· + 1)
  let fpB : T_cu → ℕ := fun p => prodBts p.1.1 p.2.2.2.2.2
  let fperm : T_cu → Bool := fun p => (fpRange p).all (fun i => p.2.2.2.1.any (· == i))
  let fj1 : T_cu → ℕ := fun p => p.2.2.2.1.findIdx (· == p.2.1.1)
  let fdC : T_cu → ℕ := fun p => p.2.1.2.1 - p.1.2.2.getD p.2.1.1 0
  let fdJ1 : T_cu → ℕ := fun p => deltaAt p.1.1 p.1.2.2 p.2.2 (fj1 p)
  let fs1 : T_cu → ℕ := fun p => permSgn p.1.1 p.2.2.2.1
  let fspB1 : T_cu → ℕ := fun p => mulq p.1.1 (fs1 p) (fpB p)
  let fcoeff1 : T_cu → ℕ := fun p =>
    if fdC p == fdJ1 p then 0 else if fdC p == 1 then fspB1 p else negq p.1.1 (fspB1 p)
  let fbr1 : T_cu → ℕ := fun p => mulq p.1.1 p.2.1.2.2 (fcoeff1 p)
  have hpIdx : Poly fpIdx := by dsimp only [fpIdx]; fun_prop
  have hpRange : Poly fpRange := Poly.list_map (by fun_prop) hpIdx
  have hpB : Poly fpB := Poly.prodBts_comp (by fun_prop) (by fun_prop)
  have hperm : Poly fperm := Poly.list_all (by fun_prop) hpRange
  have hj1 : Poly fj1 := by dsimp only [fj1]; fun_prop
  have hdC : Poly fdC := by dsimp only [fdC]; fun_prop
  have hdJ1 : Poly fdJ1 := Poly.deltaAt_comp (by fun_prop) (by fun_prop) (by fun_prop) hj1
  have hspB1 : Poly fspB1 := Poly.mulq_comp (by fun_prop) (Poly.permSgn_comp (by fun_prop) (by fun_prop)) hpB
  have hcoeff1 : Poly fcoeff1 :=
    Poly.ite (Poly.nat_beq_comp hdC hdJ1) (OAI.MetricKMedian.Binary.Automatic.Poly.const 0)
      (Poly.ite (Poly.nat_beq_comp hdC (OAI.MetricKMedian.Binary.Automatic.Poly.const 1))
        hspB1 (Poly.negq_comp (by fun_prop) hspB1))
  have hbr1 : Poly fbr1 := Poly.mulq_comp (by fun_prop) (by fun_prop) hcoeff1
  let fj0 : T_cu → ℕ := fun p => p.2.2.2.1.findIdx (· == 0)
  let flbls0 : T_cu → List ℕ := fun p =>
    (fpIdx p).map (fun idx => if idx == fj0 p then p.2.1.1 else p.2.2.2.1.getD idx 0)
  let fperm0 : T_cu → Bool := fun p => (fpRange p).all (fun i => (flbls0 p).any (· == i))
  let fbr2 : T_cu → ℕ := fun p =>
    if fperm0 p then negq p.1.1 (mulq p.1.1 p.2.1.2.2 (mulq p.1.1 (permSgn p.1.1 (flbls0 p)) (fpB p))) else 0
  have hj0 : Poly fj0 := by dsimp only [fj0]; fun_prop
  have hlbls0 : Poly flbls0 := by
    have hel : Poly (fun q : T_cu × ℕ => if q.2 == fj0 q.1 then q.1.2.1.1 else q.1.2.2.2.1.getD q.2 0) :=
      Poly.ite (Poly.nat_beq_comp Poly.snd (Poly.comp hj0 Poly.fst)) (by fun_prop) (by fun_prop)
    exact Poly.list_map hel hpIdx
  have hperm0 : Poly fperm0 := by
    have hin : Poly (fun q : T_cu × ℕ => (flbls0 q.1).any (· == q.2)) :=
      Poly.list_any (by fun_prop) (Poly.comp hlbls0 Poly.fst)
    exact Poly.list_all hin hpRange
  have hbr2 : Poly fbr2 :=
    Poly.ite hperm0
      (Poly.negq_comp (by fun_prop) (Poly.mulq_comp (by fun_prop) (by fun_prop)
        (Poly.mulq_comp (by fun_prop) (Poly.permSgn_comp (by fun_prop) hlbls0) hpB)))
      (OAI.MetricKMedian.Binary.Automatic.Poly.const 0)
  let fflt : T_cu → List ℕ := fun p => (fpRange p).filter (fun x => !(x == p.2.1.1))
  let fcond3 : T_cu → Bool := fun p =>
    p.2.2.2.1.all (fun x => (1 ≤ x) && (x ≤ p.1.2.1) && !(x == p.2.1.1)) &&
    (fflt p).all (fun x => p.2.2.2.1.any (· == x))
  have hflt : Poly fflt := Poly.list_filter (by fun_prop) hpRange
  have hcond3 : Poly fcond3 := by
    have ha : Poly (fun p : T_cu => p.2.2.2.1.all (fun x => (1 ≤ x) && (x ≤ p.1.2.1) && !(x == p.2.1.1))) := by fun_prop
    have hb : Poly (fun p : T_cu => (fflt p).all (fun x => p.2.2.2.1.any (· == x))) :=
      Poly.list_all (by fun_prop) hflt
    exact Poly.bool_and_comp ha hb
  let fj2 : T_cu → ℕ := fun p =>
    (fpIdx p).findIdx (fun a => (fpIdx p).any (fun b => (a < b) && (p.2.2.2.1.getD a 0 == p.2.2.2.1.getD b 0)))
  let fk2 : T_cu → ℕ := fun p =>
    (fpIdx p).findIdx (fun b => (fj2 p < b) && (p.2.2.2.1.getD (fj2 p) 0 == p.2.2.2.1.getD b 0))
  let flbls2 : T_cu → List ℕ := fun p =>
    (fpIdx p).map (fun idx => if idx == fj2 p then p.2.1.1 else p.2.2.2.1.getD idx 0)
  let fdJ2 : T_cu → ℕ := fun p => deltaAt p.1.1 p.1.2.2 p.2.2 (fj2 p)
  let fdK2 : T_cu → ℕ := fun p => deltaAt p.1.1 p.1.2.2 p.2.2 (fk2 p)
  let fspB2 : T_cu → ℕ := fun p => mulq p.1.1 (permSgn p.1.1 (flbls2 p)) (fpB p)
  let fcoeff2 : T_cu → ℕ := fun p =>
    if fdJ2 p == fdK2 p then 0 else if fdJ2 p == 1 then negq p.1.1 (fspB2 p) else fspB2 p
  let fbr3 : T_cu → ℕ := fun p => mulq p.1.1 p.2.1.2.2 (fcoeff2 p)
  have hj2 : Poly fj2 := by
    have hinner : Poly (fun q : T_cu × ℕ =>
        (fpIdx q.1).any (fun b => (q.2 < b) && (q.1.2.2.2.1.getD q.2 0 == q.1.2.2.2.1.getD b 0))) := by
      have hin : Poly (fun r : (T_cu × ℕ) × ℕ =>
          (r.1.2 < r.2) && (r.1.1.2.2.2.1.getD r.1.2 0 == r.1.1.2.2.2.1.getD r.2 0)) := by fun_prop
      exact Poly.list_any hin (Poly.comp hpIdx Poly.fst)
    exact Poly.list_findIdx hinner hpIdx
  have hk2 : Poly fk2 := by
    have hin : Poly (fun q : T_cu × ℕ =>
        (fj2 q.1 < q.2) && (q.1.2.2.2.1.getD (fj2 q.1) 0 == q.1.2.2.2.1.getD q.2 0)) :=
      Poly.bool_and_comp (Poly.nat_lt_comp (Poly.comp hj2 Poly.fst) Poly.snd)
        (Poly.nat_beq_comp (Poly.list_getD_var (by fun_prop) (Poly.comp hj2 Poly.fst) (OAI.MetricKMedian.Binary.Automatic.Poly.const 0)) (by fun_prop))
    exact Poly.list_findIdx hin hpIdx
  have hlbls2 : Poly flbls2 := by
    have hel : Poly (fun q : T_cu × ℕ => if q.2 == fj2 q.1 then q.1.2.1.1 else q.1.2.2.2.1.getD q.2 0) :=
      Poly.ite (Poly.nat_beq_comp Poly.snd (Poly.comp hj2 Poly.fst)) (by fun_prop) (by fun_prop)
    exact Poly.list_map hel hpIdx
  have hdJ2 : Poly fdJ2 := Poly.deltaAt_comp (by fun_prop) (by fun_prop) (by fun_prop) hj2
  have hdK2 : Poly fdK2 := Poly.deltaAt_comp (by fun_prop) (by fun_prop) (by fun_prop) hk2
  have hspB2 : Poly fspB2 := Poly.mulq_comp (by fun_prop) (Poly.permSgn_comp (by fun_prop) hlbls2) hpB
  have hcoeff2 : Poly fcoeff2 :=
    Poly.ite (Poly.nat_beq_comp hdJ2 hdK2) (OAI.MetricKMedian.Binary.Automatic.Poly.const 0)
      (Poly.ite (Poly.nat_beq_comp hdJ2 (OAI.MetricKMedian.Binary.Automatic.Poly.const 1))
        (Poly.negq_comp (by fun_prop) hspB2) hspB2)
  have hbr3 : Poly fbr3 := Poly.mulq_comp (by fun_prop) (by fun_prop) hcoeff2
  let finner3 : T_cu → ℕ := fun p =>
    if fperm p then fbr1 p
    else if p.2.2.2.1.any (· == 0) then fbr2 p
    else if fcond3 p then fbr3 p else 0
  have hinner3 : Poly finner3 :=
    Poly.ite hperm hbr1
      (Poly.ite (by fun_prop) hbr2
        (Poly.ite hcond3 hbr3 (OAI.MetricKMedian.Binary.Automatic.Poly.const 0)))
  have hnotlen : Poly (fun p : T_cu => !(p.2.2.2.1.length == p.1.2.1)) := by fun_prop
  have hi0 : Poly (fun p : T_cu => p.2.1.1 == 0) := by fun_prop
  exact Poly.ite hi0 (by fun_prop)
    (Poly.ite hnotlen (OAI.MetricKMedian.Binary.Automatic.Poly.const 0) hinner3)

@[fun_prop] theorem Poly.leafCoeffCU_comp {qf pf : α → ℕ} {rf : α → List ℕ}
    {iSf cPf cBf : α → ℕ} {lff : α → Leaf}
    (hq : Poly qf) (hp : Poly pf) (hr : Poly rf) (hiS : Poly iSf) (hcP : Poly cPf)
    (hcB : Poly cBf) (hlf : Poly lff) :
    Poly (fun a => leafCoeffCU (qf a) (pf a) (rf a) (iSf a) (cPf a) (cBf a) (lff a)) :=
  Poly.comp (f := fun p : T_cu => leafCoeffCU p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2)
    (g := fun a => ((qf a, pf a, rf a), (iSf a, cPf a, cBf a), lff a))
    Poly.leafCoeffCU_raw
    (Poly.pair (Poly.pair hq (Poly.pair hp hr)) (Poly.pair (Poly.pair hiS (Poly.pair hcP hcB)) hlf))

abbrev T_rc1 := (List ℕ × ℕ × ℕ × ℕ × List Node) × List ℕ

theorem Poly.redChunkP_newVec_raw :
    Poly (fun p : T_rc1 =>
      let aR := p.1.1
      let q := p.1.2.1
      let p' := p.1.2.2.1
      let D := p.1.2.2.2.1
      let chunk := p.1.2.2.2.2
      let alpha := p.2
      let cRange := aR.take chunk.length
      let dRange := aR.take D
      let pRange := (aR.take p').map (· + 1)
      pRange.flatMap (fun i =>
        let terms := (cRange.filter (fun idx =>
          let a := alpha.getD idx 0
          !(a == 0) && ((classify q a).1 == i))).map (fun idx =>
          let a := alpha.getD idx 0
          let bt := (classify q a).2
          smul q bt (chunk.getD idx ([], [])).1)
        vsum q dRange terms)) := by
  let fflt : T_rc1 × ℕ → List ℕ := fun q =>
    (q.1.1.1.take q.1.1.2.2.2.2.length).filter (fun idx =>
      let a := q.1.2.getD idx 0
      !(a == 0) && ((classify q.1.1.2.1 a).1 == q.2))
  have hflt : Poly fflt := Poly.list_filter (by fun_prop) (by fun_prop)
  let fterms : T_rc1 × ℕ → List (List ℕ) := fun q =>
    (fflt q).map (fun idx =>
      let a := q.1.2.getD idx 0
      let bt := (classify q.1.1.2.1 a).2
      smul q.1.1.2.1 bt (q.1.1.2.2.2.2.getD idx ([], [])).1)
  have hterms : Poly fterms := Poly.list_map (by fun_prop) hflt
  have hv : Poly (fun q : T_rc1 × ℕ =>
      vsum q.1.1.2.1 (q.1.1.1.take q.1.1.2.2.2.1) (fterms q)) :=
    Poly.vsum_comp (by fun_prop) (by fun_prop) hterms
  exact Poly.list_flatMap hv (by fun_prop)

abbrev T_rc2 := (List ℕ × ℕ × List Node) × List ℕ

theorem Poly.redChunkP_newLeaves_raw :
    Poly (fun p : T_rc2 =>
      let aR := p.1.1
      let q := p.1.2.1
      let chunk := p.1.2.2
      let alpha := p.2
      let cRange := aR.take chunk.length
      cRange.flatMap (fun idx =>
        let a := alpha.getD idx 0
        if a == 0 then []
        else
          let cb := classify q a
          (chunk.getD idx ([], [])).2.map (fun lf =>
            (lf.1, cb.1 :: lf.2.1, a :: lf.2.2.1, cb.2 :: lf.2.2.2)))) := by
  let fmap : T_rc2 × ℕ → List Leaf := fun q =>
    let a := q.1.2.getD q.2 0
    let cb := classify q.1.1.2.1 a
    (q.1.1.2.2.getD q.2 ([], [])).2.map (fun lf =>
      (lf.1, cb.1 :: lf.2.1, a :: lf.2.2.1, cb.2 :: lf.2.2.2))
  have hmap : Poly fmap := by
    have hel : Poly (fun r : (T_rc2 × ℕ) × Leaf =>
        let a := r.1.1.2.getD r.1.2 0
        let cb := classify r.1.1.1.2.1 a
        (r.2.1, cb.1 :: r.2.2.1, a :: r.2.2.2.1, cb.2 :: r.2.2.2.2)) := by fun_prop
    exact Poly.list_map hel (by fun_prop)
  have hbody : Poly (fun q : T_rc2 × ℕ =>
      if q.1.2.getD q.2 0 == 0 then [] else fmap q) :=
    Poly.ite (by fun_prop) (OAI.MetricKMedian.Binary.Automatic.Poly.const []) hmap
  exact Poly.list_flatMap hbody (by fun_prop)

abbrev T_rc := (List ℕ × List ℕ) × (ℕ × ℕ × ℕ × List ℕ × List Node)

theorem Poly.redChunkP_raw :
    Poly (fun p : T_rc => redChunkP p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  let falpha : T_rc → List ℕ := fun p =>
    findANontrivDepP p.1.1 p.1.2 p.2.1 p.2.2.2.1 (p.2.2.2.2.2.map Prod.fst) p.2.2.2.2.1
  have halpha : Poly falpha := by dsimp only [falpha]; fun_prop
  have hnv : Poly (fun p : T_rc =>
      let aR := p.1.1
      let q := p.2.1
      let p' := p.2.2.1
      let D := p.2.2.2.1
      let chunk := p.2.2.2.2.2
      let alpha := falpha p
      let cRange := aR.take chunk.length
      let dRange := aR.take D
      let pRange := (aR.take p').map (· + 1)
      pRange.flatMap (fun i =>
        let terms := (cRange.filter (fun idx =>
          let a := alpha.getD idx 0
          !(a == 0) && ((classify q a).1 == i))).map (fun idx =>
          let a := alpha.getD idx 0
          let bt := (classify q a).2
          smul q bt (chunk.getD idx ([], [])).1)
        vsum q dRange terms)) :=
    Poly.comp
      (g := fun p : T_rc => ((p.1.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.2), falpha p))
      Poly.redChunkP_newVec_raw
      (Poly.pair (Poly.pair (by fun_prop) (Poly.pair (by fun_prop) (Poly.pair (by fun_prop) (Poly.pair (by fun_prop) (by fun_prop))))) halpha)
  have hnl : Poly (fun p : T_rc =>
      let aR := p.1.1
      let q := p.2.1
      let chunk := p.2.2.2.2.2
      let alpha := falpha p
      let cRange := aR.take chunk.length
      cRange.flatMap (fun idx =>
        let a := alpha.getD idx 0
        if a == 0 then []
        else
          let cb := classify q a
          (chunk.getD idx ([], [])).2.map (fun lf =>
            (lf.1, cb.1 :: lf.2.1, a :: lf.2.2.1, cb.2 :: lf.2.2.2)))) :=
    Poly.comp
      (g := fun p : T_rc => ((p.1.1, p.2.1, p.2.2.2.2.2), falpha p))
      Poly.redChunkP_newLeaves_raw
      (Poly.pair (Poly.pair (by fun_prop) (Poly.pair (by fun_prop) (by fun_prop))) halpha)
  exact Poly.pair hnv hnl

@[fun_prop] theorem Poly.redChunkP_comp {aR qR : α → List ℕ} {qf pf Df : α → ℕ}
    {rf : α → List ℕ} {cf : α → List Node}
    (haR : Poly aR) (hqR : Poly qR) (hq : Poly qf) (hp : Poly pf) (hD : Poly Df)
    (hr : Poly rf) (hc : Poly cf) :
    Poly (fun a => redChunkP (aR a) (qR a) (qf a) (pf a) (Df a) (rf a) (cf a)) :=
  Poly.comp (f := fun p : T_rc => redChunkP p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    (g := fun a => ((aR a, qR a), (qf a, pf a, Df a, rf a, cf a)))
    Poly.redChunkP_raw
    (Poly.pair (Poly.pair haR hqR) (Poly.pair hq (Poly.pair hp (Poly.pair hD (Poly.pair hr hc)))))

theorem okNodes_size_bound (L q p : ℕ) (nodes : List Node) (hok : okNodes L q p nodes = true) :
    (enc nodes).length ≤
      2 * ((L * L) * (2 * (2 * q.size + 1)) +
        L * (2 * (2 * L.size + 2 * (p * (2 * p.size + 1)) + 3 * (p * (2 * q.size + 1)) + 5) + 1) +
        2 * L) + L := by
  unfold okNodes at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  rcases hok with ⟨⟨⟨hnlen, hsum1⟩, hsum2⟩, hall⟩
  set C_lf := 2 * L.size + 2 * (p * (2 * p.size + 1)) + 3 * (p * (2 * q.size + 1)) + 5
  have hlf_le : ∀ nd ∈ nodes, ∀ lf ∈ nd.2, (enc lf).length ≤ C_lf := by
    intro nd hnd lf hlf
    have hnd' := (hall nd hnd).2 lf hlf
    rcases hnd' with ⟨⟨⟨⟨⟨⟨hl1, hl21⟩, ha21⟩, hl221⟩, ha221⟩, hl222⟩, ha222⟩
    have h1 := enc_list_nat_bound_q lf.2.1 p p hl21 ha21
    have h2 := enc_list_nat_bound_q lf.2.2.1 p q hl221 ha221
    have h3 := enc_list_nat_bound_q lf.2.2.2 p q hl222 ha222
    have h0 : (enc lf.1).length ≤ L.size := by rw [enc_nat]; exact Nat.size_le_size hl1
    rw [enc_pair lf, enc_pair lf.2, enc_pair lf.2.2]
    dsimp only [C_lf]
    omega
  have hnd_le : ∀ nd ∈ nodes,
      (enc nd).length ≤
        (2 * (nd.1.length * (2 * q.size + 1)) + 1) + (2 * (nd.2.length * C_lf) + nd.2.length) := by
    intro nd hnd
    have hnd' := hall nd hnd
    have h1 : (enc nd.1).length ≤ nd.1.length * (2 * q.size + 1) :=
      enc_list_nat_bound_q nd.1 nd.1.length q le_rfl hnd'.1.1.2
    have h2 : (enc nd.2).length ≤ 2 * (nd.2.length * C_lf) + nd.2.length := by
      rw [enc_list_sum_eq]
      have hmap : (nd.2.map (fun lf => (enc lf).length)).sum ≤ nd.2.length * C_lf := by
        have : ∀ m ∈ nd.2.map (fun lf => (enc lf).length), m ≤ C_lf := by
          intro m hm; obtain ⟨lf, hlf, rfl⟩ := List.mem_map.1 hm; exact hlf_le nd hnd lf hlf
        calc (nd.2.map (fun lf => (enc lf).length)).sum
            ≤ (nd.2.map (fun lf => (enc lf).length)).length * C_lf := List.sum_le_card_nsmul _ _ this
          _ = nd.2.length * C_lf := by simp
      omega
    rw [enc_pair]
    omega
  rw [enc_list_sum_eq]
  have hmapN : (nodes.map (fun nd => (enc nd).length)).sum ≤
      (nodes.map (fun nd => nd.1.length * (2 * (2 * q.size + 1)) + nd.2.length * (2 * C_lf + 1) + 2)).sum := by
    clear * - hnd_le
    induction nodes with
    | nil => simp
    | cons nd ns ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := hnd_le nd List.mem_cons_self
      have h2 := ih (fun nd' hnd' => hnd_le nd' (List.mem_cons_of_mem _ hnd'))
      have hlin : 2 * (nd.1.length * (2 * q.size + 1)) + 1 + (2 * (nd.2.length * C_lf) + nd.2.length) ≤
          nd.1.length * (2 * (2 * q.size + 1)) + nd.2.length * (2 * C_lf + 1) + 2 := by
        calc 2 * (nd.1.length * (2 * q.size + 1)) + 1 + (2 * (nd.2.length * C_lf) + nd.2.length)
            = nd.1.length * (2 * (2 * q.size + 1)) + nd.2.length * (2 * C_lf + 1) + 1 := by ring
          _ ≤ _ := by omega
      omega
  have hsum_split : (nodes.map (fun nd => nd.1.length * (2 * (2 * q.size + 1)) + nd.2.length * (2 * C_lf + 1) + 2)).sum =
      (nodes.map (fun nd => nd.1.length)).sum * (2 * (2 * q.size + 1)) +
      (nodes.map (fun nd => nd.2.length)).sum * (2 * C_lf + 1) + 2 * nodes.length := by
    clear * -
    induction nodes with
    | nil => simp
    | cons nd ns ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
  rw [hsum_split] at hmapN
  have hm1 : (nodes.map (fun nd => nd.1.length)).sum * (2 * (2 * q.size + 1)) ≤
      (L * L) * (2 * (2 * q.size + 1)) := Nat.mul_le_mul_right _ hsum1
  have hm2 : (nodes.map (fun nd => nd.2.length)).sum * (2 * C_lf + 1) ≤
      L * (2 * C_lf + 1) := Nat.mul_le_mul_right _ hsum2
  omega

abbrev T_rs := (((List ℕ × List ℕ) × (ℕ × ℕ × ℕ × List ℕ × List (List ℕ))) × (List Node × ℕ)) × ℕ

theorem Poly.redStepNodeP_raw :
    Poly (fun y : T_rs =>
      redStepNodeP y.1.1.1.1 y.1.1.1.2 y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2.2.1 y.1.1.1.1.length y.1.2 y.2) := by
  let fchunkSz : T_rs → ℕ := fun y => y.1.2.2 + (y.1.1.2.2.1 + 1)
  let fnumChunks : T_rs → ℕ := fun y => if fchunkSz y == 0 then 0 else y.1.2.1.length / fchunkSz y
  let fnextNodes : T_rs → List Node := fun y =>
    (y.1.1.1.1.take (fnumChunks y)).map (fun c =>
      redChunkP y.1.1.1.1 y.1.1.1.2 y.1.1.2.1 y.1.1.2.2.1 y.1.2.2 y.1.1.2.2.2.2.1
        ((y.1.2.1.drop (c * fchunkSz y)).take (fchunkSz y)))
  let fnextD : T_rs → ℕ := fun y => y.1.2.2 * y.1.1.2.2.1
  have hchunkSz : Poly fchunkSz := by dsimp only [fchunkSz]; fun_prop
  have hnumChunks : Poly fnumChunks := by
    dsimp only [fnumChunks]
    exact Poly.ite (Poly.nat_beq_comp hchunkSz (OAI.MetricKMedian.Binary.Automatic.Poly.const 0))
      (OAI.MetricKMedian.Binary.Automatic.Poly.const 0)
      (Poly.nat_div_comp (by fun_prop) hchunkSz)
  have hnextNodes : Poly fnextNodes := by
    have hc : Poly (fun q : T_rs × ℕ =>
        redChunkP q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2.1 q.1.1.1.2.2.1 q.1.1.2.2 q.1.1.1.2.2.2.2.1
          ((q.1.1.2.1.drop (q.2 * fchunkSz q.1)).take (fchunkSz q.1))) :=
      Poly.redChunkP_comp (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop) (by fun_prop)
        (Poly.list_take_comp (Poly.list_drop_comp (by fun_prop) (Poly.nat_mul_comp Poly.snd (Poly.comp hchunkSz Poly.fst)))
          (Poly.comp hchunkSz Poly.fst))
    exact Poly.list_map hc (Poly.list_take_comp (by fun_prop) hnumChunks)
  have hnextD : Poly fnextD := by dsimp only [fnextD]; fun_prop
  have hok : Poly (fun y : T_rs =>
      okNodes (min y.1.1.1.1.length y.1.1.1.1.length) y.1.1.2.1 (min y.1.1.2.2.1 y.1.1.1.1.length) (fnextNodes y) &&
      (fnextD y ≤ min y.1.1.1.1.length y.1.1.1.1.length)) := by
    have h1 : Poly (fun y : T_rs =>
        okNodes (min y.1.1.1.1.length y.1.1.1.1.length) y.1.1.2.1 (min y.1.1.2.2.1 y.1.1.1.1.length) (fnextNodes y)) := by
      have : ∀ (f : T_rs → List Node), Poly f →
          Poly (fun y : T_rs => okNodes (min y.1.1.1.1.length y.1.1.1.1.length) y.1.1.2.1 (min y.1.1.2.2.1 y.1.1.1.1.length) (f y)) := by
        intro f hf; unfold okNodes; fun_prop
      exact this fnextNodes hnextNodes
    exact Poly.bool_and_comp h1 (Poly.nat_le_comp hnextD (by fun_prop))
  unfold redStepNodeP
  exact Poly.ite hok (Poly.pair hnextNodes hnextD) (OAI.MetricKMedian.Binary.Automatic.Poly.const ([], 0))

theorem Poly.buildReducibleP_raw :
    Poly (fun p : (List ℕ × List ℕ) × (ℕ × ℕ × ℕ × List ℕ × List (List ℕ)) =>
      buildReducibleP p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  let ffinal : (List ℕ × List ℕ) × (ℕ × ℕ × ℕ × List ℕ × List (List ℕ)) → List Node × ℕ := fun x =>
    let initNodes : List Node := (x.1.1.take x.2.2.2.2.2.length).map (fun idx => (x.2.2.2.2.2.getD idx [], [(idx, [], [], [])]))
    (x.1.1.take x.2.2.1).foldl
      (redStepNodeP x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2.2.1 x.1.1.length) (initNodes, x.2.2.2.1)
  have hfinal : Poly ffinal := by
    let G : Polynomial ℕ :=
      C 2 * (C 2 * ((X * X) * (C 2 * (C 2 * X + 1)) +
        X * (C 2 * (C 2 * X + C 2 * (X * (C 2 * X + 1)) + C 3 * (X * (C 2 * X + 1)) + C 5) + 1) +
        C 2 * X) + X) + C 1 + X
    have hinit : Poly (fun x : (List ℕ × List ℕ) × (ℕ × ℕ × ℕ × List ℕ × List (List ℕ)) =>
        ((x.1.1.take x.2.2.2.2.2.length).map (fun idx =>
          (x.2.2.2.2.2.getD idx [], [(idx, ([] : List ℕ), ([] : List ℕ), ([] : List ℕ))])), x.2.2.2.1)) := by
      have hm : Poly (fun x : (List ℕ × List ℕ) × (ℕ × ℕ × ℕ × List ℕ × List (List ℕ)) =>
          (x.1.1.take x.2.2.2.2.2.length).map (fun idx =>
            (x.2.2.2.2.2.getD idx [], [(idx, ([] : List ℕ), ([] : List ℕ), ([] : List ℕ))]))) := by
        fun_prop
      exact Poly.pair hm (by fun_prop)
    refine Poly.list_foldl_max Poly.redStepNodeP_raw (by fun_prop) hinit G (fun x b s => ?_)
    set L' := min x.1.1.length x.1.1.length
    set p' := min x.2.2.1 x.1.1.length
    set q := x.2.1
    have hL_eq : L' = x.1.1.length := min_self _
    have hL_le : L' ≤ (enc x).length := by
      rw [hL_eq]
      have h1 := length_le_enc x.1.1
      have h2 : (enc x.1.1).length ≤ (enc x).length := by rw [enc_pair x, enc_pair x.1]; omega
      omega
    have hp_le : p' ≤ (enc x).length := (min_le_right _ _).trans (by rw [← hL_eq]; exact hL_le)
    have hq_le : q.size ≤ (enc x).length := by
      rw [← enc_nat]; dsimp only [q]; rw [enc_pair x, enc_pair x.2]; omega
    have hLs : L'.size ≤ (enc x).length := (size_le_self L').trans hL_le
    have hps : p'.size ≤ (enc x).length := (size_le_self p').trans hp_le
    set S := (enc x).length + (enc s).length
    have h1 : L' ≤ S := hL_le.trans (by omega)
    have h2 : p' ≤ S := hp_le.trans (by omega)
    have h3 : L'.size ≤ S := hLs.trans (by omega)
    have h4 : p'.size ≤ S := hps.trans (by omega)
    have h5 : q.size ≤ S := hq_le.trans (by omega)
    have hcsz : (b.2 + (x.2.2.1 + 1) == 0) = false := by simp
    simp only [redStepNodeP, hcsz, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hok
    · rw [Bool.and_eq_true, decide_eq_true_eq] at hok
      have hnd := okNodes_size_bound L' q p' _ hok.1
      have hd_s : (enc (b.2 * x.2.2.1)).length ≤ L'.size := by rw [enc_nat]; exact Nat.size_le_size hok.2
      rw [enc_pair]
      simp only [G, eval_add, eval_mul, eval_C, eval_X, eval_one]
      have ha0 : L' * L' ≤ S * S := Nat.mul_le_mul h1 h1
      have ha1 : (L' * L') * (2 * (2 * q.size + 1)) ≤ (S * S) * (2 * (2 * S + 1)) := Nat.mul_le_mul ha0 (by omega)
      have ha2 : p' * (2 * p'.size + 1) ≤ S * (2 * S + 1) := Nat.mul_le_mul h2 (by omega)
      have ha3 : p' * (2 * q.size + 1) ≤ S * (2 * S + 1) := Nat.mul_le_mul h2 (by omega)
      have ha4 : L' * (2 * (2 * L'.size + 2 * (p' * (2 * p'.size + 1)) + 3 * (p' * (2 * q.size + 1)) + 5) + 1) ≤
          S * (2 * (2 * S + 2 * (S * (2 * S + 1)) + 3 * (S * (2 * S + 1)) + 5) + 1) :=
        Nat.mul_le_mul h1 (by omega)
      have hb := hnd.trans (by
        have : 2 * (L' * L' * (2 * (2 * q.size + 1)) +
            L' * (2 * (2 * L'.size + 2 * (p' * (2 * p'.size + 1)) + 3 * (p' * (2 * q.size + 1)) + 5) + 1) +
            2 * L') + L' ≤
            2 * ((S * S) * (2 * (2 * S + 1)) +
              S * (2 * (2 * S + 2 * (S * (2 * S + 1)) + 3 * (S * (2 * S + 1)) + 5) + 1) + 2 * S) + S := by omega
        exact this)
      have hc : (enc (b.2 * x.2.2.1)).length ≤ S := hd_s.trans h3
      refine le_trans ?_ (le_max_right _ _)
      omega
    · have hnil : (enc (([] : List Node), (0 : ℕ))).length = 1 := by rw [enc_pair]; rfl
      rw [hnil]
      simp only [G, eval_add, eval_mul, eval_C, eval_X, eval_one]
      exact (by omega : 1 ≤ _).trans (le_max_right _ _)
  let fleaves : (List ℕ × List ℕ) × (ℕ × ℕ × ℕ × List ℕ × List (List ℕ)) → List Leaf := fun x =>
    ((ffinal x).1.getD 0 ([], [])).2
  have hleaves : Poly fleaves :=
    Poly.comp Poly.snd (Poly.list_getD_var (Poly.comp Poly.fst hfinal)
      (OAI.MetricKMedian.Binary.Automatic.Poly.const 0)
      (OAI.MetricKMedian.Binary.Automatic.Poly.const ([], [])))
  have hu : Poly (fun x : (List ℕ × List ℕ) × (ℕ × ℕ × ℕ × List ℕ × List (List ℕ)) =>
      (fleaves x).foldl (fun acc lf =>
        let nxt := vadd x.2.1 acc (smul x.2.1 (leafCoeffU x.2.1 x.2.2.1 lf) (x.2.2.2.2.2.getD lf.1 []))
        if (nxt.length ≤ x.1.1.length) && nxt.all (· ≤ x.2.1) then nxt else [])
        (vzero (x.1.1.take x.2.2.2.1))) := by
    let fnxt : (((List ℕ × List ℕ) × (ℕ × ℕ × ℕ × List ℕ × List (List ℕ))) × List ℕ) × Leaf → List ℕ := fun y =>
      vadd y.1.1.2.1 y.1.2 (smul y.1.1.2.1 (leafCoeffU y.1.1.2.1 y.1.1.2.2.1 y.2) (y.1.1.2.2.2.2.2.getD y.2.1 []))
    have hnxt : Poly fnxt := by
      have hlc : Poly (fun y : (((List ℕ × List ℕ) × (ℕ × ℕ × ℕ × List ℕ × List (List ℕ))) × List ℕ) × Leaf =>
          leafCoeffU y.1.1.2.1 y.1.1.2.2.1 y.2) :=
        Poly.leafCoeffU_comp (by fun_prop) (by fun_prop) (by fun_prop)
      exact Poly.vadd_comp (by fun_prop) (by fun_prop) (Poly.smul_comp (by fun_prop) hlc (by fun_prop))
    have hstep : Poly (fun y : (((List ℕ × List ℕ) × (ℕ × ℕ × ℕ × List ℕ × List (List ℕ))) × List ℕ) × Leaf =>
        if ((fnxt y).length ≤ y.1.1.1.1.length) && (fnxt y).all (· ≤ y.1.1.2.1) then fnxt y else []) := by
      have ha : Poly (fun y : _ => decide ((fnxt y).length ≤ y.1.1.1.1.length)) :=
        Poly.nat_le_comp (Poly.list_length_comp hnxt) (by fun_prop)
      have hb : Poly (fun y : _ => (fnxt y).all (· ≤ y.1.1.2.1)) := Poly.list_all (by fun_prop) hnxt
      exact Poly.ite (Poly.bool_and_comp ha hb) hnxt (OAI.MetricKMedian.Binary.Automatic.Poly.const [])
    refine Poly.list_foldl_max hstep hleaves (by fun_prop) (X * (C 2 * X + 1)) (fun x acc lf => ?_)
    dsimp only
    split_ifs with hok
    · rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
      set nxt := vadd x.2.1 acc (smul x.2.1 (leafCoeffU x.2.1 x.2.2.1 lf) (x.2.2.2.2.2.getD lf.1 []))
      have hL_le : x.1.1.length ≤ (enc x).length := by
        have h1 := length_le_enc x.1.1
        have h2 : (enc x.1.1).length ≤ (enc x).length := by rw [enc_pair x, enc_pair x.1]; omega
        omega
      have hq_le : x.2.1.size ≤ (enc x).length := by
        rw [← enc_nat, enc_pair x, enc_pair x.2]; omega
      have hbd := enc_list_nat_bound_q nxt x.1.1.length x.2.1 hok.1 (fun a ha => by simpa using hok.2 a ha)
      set S := (enc x).length + (enc lf).length
      have h1 : x.1.1.length ≤ S := hL_le.trans (by omega)
      have h2 : x.2.1.size ≤ S := hq_le.trans (by omega)
      have h3 : x.1.1.length * (2 * x.2.1.size + 1) ≤ S * (2 * S + 1) := Nat.mul_le_mul h1 (by omega)
      simp only [eval_mul, eval_X, eval_add, eval_C, eval_one]
      exact hbd.trans (le_trans h3 (le_max_right _ _))
    · have : (enc ([] : List ℕ)).length = 0 := rfl
      rw [this]; omega
  exact Poly.pair hu hleaves

@[fun_prop] theorem Poly.buildReducibleP_comp {aR qR : α → List ℕ} {qf pf d'f : α → ℕ}
    {rf : α → List ℕ} {Vf : α → List (List ℕ)}
    (haR : Poly aR) (hqR : Poly qR) (hq : Poly qf) (hp : Poly pf) (hd' : Poly d'f)
    (hr : Poly rf) (hV : Poly Vf) :
    Poly (fun a => buildReducibleP (aR a) (qR a) (qf a) (pf a) (d'f a) (rf a) (Vf a)) :=
  Poly.comp (f := fun p : (List ℕ × List ℕ) × (ℕ × ℕ × ℕ × List ℕ × List (List ℕ)) =>
      buildReducibleP p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    (g := fun a => ((aR a, qR a), (qf a, pf a, d'f a, rf a, Vf a)))
    Poly.buildReducibleP_raw
    (Poly.pair (Poly.pair haR hqR) (Poly.pair hq (Poly.pair hp (Poly.pair hd' (Poly.pair hr hV)))))

abbrev T_szs := (List ℕ × List ℕ) × (ℕ × ℕ × List (List ℕ))
abbrev T_szs2 := T_szs × List Node × List ℕ

theorem Poly.signedZeroSumP_raw :
    Poly (fun p : T_szs => signedZeroSumP p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) := by
  let fp : T_szs → ℕ := fun p => (p.2.1 + 3) / 4 - 1
  let freps : T_szs → List ℕ := fun p => aReps p.1.2 p.2.1
  let fbsz : T_szs → ℕ := fun p => p.2.2.2.length / (p.2.2.1 + 1)
  have hp : Poly fp := by dsimp only [fp]; fun_prop
  have hreps : Poly freps := by dsimp only [freps]; fun_prop
  have hbsz : Poly fbsz := by dsimp only [fbsz]; fun_prop
  let fbatches : T_szs → List Node := fun p =>
    (p.1.1.take (p.2.2.1 + 1)).map (fun b =>
      let Vb := (p.2.2.2.drop (b * fbsz p)).take (fbsz p)
      buildReducibleP p.1.1 p.1.2 p.2.1 (fp p) p.2.2.1 (freps p) Vb)
  have hbatches : Poly fbatches := by
    have hb : Poly (fun q : T_szs × ℕ =>
        buildReducibleP q.1.1.1 q.1.1.2 q.1.2.1 (fp q.1) q.1.2.2.1 (freps q.1)
          ((q.1.2.2.2.drop (q.2 * fbsz q.1)).take (fbsz q.1))) :=
      Poly.buildReducibleP_comp (by fun_prop) (by fun_prop) (by fun_prop)
        (Poly.comp hp Poly.fst) (by fun_prop) (Poly.comp hreps Poly.fst)
        (Poly.list_take_comp (Poly.list_drop_comp (by fun_prop) (Poly.nat_mul_comp Poly.snd (Poly.comp hbsz Poly.fst)))
          (Poly.comp hbsz Poly.fst))
    exact Poly.list_map hb (by fun_prop)
  let fU : T_szs → List (List ℕ) := fun p => (fbatches p).map Prod.fst
  have hU : Poly fU := Poly.list_map (by fun_prop) hbatches
  let fgamma : T_szs → List ℕ := fun p => findDep p.1.1 p.1.2 p.2.1 (fU p)
  have hgamma : Poly fgamma := Poly.findDep_comp (by fun_prop) (by fun_prop) (by fun_prop) hU
  let fall_aux : T_szs2 → List (ℕ × ℕ) := fun q =>
    (q.1.1.1.take (q.1.2.2.1 + 1)).flatMap (fun b =>
      let c := q.2.2.getD b 0
      if c == 0 then []
      else
        let cb := classify q.1.2.1 c
        let cPos := mulq q.1.2.1 c cb.2
        ((q.2.1.getD b ([], [])).2).map (fun lf =>
          (b * (q.1.2.2.2.length / (q.1.2.2.1 + 1)) + lf.1,
            leafCoeffCU q.1.2.1 ((q.1.2.1 + 3) / 4 - 1) (aReps q.1.1.2 q.1.2.1) cb.1 cPos cb.2 lf)))
  have hall_aux : Poly fall_aux := by
    let fmap : T_szs2 × ℕ → List (ℕ × ℕ) := fun r =>
      let c := r.1.2.2.getD r.2 0
      let cb := classify r.1.1.2.1 c
      let cPos := mulq r.1.1.2.1 c cb.2
      ((r.1.2.1.getD r.2 ([], [])).2).map (fun lf =>
        (r.2 * (r.1.1.2.2.2.length / (r.1.1.2.2.1 + 1)) + lf.1,
          leafCoeffCU r.1.1.2.1 ((r.1.1.2.1 + 3) / 4 - 1) (aReps r.1.1.1.2 r.1.1.2.1) cb.1 cPos cb.2 lf))
    have hmap : Poly fmap := by
      have hel : Poly (fun s : (T_szs2 × ℕ) × Leaf =>
          let c := s.1.1.2.2.getD s.1.2 0
          let cb := classify s.1.1.1.2.1 c
          let cPos := mulq s.1.1.1.2.1 c cb.2
          (s.1.2 * (s.1.1.1.2.2.2.length / (s.1.1.1.2.2.1 + 1)) + s.2.1,
            leafCoeffCU s.1.1.1.2.1 ((s.1.1.1.2.1 + 3) / 4 - 1) (aReps s.1.1.1.1.2 s.1.1.1.2.1) cb.1 cPos cb.2 s.2)) := by
        have hlc : Poly (fun s : (T_szs2 × ℕ) × Leaf =>
            let c := s.1.1.2.2.getD s.1.2 0
            let cb := classify s.1.1.1.2.1 c
            leafCoeffCU s.1.1.1.2.1 ((s.1.1.1.2.1 + 3) / 4 - 1) (aReps s.1.1.1.1.2 s.1.1.1.2.1)
              cb.1 (mulq s.1.1.1.2.1 c cb.2) cb.2 s.2) :=
          Poly.leafCoeffCU_comp (by fun_prop) (by fun_prop) (by fun_prop)
            (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
        exact Poly.pair (by fun_prop) hlc
      exact Poly.list_map hel (by fun_prop)
    have hbody : Poly (fun r : T_szs2 × ℕ => if r.1.2.2.getD r.2 0 == 0 then [] else fmap r) :=
      Poly.ite (by fun_prop) (OAI.MetricKMedian.Binary.Automatic.Poly.const []) hmap
    exact Poly.list_flatMap hbody (by fun_prop)
  let fall : T_szs → List (ℕ × ℕ) := fun p => fall_aux (p, fbatches p, fgamma p)
  have hall : Poly fall :=
    Poly.comp (g := fun p : T_szs => (p, fbatches p, fgamma p))
      hall_aux (Poly.pair Poly.identity (Poly.pair hbatches hgamma))
  have hP : Poly (fun p : T_szs => ((fall p).filter (fun pr => pr.2 == 1)).map Prod.fst) :=
    Poly.list_map (by fun_prop) (Poly.list_filter (by fun_prop) hall)
  have hN : Poly (fun p : T_szs => ((fall p).filter (fun pr => pr.2 == negq p.2.1 1)).map Prod.fst) :=
    Poly.list_map (by fun_prop) (Poly.list_filter (by fun_prop) hall)
  exact Poly.ite (by fun_prop) (OAI.MetricKMedian.Binary.Automatic.Poly.const ([0], [])) (Poly.pair hP hN)

@[fun_prop] theorem Poly.signedZeroSumP_comp {aR qR : α → List ℕ} {qf d'f : α → ℕ}
    {Vf : α → List (List ℕ)}
    (haR : Poly aR) (hqR : Poly qR) (hq : Poly qf) (hd' : Poly d'f) (hV : Poly Vf) :
    Poly (fun a => signedZeroSumP (aR a) (qR a) (qf a) (d'f a) (Vf a)) :=
  Poly.comp (f := fun p : T_szs => signedZeroSumP p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
    (g := fun a => ((aR a, qR a), (qf a, d'f a, Vf a)))
    Poly.signedZeroSumP_raw (Poly.pair (Poly.pair haR hqR) (Poly.pair hq (Poly.pair hd' hV)))

theorem Poly.natSize_raw : Poly (fun p : List ℕ × ℕ => natSize p.1 p.2) := by
  unfold natSize
  refine Poly.comp Poly.fst ?_
  have hstep : Poly (fun y : ((List ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
      if (y.1.2.2 ≤ y.1.1.2) && (y.1.2.1 ≤ y.1.1.2) then
        (y.1.2.1 + 1, min (y.1.2.2 * 2) (y.1.1.2 + 1))
      else y.1.2) := by fun_prop
  refine Poly.list_foldl_max hstep (by fun_prop) (by fun_prop) (C 3 * X + C 10) (fun x st _ => ?_)
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 : (st.1 + 1).size ≤ (x.2 + 1).size := Nat.size_le_size (by omega)
    have h2 : (min (st.2 * 2) (x.2 + 1)).size ≤ (x.2 + 1).size := Nat.size_le_size (min_le_right _ _)
    have hadd := size_add x.2 1
    have h1s : (1 : ℕ).size = 1 := rfl
    have hq_le : x.2.size ≤ (enc x).length := by rw [← enc_nat, enc_pair x]; omega
    rw [enc_pair, enc_nat, enc_nat]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    omega
  · exact le_max_left _ _

@[fun_prop] theorem Poly.natSize_comp {qRf : α → List ℕ} {qf : α → ℕ}
    (hqR : Poly qRf) (hq : Poly qf) :
    Poly (fun a => natSize (qRf a) (qf a)) :=
  Poly.comp (f := fun p : List ℕ × ℕ => natSize p.1 p.2) (g := fun a => (qRf a, qf a))
    Poly.natSize_raw (Poly.pair hqR hq)

theorem Poly.mBlkCap_raw : Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => mBlkCap p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold mBlkCap
  have hfold : Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) =>
      ((p.1.take ((p.2.1 + 3) / 4 - 1)).foldl (fun (st : ℕ × ℕ) _ =>
        (mulCap p.2.2.2 st.1 (min (mulCap p.2.2.2 st.2 p.2.2.1 + (p.2.1 + 3) / 4) p.2.2.2),
         mulCap p.2.2.2 st.2 ((p.2.1 + 3) / 4 - 1))) (1, 1)).1) := by
    refine Poly.comp Poly.fst ?_
    refine Poly.list_foldl_max (f := fun (z : List ℕ × (ℕ × ℕ × ℕ)) (st : ℕ × ℕ) _ =>
        (mulCap z.2.2.2 st.1 (min (mulCap z.2.2.2 st.2 z.2.2.1 + (z.2.1 + 3) / 4) z.2.2.2),
         mulCap z.2.2.2 st.2 ((z.2.1 + 3) / 4 - 1)))
      (as := fun z => z.1.take ((z.2.1 + 3) / 4 - 1)) (b0 := fun _ => (1, 1))
      (by fun_prop) (by fun_prop) (by fun_prop) (C 3 * X + C 5) (fun z st _ => ?_)
    have h1 : (mulCap z.2.2.2 st.1 (min (mulCap z.2.2.2 st.2 z.2.2.1 + (z.2.1 + 3) / 4) z.2.2.2)).size ≤ z.2.2.2.size :=
      Nat.size_le_size (min_le_right _ _)
    have h2 : (mulCap z.2.2.2 st.2 ((z.2.1 + 3) / 4 - 1)).size ≤ z.2.2.2.size :=
      Nat.size_le_size (min_le_right _ _)
    have hcap : z.2.2.2.size ≤ (enc z).length := by
      rw [← enc_nat, enc_pair z, enc_pair z.2, enc_pair z.2.2]; omega
    rw [enc_pair, enc_nat, enc_nat]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    omega
  exact Poly.mulCap_comp (by fun_prop) (by fun_prop) hfold

@[fun_prop] theorem Poly.mBlkCap_comp {qRf : α → List ℕ} {qf d'f cf : α → ℕ}
    (hqR : Poly qRf) (hq : Poly qf) (hd' : Poly d'f) (hc : Poly cf) :
    Poly (fun a => mBlkCap (qRf a) (qf a) (d'f a) (cf a)) :=
  Poly.comp (f := fun p : List ℕ × (ℕ × ℕ × ℕ) => mBlkCap p.1 p.2.1 p.2.2.1 p.2.2.2)
    (g := fun a => (qRf a, qf a, d'f a, cf a))
    Poly.mBlkCap_raw (Poly.pair hqR (Poly.pair hq (Poly.pair hd' hc)))

theorem Poly.sumModQ_raw : Poly (fun p : ℕ × List ℕ => sumModQ p.1 p.2) := by
  unfold sumModQ
  refine Poly.list_foldl_max (f := fun (z : ℕ × List ℕ) acc x => addq z.1 acc x)
    (as := fun z => z.2) (b0 := fun _ => 0)
    (by fun_prop) (by fun_prop) (by fun_prop) X (fun z acc x => ?_)
  have h1 : (addq z.1 acc x).size ≤ z.1.size := Nat.size_le_size (addq_le z.1 acc x)
  have hq : z.1.size ≤ (enc z).length := by rw [← enc_nat, enc_pair z]; omega
  rw [enc_nat, eval_X]; omega

@[fun_prop] theorem Poly.sumModQ_comp {qf : α → ℕ} {xsf : α → List ℕ}
    (hq : Poly qf) (hxs : Poly xsf) : Poly (fun a => sumModQ (qf a) (xsf a)) :=
  Poly.comp (f := fun p : ℕ × List ℕ => sumModQ p.1 p.2) (g := fun a => (qf a, xsf a))
    Poly.sumModQ_raw (Poly.pair hq hxs)

abbrev FwdLoopIn := (List ℕ × List ℕ × List ℕ) × (ℕ × ℕ × ℕ × ℕ) × List (List ℕ)
abbrev T_fs := (FwdLoopIn × FwdState) × ℕ

theorem Poly.fwdStep_raw :
    Poly (fun y : T_fs =>
      fwdStep y.1.1.1.1 y.1.1.1.2.1 y.1.1.1.2.2 y.1.1.2.1.1 y.1.1.2.1.2.1 y.1.1.2.1.2.2.2 y.1.1.2.2 y.1.2 y.2) := by
  let fd' : T_fs → ℕ := fun y => y.1.2.1 - 1
  let fmb : T_fs → ℕ := fun y => mBlkCap y.1.1.1.2.1 y.1.1.2.1.1 (fd' y) (y.1.1.1.1.length + 1)
  let fsliceV : T_fs → List (List ℕ) := fun y =>
    (y.1.1.2.2.drop (y.2 * (y.1.1.2.1.2.1 * y.1.1.2.1.2.2.2))).take (y.1.1.2.1.2.1 * fmb y)
  let fbRange : T_fs → List ℕ := fun y => y.1.1.1.1.take y.1.1.2.1.2.1
  have hd' : Poly fd' := by dsimp only [fd']; fun_prop
  have hmb : Poly fmb := Poly.mBlkCap_comp (by fun_prop) (by fun_prop) hd' (by fun_prop)
  have hsliceV : Poly fsliceV :=
    Poly.list_take_comp (Poly.list_drop_comp (by fun_prop) (by fun_prop)) (Poly.nat_mul_comp (by fun_prop) hmb)
  have hbRange : Poly fbRange := by dsimp only [fbRange]; fun_prop
  let fPNs_aux : T_fs × List (List ℕ) → List (List ℕ × List ℕ) := fun q =>
    (fbRange q.1).map (fun r =>
      let blk := ((q.2.drop (r * fmb q.1)).take (fmb q.1)).map (·.take (fd' q.1))
      signedZeroSumP q.1.1.1.1.1 q.1.1.1.1.2.1 q.1.1.1.2.1.1 (fd' q.1) blk)
  have hPNs_aux : Poly fPNs_aux := by
    let fblk : (T_fs × List (List ℕ)) × ℕ → List (List ℕ) := fun s =>
      ((s.1.2.drop (s.2 * fmb s.1.1)).take (fmb s.1.1)).map (·.take (fd' s.1.1))
    have hblk : Poly fblk := by
      have hel : Poly (fun t : ((T_fs × List (List ℕ)) × ℕ) × List ℕ => t.2.take (fd' t.1.1.1)) :=
        Poly.list_take_comp Poly.snd (Poly.comp (g := fun t : ((T_fs × List (List ℕ)) × ℕ) × List ℕ => t.1.1.1) hd' (by fun_prop))
      have hsl : Poly (fun s : (T_fs × List (List ℕ)) × ℕ =>
          (s.1.2.drop (s.2 * fmb s.1.1)).take (fmb s.1.1)) :=
        Poly.list_take_comp
          (Poly.list_drop_comp (by fun_prop)
            (Poly.nat_mul_comp Poly.snd (Poly.comp (g := fun s : (T_fs × List (List ℕ)) × ℕ => s.1.1) hmb (by fun_prop))))
          (Poly.comp (g := fun s : (T_fs × List (List ℕ)) × ℕ => s.1.1) hmb (by fun_prop))
      exact Poly.list_map hel hsl
    have hsz : Poly (fun s : (T_fs × List (List ℕ)) × ℕ =>
        signedZeroSumP s.1.1.1.1.1.1 s.1.1.1.1.1.2.1 s.1.1.1.1.2.1.1 (fd' s.1.1) (fblk s)) :=
      Poly.signedZeroSumP_comp (by fun_prop) (by fun_prop) (by fun_prop)
        (Poly.comp (g := fun s : (T_fs × List (List ℕ)) × ℕ => s.1.1) hd' (by fun_prop)) hblk
    exact Poly.list_map hsz (Poly.comp hbRange Poly.fst)
  let fPNs : T_fs → List (List ℕ × List ℕ) := fun y => fPNs_aux (y, fsliceV y)
  have hPNs : Poly fPNs := Poly.comp (g := fun y : T_fs => (y, fsliceV y)) hPNs_aux (Poly.pair Poly.identity hsliceV)
  let fbetas_aux : T_fs × List (List ℕ) × List (List ℕ × List ℕ) → List ℕ := fun q =>
    (fbRange q.1).map (fun r =>
      let pn := q.2.2.getD r ([], [])
      let posS := sumModQ q.1.1.1.2.1.1 (pn.1.map (fun i => (q.2.1.getD (r * fmb q.1 + i) []).getD (fd' q.1) 0))
      let negS := sumModQ q.1.1.1.2.1.1 (pn.2.map (fun i => (q.2.1.getD (r * fmb q.1 + i) []).getD (fd' q.1) 0))
      subq q.1.1.1.2.1.1 posS negS)
  have hbetas_aux : Poly fbetas_aux := by
    have hel : Poly (fun s : (T_fs × List (List ℕ) × List (List ℕ × List ℕ)) × ℕ =>
        let pn := s.1.2.2.getD s.2 ([], [])
        let posS := sumModQ s.1.1.1.1.2.1.1 (pn.1.map (fun i => (s.1.2.1.getD (s.2 * fmb s.1.1 + i) []).getD (fd' s.1.1) 0))
        let negS := sumModQ s.1.1.1.1.2.1.1 (pn.2.map (fun i => (s.1.2.1.getD (s.2 * fmb s.1.1 + i) []).getD (fd' s.1.1) 0))
        subq s.1.1.1.1.2.1.1 posS negS) := by
      have hp1 : Poly (fun s : (T_fs × List (List ℕ) × List (List ℕ × List ℕ)) × ℕ =>
          (s.1.2.2.getD s.2 ([], [])).1.map (fun i => (s.1.2.1.getD (s.2 * fmb s.1.1 + i) []).getD (fd' s.1.1) 0)) := by
        have hin : Poly (fun t : ((T_fs × List (List ℕ) × List (List ℕ × List ℕ)) × ℕ) × ℕ =>
            (t.1.1.2.1.getD (t.1.2 * fmb t.1.1.1 + t.2) []).getD (fd' t.1.1.1) 0) :=
          Poly.list_getD_var
            (Poly.list_getD_var (by fun_prop)
              (Poly.nat_add_comp (Poly.nat_mul_comp (by fun_prop)
                (Poly.comp (g := fun t : ((T_fs × List (List ℕ) × List (List ℕ × List ℕ)) × ℕ) × ℕ => t.1.1.1) hmb (by fun_prop))) Poly.snd)
              (OAI.MetricKMedian.Binary.Automatic.Poly.const []))
            (Poly.comp (g := fun t : ((T_fs × List (List ℕ) × List (List ℕ × List ℕ)) × ℕ) × ℕ => t.1.1.1) hd' (by fun_prop))
            (OAI.MetricKMedian.Binary.Automatic.Poly.const 0)
        exact Poly.list_map hin (by fun_prop)
      have hp2 : Poly (fun s : (T_fs × List (List ℕ) × List (List ℕ × List ℕ)) × ℕ =>
          (s.1.2.2.getD s.2 ([], [])).2.map (fun i => (s.1.2.1.getD (s.2 * fmb s.1.1 + i) []).getD (fd' s.1.1) 0)) := by
        have hin : Poly (fun t : ((T_fs × List (List ℕ) × List (List ℕ × List ℕ)) × ℕ) × ℕ =>
            (t.1.1.2.1.getD (t.1.2 * fmb t.1.1.1 + t.2) []).getD (fd' t.1.1.1) 0) :=
          Poly.list_getD_var
            (Poly.list_getD_var (by fun_prop)
              (Poly.nat_add_comp (Poly.nat_mul_comp (by fun_prop)
                (Poly.comp (g := fun t : ((T_fs × List (List ℕ) × List (List ℕ × List ℕ)) × ℕ) × ℕ => t.1.1.1) hmb (by fun_prop))) Poly.snd)
              (OAI.MetricKMedian.Binary.Automatic.Poly.const []))
            (Poly.comp (g := fun t : ((T_fs × List (List ℕ) × List (List ℕ × List ℕ)) × ℕ) × ℕ => t.1.1.1) hd' (by fun_prop))
            (OAI.MetricKMedian.Binary.Automatic.Poly.const 0)
        exact Poly.list_map hin (by fun_prop)
      exact Poly.subq_comp (by fun_prop) (Poly.sumModQ_comp (by fun_prop) hp1) (Poly.sumModQ_comp (by fun_prop) hp2)
    exact Poly.list_map hel (Poly.comp hbRange Poly.fst)
  let fbetas : T_fs → List ℕ := fun y => fbetas_aux (y, fsliceV y, fPNs y)
  have hbetas : Poly fbetas :=
    Poly.comp (g := fun y : T_fs => (y, fsliceV y, fPNs y)) hbetas_aux (Poly.pair Poly.identity (Poly.pair hsliceV hPNs))
  let fdp : T_fs → List (Bool × List ℕ) := fun y => subsetSumDPP y.1.1.1.2.1 y.1.1.2.1.1 (fbetas y)
  have hdp : Poly fdp := Poly.subsetSumDPP_comp (by fun_prop) (by fun_prop) hbetas
  let fnegVecs_aux : T_fs × List (List ℕ) × List (List ℕ × List ℕ) → List (List ℕ) := fun q =>
    (fbRange q.1).flatMap (fun r => (q.2.2.getD r ([], [])).2.map (fun i => q.2.1.getD (r * fmb q.1 + i) []))
  have hnegVecs_aux : Poly fnegVecs_aux := by
    have hel : Poly (fun s : (T_fs × List (List ℕ) × List (List ℕ × List ℕ)) × ℕ =>
        ((s.1.2.2.getD s.2 ([], [])).2).map (fun i => s.1.2.1.getD (s.2 * fmb s.1.1 + i) [])) := by
      have hin : Poly (fun t : ((T_fs × List (List ℕ) × List (List ℕ × List ℕ)) × ℕ) × ℕ =>
          t.1.1.2.1.getD (t.1.2 * fmb t.1.1.1 + t.2) []) :=
        Poly.list_getD_var (by fun_prop)
          (Poly.nat_add_comp (Poly.nat_mul_comp (by fun_prop)
            (Poly.comp (g := fun t : ((T_fs × List (List ℕ) × List (List ℕ × List ℕ)) × ℕ) × ℕ => t.1.1.1) hmb (by fun_prop))) Poly.snd)
          (OAI.MetricKMedian.Binary.Automatic.Poly.const [])
      exact Poly.list_map hin (by fun_prop)
    exact Poly.list_flatMap hel (Poly.comp hbRange Poly.fst)
  let fnegVecs : T_fs → List (List ℕ) := fun y => fnegVecs_aux (y, fsliceV y, fPNs y)
  have hnegVecs : Poly fnegVecs :=
    Poly.comp (g := fun y : T_fs => (y, fsliceV y, fPNs y)) hnegVecs_aux (Poly.pair Poly.identity (Poly.pair hsliceV hPNs))
  let fc_vec : T_fs → List ℕ := fun y => vsum y.1.1.2.1.1 y.1.1.1.2.2 (fnegVecs y)
  have hc_vec : Poly fc_vec := Poly.vsum_comp (by fun_prop) (by fun_prop) hnegVecs
  let ftarget_d' : T_fs → ℕ := fun y => subq y.1.1.2.1.1 (y.1.2.2.1.getD (fd' y) 0) ((fc_vec y).getD (fd' y) 0)
  have htarget_d' : Poly ftarget_d' :=
    Poly.subq_comp (by fun_prop)
      (Poly.list_getD_var (by fun_prop) hd' (OAI.MetricKMedian.Binary.Automatic.Poly.const 0))
      (Poly.list_getD_var hc_vec hd' (OAI.MetricKMedian.Binary.Automatic.Poly.const 0))
  let ft_next : T_fs → List ℕ := fun y =>
    (y.1.1.1.2.2.take (fd' y)).map (fun x => subq y.1.1.2.1.1 (y.1.2.2.1.getD x 0) ((fc_vec y).getD x 0))
  have ht_next : Poly ft_next := by
    have hel : Poly (fun q : (T_fs × List ℕ) × ℕ =>
        subq q.1.1.1.1.2.1.1 (q.1.1.1.2.2.1.getD q.2 0) (q.1.2.getD q.2 0)) := by fun_prop
    have hm : Poly (fun q : T_fs × List ℕ =>
        (q.1.1.1.1.2.2.take (fd' q.1)).map (fun x => subq q.1.1.1.2.1.1 (q.1.1.2.2.1.getD x 0) (q.2.getD x 0))) :=
      Poly.list_map hel (Poly.list_take_comp (by fun_prop) (Poly.comp (g := fun q : T_fs × List ℕ => q.1) hd' Poly.fst))
    exact Poly.comp (g := fun y : T_fs => (y, fc_vec y)) hm (Poly.pair Poly.identity hc_vec)
  let facc : T_fs → FwdState := fun y =>
    (fd' y, ft_next y, (y.1.2.1, y.2, fmb y, fPNs y, fdp y, ftarget_d' y) :: y.1.2.2.2)
  have hacc : Poly facc :=
    Poly.pair hd' (Poly.pair ht_next (Poly.list_cons_comp
      (Poly.pair (by fun_prop) (Poly.pair (by fun_prop) (Poly.pair hmb (Poly.pair hPNs (Poly.pair hdp htarget_d')))))
      (by fun_prop)))
  let fcond_dp : T_fs → Bool := fun y => ((fdp y).length == y.1.1.2.1.1) && (fdp y).all Prod.fst
  have hcond_dp : Poly fcond_dp :=
    Poly.bool_and_comp (Poly.nat_beq_comp (Poly.list_length_comp hdp) (by fun_prop)) (Poly.list_all (by fun_prop) hdp)
  let fnext : T_fs → FwdState := fun y => if y.1.2.1 == 0 then y.1.2 else if fcond_dp y then facc y else y.1.2
  have hnext : Poly fnext := Poly.ite (by fun_prop) (by fun_prop) (Poly.ite hcond_dp hacc (by fun_prop))
  have hok : Poly (fun y : T_fs => okFwd (y.1.1.1.1.length + 1) y.1.1.2.1.1 (fnext y)) := by
    have : ∀ (f : T_fs → FwdState), Poly f →
        Poly (fun y : T_fs => okFwd (y.1.1.1.1.length + 1) y.1.1.2.1.1 (f y)) := by
      intro f hf; unfold okFwd; fun_prop
    exact this fnext hnext
  unfold fwdStep
  exact Poly.ite hok hnext (OAI.MetricKMedian.Binary.Automatic.Poly.const (0, [], []))

theorem okFwd_ite_size_bound (L q : ℕ) (next : FwdState) :
    (enc (if okFwd L q next then next else (0, [], []))).length ≤
      2 * L.size + 3 + 2 * (L * (2 * q.size + 1)) +
      L * (2 * (2 * L.size + 2 * L.size + 2 * L.size +
        2 * (L * (2 * (2 * (L * (2 * L.size + 1)) + 1 + L * (2 * L.size + 1)) + 1)) +
        2 * (L * (2 * (3 + L * (2 * L.size + 1)) + 1)) + q.size + 16) + 1) := by
  by_cases hok : okFwd L q next = true
  · rw [if_pos hok]
    unfold okFwd at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
    rcases hok with ⟨⟨⟨⟨hn1, htlen⟩, htall⟩, hrlen⟩, hrall⟩
    have hst1 : (enc next.1).length ≤ L.size := by rw [enc_nat]; exact Nat.size_le_size hn1
    have hst21 : (enc next.2.1).length ≤ L * (2 * q.size + 1) :=
      enc_list_nat_bound_q next.2.1 L q htlen htall
    have hrec_le : ∀ rec ∈ next.2.2,
        (enc rec).length ≤ 2 * L.size + 2 * L.size + 2 * L.size +
          2 * (L * (2 * (2 * (L * (2 * L.size + 1)) + 1 + L * (2 * L.size + 1)) + 1)) +
          2 * (L * (2 * (3 + L * (2 * L.size + 1)) + 1)) + q.size + 16 := by
      intro rec hrec
      obtain ⟨⟨⟨⟨⟨⟨⟨hr1, hr21⟩, hr221⟩, hpnl⟩, hpna⟩, hdpl⟩, hdpa⟩, htg⟩ := hrall rec hrec
      have he1 : (enc rec.1).length ≤ L.size := by rw [enc_nat]; exact Nat.size_le_size hr1
      have he2 : (enc rec.2.1).length ≤ L.size := by rw [enc_nat]; exact Nat.size_le_size hr21
      have he3 : (enc rec.2.2.1).length ≤ L.size := by rw [enc_nat]; exact Nat.size_le_size hr221
      have hpn_le : ∀ pn ∈ rec.2.2.2.1,
          (enc pn).length ≤ 2 * (L * (2 * L.size + 1)) + 1 + L * (2 * L.size + 1) := by
        intro pn hpn
        obtain ⟨⟨⟨h1l, h1a⟩, h2l⟩, h2a⟩ := hpna pn hpn
        have h1 := enc_list_nat_bound_q pn.1 L L h1l h1a
        have h2 := enc_list_nat_bound_q pn.2 L L h2l h2a
        rw [enc_pair]; omega
      have he4 : (enc rec.2.2.2.1).length ≤
          L * (2 * (2 * (L * (2 * L.size + 1)) + 1 + L * (2 * L.size + 1)) + 1) :=
        (enc_list_map_le rec.2.2.2.1 _ hpn_le).trans (Nat.mul_le_mul_right _ hpnl)
      have hdp_le : ∀ e ∈ rec.2.2.2.2.1, (enc e).length ≤ 3 + L * (2 * L.size + 1) := by
        intro e he
        obtain ⟨h1l, h1a⟩ := hdpa e he
        have h1 := enc_list_nat_bound_q e.2 L L h1l h1a
        rw [enc_pair, enc_bool]; omega
      have he5 : (enc rec.2.2.2.2.1).length ≤ L * (2 * (3 + L * (2 * L.size + 1)) + 1) :=
        (enc_list_map_le rec.2.2.2.2.1 _ hdp_le).trans (Nat.mul_le_mul_right _ hdpl)
      have he6 : (enc rec.2.2.2.2.2).length ≤ q.size := by rw [enc_nat]; exact Nat.size_le_size htg
      simp only [enc_pair]
      omega
    have hst22 : (enc next.2.2).length ≤
        L * (2 * (2 * L.size + 2 * L.size + 2 * L.size +
          2 * (L * (2 * (2 * (L * (2 * L.size + 1)) + 1 + L * (2 * L.size + 1)) + 1)) +
          2 * (L * (2 * (3 + L * (2 * L.size + 1)) + 1)) + q.size + 16) + 1) :=
      (enc_list_map_le next.2.2 _ hrec_le).trans (Nat.mul_le_mul_right _ hrlen)
    rw [enc_pair next, enc_pair next.2]
    omega
  · rw [if_neg hok]
    have hnil : (enc ((0 : ℕ), ([] : List ℕ), ([] : List FwdRec))).length ≤ 3 := by
      simp only [enc_pair]
      have : (enc (0 : ℕ)).length = 0 := rfl
      have : (enc ([] : List ℕ)).length = 0 := rfl
      have : (enc ([] : List FwdRec)).length = 0 := rfl
      omega
    omega

theorem fwdStep_size_bound (mR qR nR : List ℕ) (q B m_n1 : ℕ) (V' : List (List ℕ)) (st : FwdState) (j : ℕ) :
    (enc (fwdStep mR qR nR q B m_n1 V' st j)).length ≤
      2 * (mR.length + 1).size + 3 + 2 * ((mR.length + 1) * (2 * q.size + 1)) +
      (mR.length + 1) * (2 * (2 * (mR.length + 1).size + 2 * (mR.length + 1).size + 2 * (mR.length + 1).size +
        2 * ((mR.length + 1) * (2 * (2 * ((mR.length + 1) * (2 * (mR.length + 1).size + 1)) + 1 +
          (mR.length + 1) * (2 * (mR.length + 1).size + 1)) + 1)) +
        2 * ((mR.length + 1) * (2 * (3 + (mR.length + 1) * (2 * (mR.length + 1).size + 1)) + 1)) + q.size + 16) + 1) := by
  unfold fwdStep; exact okFwd_ite_size_bound _ _ _

theorem Poly.fwdLoop_raw :
    Poly (fun p : FwdLoopIn =>
      (p.1.1.take p.2.1.2.2.1).foldl (fwdStep p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2.1 p.2.1.2.2.2 p.2.2)
        (p.1.2.2.length, vzero p.1.2.2, [])) := by
  let G : Polynomial ℕ :=
    C 2 * (X + 1) + C 3 + C 2 * ((X + 1) * (C 2 * X + 1)) +
    (X + 1) * (C 2 * (C 2 * (X + 1) + C 2 * (X + 1) + C 2 * (X + 1) +
      C 2 * ((X + 1) * (C 2 * (C 2 * ((X + 1) * (C 2 * (X + 1) + 1)) + 1 +
        (X + 1) * (C 2 * (X + 1) + 1)) + 1)) +
      C 2 * ((X + 1) * (C 2 * (C 3 + (X + 1) * (C 2 * (X + 1) + 1)) + 1)) + X + C 16) + 1)
  refine Poly.list_foldl_max Poly.fwdStep_raw (by fun_prop) (by fun_prop) G (fun x st j => ?_)
  set L := x.1.1.length + 1
  set q := x.2.1.1
  have hm_le : x.1.1.length ≤ (enc x).length := by
    have h1 := length_le_enc x.1.1
    have h2 : (enc x.1.1).length ≤ (enc x).length := by rw [enc_pair x, enc_pair x.1]; omega
    omega
  have hq_le : q.size ≤ (enc x).length := by
    rw [← enc_nat]; dsimp only [q]; rw [enc_pair x, enc_pair x.2, enc_pair x.2.1]; omega
  set S := (enc x).length + (enc j).length
  have h1 : L ≤ S + 1 := by dsimp [L]; omega
  have hLs : L.size ≤ S + 1 := (size_le_self L).trans h1
  have h2 : q.size ≤ S := hq_le.trans (by omega)
  have hbd := fwdStep_size_bound x.1.1 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2.1 x.2.1.2.2.2 x.2.2 st j
  simp only [G, eval_add, eval_mul, eval_C, eval_X, eval_one]
  have ha1 : L * (2 * L.size + 1) ≤ (S + 1) * (2 * (S + 1) + 1) := Nat.mul_le_mul h1 (by omega)
  have ha2 : 2 * (L * (2 * L.size + 1)) + 1 + L * (2 * L.size + 1) ≤
      2 * ((S + 1) * (2 * (S + 1) + 1)) + 1 + (S + 1) * (2 * (S + 1) + 1) := by omega
  have ha3 : L * (2 * (2 * (L * (2 * L.size + 1)) + 1 + L * (2 * L.size + 1)) + 1) ≤
      (S + 1) * (2 * (2 * ((S + 1) * (2 * (S + 1) + 1)) + 1 + (S + 1) * (2 * (S + 1) + 1)) + 1) :=
    Nat.mul_le_mul h1 (by omega)
  have ha4 : L * (2 * (3 + L * (2 * L.size + 1)) + 1) ≤
      (S + 1) * (2 * (3 + (S + 1) * (2 * (S + 1) + 1)) + 1) :=
    Nat.mul_le_mul h1 (by omega)
  have ha5 : L * (2 * (2 * L.size + 2 * L.size + 2 * L.size +
      2 * (L * (2 * (2 * (L * (2 * L.size + 1)) + 1 + L * (2 * L.size + 1)) + 1)) +
      2 * (L * (2 * (3 + L * (2 * L.size + 1)) + 1)) + q.size + 16) + 1) ≤
      (S + 1) * (2 * (2 * (S + 1) + 2 * (S + 1) + 2 * (S + 1) +
        2 * ((S + 1) * (2 * (2 * ((S + 1) * (2 * (S + 1) + 1)) + 1 + (S + 1) * (2 * (S + 1) + 1)) + 1)) +
        2 * ((S + 1) * (2 * (3 + (S + 1) * (2 * (S + 1) + 1)) + 1)) + S + 16) + 1) :=
    Nat.mul_le_mul h1 (by omega)
  have ha6 : L * (2 * q.size + 1) ≤ (S + 1) * (2 * S + 1) := Nat.mul_le_mul h1 (by omega)
  dsimp only [L, q, S] at *
  refine le_trans ?_ (le_max_right _ _)
  omega

abbrev BwdLoopIn := List ℕ × (ℕ × ℕ × ℕ × ℕ) × List (List ℕ) × List FwdRec × ℕ
abbrev T_bs := (BwdLoopIn × BwdState) × FwdRec

theorem Poly.bwdStep_raw :
    Poly (fun y : T_bs =>
      bwdStep y.1.1.1 y.1.1.2.1.1 y.1.1.2.1.2.1 y.1.1.2.1.2.2.1 y.1.1.2.1.2.2.2 y.1.1.2.2.1 y.1.2 y.2) := by
  let fa_d : T_bs → ℕ := fun y => subq y.1.1.2.1.1 y.2.2.2.2.2.2 (y.1.2.2.getD (y.2.1 - 1) 0)
  let fT_a : T_bs → List ℕ := fun y => (y.2.2.2.2.2.1.getD (fa_d y) (false, [])).2
  have ha_d : Poly fa_d := by dsimp only [fa_d]; fun_prop
  have hT_a : Poly fT_a :=
    Poly.comp Poly.snd (Poly.list_getD_var (by fun_prop) ha_d (OAI.MetricKMedian.Binary.Automatic.Poly.const (false, [])))
  let fR_a : T_bs → List ℕ := fun y =>
    (y.1.1.1.take y.1.1.2.1.2.2.1).flatMap (fun r =>
      let pn := y.2.2.2.2.1.getD r ([], [])
      let sub := if (fT_a y).any (· == r) then pn.1 else pn.2
      sub.map (fun i => (2 * y.1.1.2.1.2.1 + y.2.2.1 * (y.1.1.2.1.2.2.1 * y.1.1.2.1.2.2.2)) + r * y.2.2.2.1 + i))
  have hR_a : Poly fR_a := by
    let fbody : (T_bs × List ℕ) → ℕ → List ℕ := fun q r =>
      let pn := q.1.2.2.2.2.1.getD r ([], [])
      let sub := if q.2.any (· == r) then pn.1 else pn.2
      sub.map (fun i => (2 * q.1.1.1.2.1.2.1 + q.1.2.2.1 * (q.1.1.1.2.1.2.2.1 * q.1.1.1.2.1.2.2.2)) +
        r * q.1.2.2.2.1 + i)
    have hbody : Poly (fun s : (T_bs × List ℕ) × ℕ => fbody s.1 s.2) := by
      have hel : Poly (fun t : ((T_bs × List ℕ) × ℕ) × ℕ =>
          (2 * t.1.1.1.1.1.2.1.2.1 + t.1.1.1.2.2.1 * (t.1.1.1.1.1.2.1.2.2.1 * t.1.1.1.1.1.2.1.2.2.2)) +
            t.1.2 * t.1.1.1.2.2.2.1 + t.2) := by fun_prop
      have hsub : Poly (fun s : (T_bs × List ℕ) × ℕ =>
          if s.1.2.any (· == s.2) then (s.1.1.2.2.2.2.1.getD s.2 ([], [])).1 else (s.1.1.2.2.2.2.1.getD s.2 ([], [])).2) :=
        Poly.ite (by fun_prop) (by fun_prop) (by fun_prop)
      exact Poly.list_map hel hsub
    have hm : Poly (fun q : T_bs × List ℕ =>
        (q.1.1.1.1.take q.1.1.1.2.1.2.2.1).flatMap (fbody q)) :=
      Poly.list_flatMap hbody (by fun_prop)
    exact Poly.comp (g := fun y : T_bs => (y, fT_a y)) hm (Poly.pair Poly.identity hT_a)
  let fsum_R : T_bs → List ℕ := fun y =>
    vsum y.1.1.2.1.1 (y.1.1.1.take y.1.1.2.1.2.1) ((fR_a y).map (fun idx => y.1.1.2.2.1.getD (idx - 2 * y.1.1.2.1.2.1) []))
  have hsum_R : Poly fsum_R := by
    have hvecs : Poly (fun y : T_bs => (fR_a y).map (fun idx => y.1.1.2.2.1.getD (idx - 2 * y.1.1.2.1.2.1) [])) :=
      Poly.list_map (by fun_prop) hR_a
    exact Poly.vsum_comp (by fun_prop) (by fun_prop) hvecs
  let fnext : T_bs → BwdState := fun y => (y.1.2.1 ++ fR_a y, vadd y.1.1.2.1.1 y.1.2.2 (fsum_R y))
  have hnext : Poly fnext :=
    Poly.pair (Poly.list_append_comp (by fun_prop) hR_a) (Poly.vadd_comp (by fun_prop) (by fun_prop) hsum_R)
  have hok : Poly (fun y : T_bs => okBwd (y.1.1.1.length + 1) y.1.1.2.1.1 (fnext y)) := by
    have : ∀ (f : T_bs → BwdState), Poly f → Poly (fun y : T_bs => okBwd (y.1.1.1.length + 1) y.1.1.2.1.1 (f y)) := by
      intro f hf; unfold okBwd; fun_prop
    exact this fnext hnext
  unfold bwdStep
  exact Poly.ite hok hnext (OAI.MetricKMedian.Binary.Automatic.Poly.const ([], []))

theorem okBwd_ite_size_bound (L q : ℕ) (next : BwdState) :
    (enc (if okBwd L q next then next else ([], []))).length ≤
      2 * (L * (2 * L.size + 1)) + 1 + L * (2 * q.size + 1) := by
  by_cases hok : okBwd L q next = true
  · rw [if_pos hok]
    unfold okBwd at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
    rcases hok with ⟨⟨⟨h1l, h1a⟩, h2l⟩, h2a⟩
    have h1 := enc_list_nat_bound_q next.1 L L h1l h1a
    have h2 := enc_list_nat_bound_q next.2 L q h2l h2a
    rw [enc_pair]; omega
  · rw [if_neg hok]
    have : (enc (([] : List ℕ), ([] : List ℕ))).length = 1 := by rw [enc_pair]; rfl
    omega

theorem bwdStep_size_bound (mR : List ℕ) (q n B m_n1 : ℕ) (V' : List (List ℕ)) (st : BwdState) (rec : FwdRec) :
    (enc (bwdStep mR q n B m_n1 V' st rec)).length ≤
      2 * ((mR.length + 1) * (2 * (mR.length + 1).size + 1)) + 1 + (mR.length + 1) * (2 * q.size + 1) := by
  unfold bwdStep; exact okBwd_ite_size_bound _ _ _

theorem Poly.bwdLoop_raw :
    Poly (fun p : BwdLoopIn =>
      p.2.2.2.1.foldl (bwdStep p.1 p.2.1.1 p.2.1.2.1 p.2.1.2.2.1 p.2.1.2.2.2 p.2.2.1)
        ([p.2.2.2.2], p.2.2.1.getD (p.2.2.2.2 - 2 * p.2.1.2.1) [])) := by
  let G : Polynomial ℕ := C 2 * ((X + 1) * (C 2 * (X + 1) + 1)) + C 1 + (X + 1) * (C 2 * X + 1)
  refine Poly.list_foldl_max Poly.bwdStep_raw (by fun_prop) (by fun_prop) G (fun x st rec => ?_)
  set L := x.1.length + 1
  set q := x.2.1.1
  have hm_le : x.1.length ≤ (enc x).length := by
    have h1 := length_le_enc x.1
    have h2 : (enc x.1).length ≤ (enc x).length := by rw [enc_pair x]; omega
    omega
  have hq_le : q.size ≤ (enc x).length := by
    rw [← enc_nat]; dsimp only [q]; rw [enc_pair x, enc_pair x.2, enc_pair x.2.1]; omega
  set S := (enc x).length + (enc rec).length
  have h1 : L ≤ S + 1 := by dsimp [L]; omega
  have hLs : L.size ≤ S + 1 := (size_le_self L).trans h1
  have h2 : q.size ≤ S := hq_le.trans (by omega)
  have hbd := bwdStep_size_bound x.1 x.2.1.1 x.2.1.2.1 x.2.1.2.2.1 x.2.1.2.2.2 x.2.2.1 st rec
  have ha1 : L * (2 * L.size + 1) ≤ (S + 1) * (2 * (S + 1) + 1) := Nat.mul_le_mul h1 (by omega)
  have ha2 : L * (2 * q.size + 1) ≤ (S + 1) * (2 * S + 1) := Nat.mul_le_mul h1 (by omega)
  simp only [G, eval_add, eval_mul, eval_C, eval_X, eval_one]
  dsimp only [L, q, S] at *
  refine le_trans ?_ (le_max_right _ _)
  omega

@[fun_prop] theorem Poly.runQ5_comp {mRf qRf nRf : α → List ℕ}
    {qf nf Bf Tf mnf posf : α → ℕ} {Hf : α → List (List ℕ)}
    (hmR : Poly mRf) (hqR : Poly qRf) (hnR : Poly nRf) (hq : Poly qf) (hn : Poly nf)
    (hB : Poly Bf) (hT : Poly Tf) (hmn : Poly mnf) (hpos : Poly posf) (hH : Poly Hf) :
    Poly (fun a => runQ5 (mRf a) (qRf a) (nRf a) (qf a) (nf a) (Bf a) (Tf a) (mnf a) (posf a) (Hf a)) := by
  unfold runQ5
  let fbas : α → ExtractState := fun a => extractBasisP (mRf a) (qRf a) (nRf a) (qf a) (nf a) ((Hf a).take (2 * nf a))
  have hbas : Poly fbas :=
    Poly.extractBasisP_comp hmR hqR hnR hq hn (Poly.list_take_comp hH (Poly.nat_mul_comp (OAI.MetricKMedian.Binary.Automatic.Poly.const 2) hn))
  let fV' : α → List (List ℕ) := fun a => ((Hf a).drop (2 * nf a)).map (applyInvBasis (nRf a) (qf a) (fbas a).1)
  have hV' : Poly fV' := by
    have hel : Poly (fun q : α × List ℕ => applyInvBasis (nRf q.1) (qf q.1) (fbas q.1).1 q.2) :=
      Poly.applyInvBasis_comp (Poly.comp hnR Poly.fst) (Poly.comp hq Poly.fst)
        (Poly.comp Poly.fst (Poly.comp hbas Poly.fst)) Poly.snd
    exact Poly.list_map hel (Poly.list_drop_comp hH (Poly.nat_mul_comp (OAI.MetricKMedian.Binary.Automatic.Poly.const 2) hn))
  let ffwd : α → FwdState := fun a =>
    ((mRf a).take (Tf a)).foldl (fwdStep (mRf a) (qRf a) (nRf a) (qf a) (Bf a) (mnf a) (fV' a))
      ((nRf a).length, vzero (nRf a), [])
  have hfwd : Poly ffwd :=
    Poly.comp (f := fun p : FwdLoopIn =>
        (p.1.1.take p.2.1.2.2.1).foldl (fwdStep p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2.1 p.2.1.2.2.2 p.2.2)
          (p.1.2.2.length, vzero p.1.2.2, []))
      (g := fun a => ((mRf a, qRf a, nRf a), (qf a, Bf a, Tf a, mnf a), fV' a))
      Poly.fwdLoop_raw
      (Poly.pair (Poly.pair hmR (Poly.pair hqR hnR))
        (Poly.pair (Poly.pair hq (Poly.pair hB (Poly.pair hT hmn))) hV'))
  let fbwd : α → BwdState := fun a =>
    (ffwd a).2.2.foldl (bwdStep (mRf a) (qf a) (nf a) (Bf a) (mnf a) (fV' a))
      ([posf a], (fV' a).getD (posf a - 2 * nf a) [])
  have hbwd : Poly fbwd :=
    Poly.comp (f := fun p : BwdLoopIn =>
        p.2.2.2.1.foldl (bwdStep p.1 p.2.1.1 p.2.1.2.1 p.2.1.2.2.1 p.2.1.2.2.2 p.2.2.1)
          ([p.2.2.2.2], p.2.2.1.getD (p.2.2.2.2 - 2 * p.2.1.2.1) []))
      (g := fun a => (mRf a, (qf a, nf a, Bf a, mnf a), fV' a, (ffwd a).2.2, posf a))
      Poly.bwdLoop_raw
      (Poly.pair hmR (Poly.pair (Poly.pair hq (Poly.pair hn (Poly.pair hB hmn)))
        (Poly.pair hV' (Poly.pair (Poly.comp Poly.snd (Poly.comp Poly.snd hfwd)) hpos))))
  have hbwd1 : Poly (fun a => (fbwd a).1) := Poly.comp Poly.fst hbwd
  have hcond1 : Poly (fun a => !((fbas a).2.length == nf a)) :=
    Poly.bool_not_comp (Poly.nat_beq_comp (Poly.list_length_comp (Poly.comp Poly.snd hbas)) hn)
  have hcond2 : Poly (fun a => !((ffwd a).1 == 0)) :=
    Poly.bool_not_comp (Poly.nat_beq_comp (Poly.comp Poly.fst hfwd) (OAI.MetricKMedian.Binary.Automatic.Poly.const 0))
  exact Poly.ite hcond1 (OAI.MetricKMedian.Binary.Automatic.Poly.const [])
    (Poly.ite hcond2 (OAI.MetricKMedian.Binary.Automatic.Poly.const []) hbwd1)

theorem Poly.evalUniv_p : Poly evalUniv := by
  have c0 : Poly (fun _ : List Bool => (0 : ℕ)) := OAI.MetricKMedian.Binary.Automatic.Poly.const 0
  have c1 : Poly (fun _ : List Bool => (1 : ℕ)) := OAI.MetricKMedian.Binary.Automatic.Poly.const 1
  have c2 : Poly (fun _ : List Bool => (2 : ℕ)) := OAI.MetricKMedian.Binary.Automatic.Poly.const 2
  have hallR : Poly (fun raw : List Bool => List.range raw.length) := Poly.list_indices
  have hnums : Poly parseNums := Poly.parseNums_p
  let fq : List Bool → ℕ := fun raw => (parseNums raw).getD 0 0
  let fn : List Bool → ℕ := fun raw => (parseNums raw).getD 1 0
  let fm : List Bool → ℕ := fun raw => (parseNums raw).getD 2 0
  let fqR : List Bool → List ℕ := fun raw => (List.range raw.length).take (fq raw)
  let fnR : List Bool → List ℕ := fun raw => (List.range raw.length).take (fn raw)
  let fmR : List Bool → List ℕ := fun raw => (List.range raw.length).take (fm raw)
  have hq : Poly fq := Poly.list_getD_var hnums c0 c0
  have hn : Poly fn := Poly.list_getD_var hnums c1 c0
  have hm : Poly fm := Poly.list_getD_var hnums c2 c0
  have hqR : Poly fqR := Poly.list_take_comp hallR hq
  have hnR : Poly fnR := Poly.list_take_comp hallR hn
  have hmR : Poly fmR := Poly.list_take_comp hallR hm
  let fH : List Bool → List (List ℕ) := fun raw =>
    (fmR raw).map (fun i => ((parseNums raw).drop 3 |>.drop (i * fn raw)).take (fn raw))
  have hH : Poly fH := by
    have hH_ent := Poly.list_drop_comp (Poly.comp hnums (Poly.fst : Poly (fun p : List Bool × ℕ => p.1)))
      (OAI.MetricKMedian.Binary.Automatic.Poly.const 3)
    have hH_n := Poly.comp hn (Poly.fst : Poly (fun p : List Bool × ℕ => p.1))
    have hH_row := Poly.list_take_comp (Poly.list_drop_comp hH_ent (Poly.nat_mul_comp Poly.snd hH_n)) hH_n
    exact Poly.list_map hH_row hmR
  have hH_all : Poly (fun raw : List Bool => (fH raw).all (fun r => (r.length == fn raw) && r.all (· < fq raw))) := by
    have hH_rall : Poly (fun p : List Bool × List ℕ =>
        (p.2.length == (parseNums p.1).getD 1 0) && p.2.all (· < (parseNums p.1).getD 0 0)) := by
      have ha : Poly (fun p : List Bool × List ℕ => p.2.length == (parseNums p.1).getD 1 0) := by fun_prop
      have hb : Poly (fun p : List Bool × List ℕ => p.2.all (· < (parseNums p.1).getD 0 0)) :=
        Poly.list_all (by fun_prop) Poly.snd
      exact Poly.bool_and_comp ha hb
    exact Poly.list_all hH_rall hH
  let fq3_sel : List Bool → List ℕ := fun raw => solveQ3 (fmR raw) (fqR raw) (fnR raw) (fn raw) (fH raw)
  have hq3_sel : Poly fq3_sel := Poly.solveQ3_comp hmR hqR hnR hn hH
  let fB : List Bool → ℕ := fun raw => 2 * natSize (fqR raw) (fq raw) + 2
  let fT : List Bool → ℕ := fun raw => 4 * fn raw + 2
  let fm_n1 : List Bool → ℕ := fun raw => mBlkCap (fqR raw) (fq raw) (fn raw - 1) (fm raw + 1)
  let fpos0 : List Bool → ℕ := fun raw => 2 * fn raw + fT raw * (fB raw * fm_n1 raw)
  have hB : Poly fB := Poly.nat_add_comp (Poly.nat_mul_comp c2 (Poly.natSize_comp hqR hq)) c2
  have hT : Poly fT := Poly.nat_add_comp (Poly.nat_mul_comp (OAI.MetricKMedian.Binary.Automatic.Poly.const 4) hn) c2
  have hm_n1 : Poly fm_n1 := Poly.mBlkCap_comp hqR hq (Poly.nat_sub_comp hn c1) (Poly.nat_add_comp hm c1)
  have hpos0 : Poly fpos0 := Poly.nat_add_comp (Poly.nat_mul_comp c2 hn)
    (Poly.nat_mul_comp hT (Poly.nat_mul_comp hB hm_n1))
  let fq5_sel : List Bool → List ℕ := fun raw =>
    runQ5 (fmR raw) (fqR raw) (fnR raw) (fq raw) (fn raw) (fB raw) (fT raw) (fm_n1 raw) (fpos0 raw) (fH raw)
  have hq5_sel : Poly fq5_sel := Poly.runQ5_comp hmR hqR hnR hq hn hB hT hm_n1 hpos0 hH
  have hbr0 : Poly (fun raw : List Bool => (fmR raw).map (fun _ => false)) :=
    Poly.list_map (f := fun (_ : List Bool) (_ : ℕ) => false) (by fun_prop) hmR
  have hbr3 : Poly (fun raw : List Bool => (fmR raw).map (fun i => (fq3_sel raw).any (· == i))) := by
    have := Poly.list_any (p := fun (p : List Bool × ℕ) (x : ℕ) => x == p.2)
      (as := fun (p : List Bool × ℕ) => fq3_sel p.1) (by fun_prop) (Poly.comp hq3_sel Poly.fst)
    exact Poly.list_map this hmR
  have hbr5 : Poly (fun raw : List Bool => (fmR raw).map (fun i => (fq5_sel raw).any (· == i))) := by
    have := Poly.list_any (p := fun (p : List Bool × ℕ) (x : ℕ) => x == p.2)
      (as := fun (p : List Bool × ℕ) => fq5_sel p.1) (by fun_prop) (Poly.comp hq5_sel Poly.fst)
    exact Poly.list_map this hmR
  have hbv : Poly (fun raw : List Bool =>
      (3 ≤ fq raw) && (1 ≤ fn raw) && (fq raw < raw.length) && (fn raw < raw.length) && (fm raw < raw.length) &&
      ((fH raw).length == fm raw) && (fH raw).all (fun r => (r.length == fn raw) && r.all (· < fq raw))) := by
    have h1 : Poly (fun raw : List Bool => decide (3 ≤ fq raw)) := by fun_prop
    have h2 : Poly (fun raw : List Bool => decide (1 ≤ fn raw)) := by fun_prop
    have h3 : Poly (fun raw : List Bool => decide (fq raw < raw.length)) := by fun_prop
    have h4 : Poly (fun raw : List Bool => decide (fn raw < raw.length)) := by fun_prop
    have h5 : Poly (fun raw : List Bool => decide (fm raw < raw.length)) := by fun_prop
    have h6 : Poly (fun raw : List Bool => (fH raw).length == fm raw) := Poly.nat_beq_comp (Poly.list_length_comp hH) hm
    exact Poly.bool_and_comp (Poly.bool_and_comp (Poly.bool_and_comp (Poly.bool_and_comp (Poly.bool_and_comp (Poly.bool_and_comp h1 h2) h3) h4) h5) h6) hH_all
  have hc0 := Poly.nat_beq_comp hq c0
  have hc3 := Poly.nat_beq_comp hq (OAI.MetricKMedian.Binary.Automatic.Poly.const 3)
  have hcn3 : Poly (fun raw : List Bool => decide ((fn raw + 1) * (fn raw + 1) ≤ fm raw)) := by fun_prop
  have hc5 : Poly (fun raw : List Bool =>
      (5 ≤ fq raw) && (fB raw < raw.length) && (fpos0 raw + 1 ≤ fm raw)) :=
    Poly.bool_and_comp (Poly.bool_and_comp (by fun_prop) (Poly.nat_lt_comp hB (by fun_prop)))
      (Poly.nat_le_comp (Poly.nat_add_comp hpos0 c1) hm)
  have hbr0_m : Poly (fun raw : List Bool => ((List.range raw.length).take (fn raw)).map (fun _ => false)) :=
    Poly.list_map (f := fun (_ : List Bool) (_ : ℕ) => false) (by fun_prop) hnR
  have hres := Poly.ite hc0 hbr0_m
    (Poly.ite (Poly.bool_not_comp hbv) hbr0
      (Poly.ite hc3 (Poly.ite hcn3 hbr3 hbr0) (Poly.ite hc5 hbr5 hbr0)))
  have hcongr : ∀ {f g : List Bool → List Bool}, (∀ raw, g raw = f raw) →
      Poly g → Poly f := by
    intro f g hfg hg; have : f = g := funext (fun x => (hfg x).symm); rwa [this]
  refine hcongr (fun raw => ?_) hres
  unfold evalUniv; dsimp only [fq, fn, fm, fqR, fnR, fmR, fH, fq3_sel, fB, fT, fm_n1, fpos0, fq5_sel]
  simp only [Bool.and_assoc, decide_eq_true_eq]

end PolyLemmas

end PolySection

section RuntimeBound

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic Polynomial
open F3SubsetSum F3SubsetSum.Supplement

def prependIfNPos (pre : List Bool) : Transducer where
  Q := Bool
  initial := true
  next q b := if q then (false, if b then pre ++ [b] else [b]) else (false, [b])
  finish _ := []

theorem prependIfNPos_run_false (pre w : List Bool) :
    (prependIfNPos pre).run false w = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [Transducer.run, prependIfNPos, Bool.false_eq_true, ↓reduceIte, List.cons_append,
      List.nil_append]
    exact congrArg (b :: ·) ih

theorem prependIfNPos_run_pos (pre w : List Bool) :
    (prependIfNPos pre).run (prependIfNPos pre).initial (true :: w) = pre ++ true :: w := by
  calc (prependIfNPos pre).run (prependIfNPos pre).initial (true :: w)
      = (pre ++ [true]) ++ (prependIfNPos pre).run false w := rfl
    _ = (pre ++ [true]) ++ w := by rw [prependIfNPos_run_false]
    _ = pre ++ true :: w := by simp

theorem prependIfNPos_run_neg (pre w : List Bool) :
    (prependIfNPos pre).run (prependIfNPos pre).initial (false :: w) = false :: w := by
  calc (prependIfNPos pre).run (prependIfNPos pre).initial (false :: w)
      = [false] ++ (prependIfNPos pre).run false w := rfl
    _ = [false] ++ w := by rw [prependIfNPos_run_false]
    _ = false :: w := rfl

def TMof (M : Machine) : Turing.TM2ComputableAux Bool Bool where
  tm := M.tm
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool

theorem outputsWithin_of_trace (M : Machine) (inp out : List Bool) {steps T : ℕ}
    (hT : Trace M.step steps (M.initialCfg inp) (M.finalCfg out)) (hle : steps ≤ T) :
    HMBinPacking.OutputsWithin (TMof M) inp out T := by
  have hev := hT.inTime
  refine ⟨⟨⟨hev.steps, ?_⟩, hev.steps_le_m.trans hle⟩⟩
  have hi : Turing.initList M.tm (List.map (⇑(TMof M).inputAlphabet.symm) inp) = M.initialCfg inp :=
    (congrArg (Turing.initList M.tm) (List.map_id inp)).trans (M.init_eq inp)
  have ho : Option.map (Turing.haltList M.tm) (some (List.map (⇑(TMof M).outputAlphabet.symm) out)) =
      some (M.finalCfg out) :=
    congrArg some ((congrArg (Turing.haltList M.tm) (List.map_id out)).trans (M.halt_eq out))
  exact (congrArg (fun x => (flip bind M.step)^[hev.steps] (some x)) hi).trans
    (hev.evals_in_steps.trans ho.symm)

theorem unaryD_length_eq (k : ℕ) : (unaryD k).length = k + 1 := by
  simp [unaryD, unary]

theorem list_flatMap_length_le {α β : Type*} (l : List α) (f : α → List β) (B : ℕ)
    (hf : ∀ x ∈ l, (f x).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hx := hf x List.mem_cons_self
    have hl := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    calc (f x).length + (l.flatMap f).length ≤ B + l.length * B := by omega
      _ = (l.length + 1) * B := by ring

theorem mid_length_le_1_10 {q n m : ℕ} (hq : 3 ≤ q)
    (hm : q ^ (q ^ 2) * n ^ (1 + (q + 3) / 4) ≤ m) (h : Fin m → Fin n → ZMod q) :
    (if n = 0 then encodeSubsetSumInstance h else unaryD q ++ encodeSubsetSumInstance h).length ≤
      4 * (m + 1) ^ 3 := by
  have hm3 : m + 1 ≤ (m + 1) ^ 3 := by
    have h1 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    calc m + 1 = (m + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (m + 1) * (m + 1) ^ 2 := Nat.mul_le_mul_left _ h1
      _ = (m + 1) ^ 3 := by ring
  by_cases hn0 : n = 0
  · subst hn0
    rw [if_pos rfl]
    unfold encodeSubsetSumInstance
    simp only [List.finRange_zero, List.flatMap_nil, List.length_append, unaryD_length_eq]
    have hnil : ((List.finRange m).flatMap (fun _ : Fin m => ([] : List Bool))).length = 0 := by simp
    rw [hnil]
    have hm13 : 1 ≤ (m + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    calc 0 + 1 + (m + 1) + 0 ≤ (m + 1) ^ 3 + (m + 1) ^ 3 := by omega
      _ ≤ 4 * (m + 1) ^ 3 := by omega
  · rw [if_neg hn0]
    have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hq_pos : 0 < q := by omega
    have _ : NeZero q := ⟨hq_pos.ne'⟩
    have hexp_n : 1 + (q + 3) / 4 ≠ 0 := by omega
    have hpow_q : q ≤ q ^ (q ^ 2) := Nat.le_self_pow (by nlinarith) q
    have hpow_n1 : 1 ≤ n ^ (1 + (q + 3) / 4) := Nat.one_le_pow _ _ hn
    have hpow_q1 : 1 ≤ q ^ (q ^ 2) := Nat.one_le_pow _ _ hq_pos
    have hpow_n : n ≤ n ^ (1 + (q + 3) / 4) := Nat.le_self_pow hexp_n n
    have hqm : q ≤ m := calc
      q = q * 1 := (Nat.mul_one q).symm
      _ ≤ q ^ (q ^ 2) * n ^ (1 + (q + 3) / 4) := Nat.mul_le_mul hpow_q hpow_n1
      _ ≤ m := hm
    have hnm : n ≤ m := calc
      n = 1 * n := (Nat.one_mul n).symm
      _ ≤ q ^ (q ^ 2) * n ^ (1 + (q + 3) / 4) := Nat.mul_le_mul hpow_q1 hpow_n
      _ ≤ m := hm
    have hrow : ∀ i : Fin m, ((List.finRange n).flatMap (fun j => unaryD (h i j).val)).length ≤ n * q := by
      intro i
      have h1 := list_flatMap_length_le (List.finRange n) (fun j => unaryD (h i j).val) q (fun j _ => by
        rw [unaryD_length_eq]
        exact ZMod.val_lt (h i j))
      simpa using h1
    have hmat : ((List.finRange m).flatMap (fun i =>
        (List.finRange n).flatMap (fun j => unaryD (h i j).val))).length ≤ m * (n * q) := by
      have h1 := list_flatMap_length_le (List.finRange m)
        (fun i => (List.finRange n).flatMap (fun j => unaryD (h i j).val)) (n * q) (fun i _ => hrow i)
      simpa using h1
    have hlen : (unaryD q ++ encodeSubsetSumInstance h).length ≤ (q + 1) + (n + 1) + (m + 1) + m * (n * q) := by
      unfold encodeSubsetSumInstance
      simp only [List.length_append, unaryD_length_eq]
      omega
    have hmnq : m * (n * q) ≤ (m + 1) ^ 3 := by
      have h1 : n * q ≤ (m + 1) * (m + 1) := Nat.mul_le_mul (by omega) (by omega)
      calc m * (n * q) ≤ (m + 1) * ((m + 1) * (m + 1)) := Nat.mul_le_mul (by omega) h1
        _ = (m + 1) ^ 3 := by ring
    calc (unaryD q ++ encodeSubsetSumInstance h).length
        ≤ (q + 1) + (n + 1) + (m + 1) + m * (n * q) := hlen
      _ ≤ (m + 1) + (m + 1) + (m + 1) + (m + 1) ^ 3 := by omega
      _ ≤ (m + 1) ^ 3 + (m + 1) ^ 3 + (m + 1) ^ 3 + (m + 1) ^ 3 := by omega
      _ = 4 * (m + 1) ^ 3 := by ring

theorem poly_eval_nat_bound (P : Polynomial ℕ) :
    ∃ C k : ℕ, 0 < C ∧ ∀ x : ℕ, P.eval x ≤ C * (x + 1) ^ k := by
  refine ⟨P.sum (fun _ c => c) + 1, P.natDegree, Nat.succ_pos _, fun x => ?_⟩
  rw [Polynomial.eval_eq_sum]
  calc P.sum (fun i c => c * x ^ i)
      ≤ P.sum (fun _ c => c * (x + 1) ^ P.natDegree) := by
        unfold Polynomial.sum
        refine Finset.sum_le_sum fun i hi => ?_
        have hid : i ≤ P.natDegree := Polynomial.le_natDegree_of_mem_supp _ hi
        have hx1 : x ^ i ≤ (x + 1) ^ i := Nat.pow_le_pow_left (by omega) i
        have hx2 : (x + 1) ^ i ≤ (x + 1) ^ P.natDegree := Nat.pow_le_pow_right (by omega) hid
        exact Nat.mul_le_mul_left _ (hx1.trans hx2)
    _ = (P.sum (fun _ c => c)) * (x + 1) ^ P.natDegree := by
        unfold Polynomial.sum
        rw [← Finset.sum_mul]
    _ ≤ (P.sum (fun _ c => c) + 1) * (x + 1) ^ P.natDegree :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)

theorem poly_compose_bound_1_10 {f : List Bool → List Bool} (hf : Poly f) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
      ∀ (q : ℕ) [Fact q.Prime], 3 ≤ q →
        ∃ (M : Turing.TM2ComputableAux Bool Bool),
          ∀ n m : ℕ, q ^ (q ^ 2) * n ^ (1 + (q + 3) / 4) ≤ m →
            ∀ h : Fin m → Fin n → ZMod q,
              HMBinPacking.OutputsWithin M (encodeSubsetSumInstance h)
                (f (if n = 0 then encodeSubsetSumInstance h else unaryD q ++ encodeSubsetSumInstance h))
                ⌊C * ((m : ℝ) + 1) ^ k⌋₊ := by
  let progUniv : PolyProgram id id f :=
    BooleanLists.packProgram.comp (hf.program.comp BooleanLists.unpackProgram)
  let P_total : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 4 + progUniv.time
  obtain ⟨C0, k0, hC0, hP0⟩ := poly_eval_nat_bound P_total
  refine ⟨((C0 * 5 ^ k0 : ℕ) : ℝ), 3 * k0, by exact_mod_cast (Nat.mul_pos hC0 (Nat.pow_pos (by omega))), ?_⟩
  intro q _ hq
  let T_q := prependIfNPos (unaryD q)
  let M_q := Compose.machine (Transducer.machine T_q) progUniv.machine
  refine ⟨TMof M_q, fun n m hm h => ?_⟩
  let inp := encodeSubsetSumInstance h
  let mid := if n = 0 then inp else unaryD q ++ inp
  have hrun : T_q.run T_q.initial inp = mid := by
    by_cases hn0 : n = 0
    · subst hn0
      have hinp : ∃ w, inp = false :: w := by
        refine ⟨unaryD m ++ [], ?_⟩
        simp [inp, encodeSubsetSumInstance, unaryD, unary]
      obtain ⟨w, hw⟩ := hinp
      dsimp only [mid]
      rw [if_pos rfl, hw, prependIfNPos_run_neg]
    · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hinp : ∃ w, inp = true :: w := by
        rcases Nat.exists_eq_succ_of_ne_zero hn0 with ⟨n', rfl⟩
        refine ⟨List.replicate n' true ++ [false] ++ unaryD m ++
          (List.finRange m).flatMap (fun i => (List.finRange (n' + 1)).flatMap (fun j => unaryD (h i j).val)), ?_⟩
        simp [inp, encodeSubsetSumInstance, unaryD, unary, List.replicate_succ]
      obtain ⟨w, hw⟩ := hinp
      dsimp only [mid]
      rw [if_neg hn0, hw, prependIfNPos_run_pos]
  have h1 := Transducer.run_trace T_q inp
  rw [hrun] at h1
  have hout := progUniv.outputs mid
  change Turing.TM2OutputsInTime progUniv.machine.tm mid (some (f mid)) (progUniv.time.eval mid.length) at hout
  have hev : StateTransition.EvalsToInTime progUniv.machine.step
      (progUniv.machine.initialCfg mid) (some (progUniv.machine.finalCfg (f mid)))
      (progUniv.time.eval mid.length) := by
    refine ⟨⟨hout.steps, ?_⟩, hout.steps_le_m⟩
    have hi : progUniv.machine.initialCfg mid = Turing.initList progUniv.machine.tm mid :=
      (progUniv.machine.init_eq mid).symm
    have ho : Option.map (Turing.haltList progUniv.machine.tm) (some (f mid)) =
        some (progUniv.machine.finalCfg (f mid)) :=
      congrArg some (progUniv.machine.halt_eq (f mid))
    exact (congrArg (fun x => (flip bind progUniv.machine.step)^[hout.steps] (some x)) hi).trans
      (hout.evals_in_steps.trans ho)
  have h2 := Trace.of_inTime hev
  have h12 := Compose.run (Transducer.machine T_q) progUniv.machine h1 h2
  have hmid_len : mid.length ≤ 4 * (m + 1) ^ 3 := mid_length_le_1_10 hq hm h
  have hinp_len : inp.length ≤ mid.length := by
    dsimp [mid]
    split_ifs <;> simp
  have hsteps_le : inp.length + mid.length + 2 + 2 * mid.length + 2 + hev.steps ≤
      P_total.eval mid.length := by
    have hhev := hev.steps_le_m
    simp only [P_total, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hmono : P_total.eval mid.length ≤ P_total.eval (4 * (m + 1) ^ 3) :=
    polynomial_eval_mono P_total hmid_len
  have hpoly : P_total.eval (4 * (m + 1) ^ 3) ≤ C0 * 5 ^ k0 * (m + 1) ^ (3 * k0) := by
    have h1' := hP0 (4 * (m + 1) ^ 3)
    have hbase : 4 * (m + 1) ^ 3 + 1 ≤ 5 * (m + 1) ^ 3 := by
      have hpos : 1 ≤ (m + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
      omega
    calc P_total.eval (4 * (m + 1) ^ 3) ≤ C0 * (4 * (m + 1) ^ 3 + 1) ^ k0 := h1'
      _ ≤ C0 * (5 * (m + 1) ^ 3) ^ k0 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase k0)
      _ = C0 * 5 ^ k0 * (m + 1) ^ (3 * k0) := by rw [mul_pow, ← pow_mul]; ring
  have hfloor : (C0 * 5 ^ k0 * (m + 1) ^ (3 * k0) : ℕ) =
      ⌊((C0 * 5 ^ k0 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ (3 * k0)⌋₊ := by
    have hcast : ((C0 * 5 ^ k0 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ (3 * k0) =
        ((C0 * 5 ^ k0 * (m + 1) ^ (3 * k0) : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, Nat.floor_natCast]
  exact outputsWithin_of_trace M_q inp (f mid) h12
    (by rw [← hfloor]; exact hsteps_le.trans (hmono.trans hpoly))

end RuntimeBound


/-! ## 3. Parsing, Wrappers, and Deterministic Correctness -/

section ParsingAndWrappers

open F3SubsetSum F3SubsetSum.Supplement

theorem stepP_foldl_prefix (acc : ℕ × List ℕ) (w : List Bool) :
    (w.foldl stepP acc).2 = acc.2 ++ (w.foldl stepP (acc.1, [])).2 ∧
    (w.foldl stepP acc).1 = (w.foldl stepP (acc.1, [])).1 := by
  induction w generalizing acc with
  | nil => simp
  | cons b w ih =>
    cases b
    · simp only [List.foldl_cons, stepP, Bool.false_eq_true, ↓reduceIte]
      have h1 := ih (0, acc.2 ++ [acc.1])
      have h2 := ih (0, [acc.1])
      simp only [List.nil_append]
      rw [h1.1, h2.1, List.append_assoc]
      exact ⟨rfl, h1.2.trans h2.2.symm⟩
    · simp only [List.foldl_cons, stepP, ↓reduceIte]
      exact ih (acc.1 + 1, acc.2)

theorem stepP_unary (c k : ℕ) (acc : List ℕ) :
    (unary k).foldl stepP (c, acc) = (c + k, acc) := by
  induction k generalizing c with
  | zero => simp [unary]
  | succ k ih =>
    simp only [unary, List.replicate_succ, List.foldl_cons, stepP, ↓reduceIte]
    change (unary k).foldl stepP (c + 1, acc) = (c + (k + 1), acc)
    rw [ih (c + 1)]
    ext <;> [omega; rfl]

theorem parseNums_unaryD (k : ℕ) (w : List Bool) :
    parseNums (unaryD k ++ w) = k :: parseNums w := by
  unfold parseNums unaryD
  rw [List.append_assoc, List.foldl_append, List.foldl_append, stepP_unary]
  simp only [List.foldl_cons, List.foldl_nil, stepP, Bool.false_eq_true, ↓reduceIte,
    Nat.zero_add, List.nil_append]
  have h := (stepP_foldl_prefix (0, [k]) w).1
  simpa using h

theorem parseNums_flatMap_row {ι : Type*} (l : List ι) (f : ι → ℕ) (w : List Bool) :
    parseNums (l.flatMap (fun x => unaryD (f x)) ++ w) = l.map f ++ parseNums w := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.append_assoc, parseNums_unaryD, List.map_cons, ih]
    rfl

theorem parseNums_flatMap_mat {ι₁ ι₂ : Type*} (l₁ : List ι₁) (l₂ : List ι₂) (f : ι₁ → ι₂ → ℕ)
    (w : List Bool) :
    parseNums (l₁.flatMap (fun i => l₂.flatMap (fun j => unaryD (f i j))) ++ w) =
      l₁.flatMap (fun i => l₂.map (fun j => f i j)) ++ parseNums w := by
  induction l₁ with
  | nil => simp
  | cons i is ih =>
    rw [List.flatMap_cons, List.append_assoc, parseNums_flatMap_row, List.flatMap_cons,
      List.append_assoc, ih]

theorem parseNums_nil : parseNums [] = [] := rfl

theorem parseNums_inst_neg {q m : ℕ} (h : Fin m → Fin 0 → ZMod q) :
    parseNums (encodeSubsetSumInstance h) = [0, m] := by
  unfold encodeSubsetSumInstance
  rw [List.append_assoc, parseNums_unaryD, parseNums_unaryD]
  have h0 : (List.finRange m).flatMap (fun i : Fin m =>
      (List.finRange 0).flatMap (fun j : Fin 0 => unaryD (h i j).val)) = [] := by
    simp
  rw [h0, parseNums_nil]

theorem parseNums_inst_pos {q n m : ℕ} (h : Fin m → Fin n → ZMod q) :
    parseNums (unaryD q ++ encodeSubsetSumInstance h) =
      q :: n :: m :: (List.finRange m).flatMap (fun i => (List.finRange n).map (fun j => (h i j).val)) := by
  unfold encodeSubsetSumInstance
  rw [parseNums_unaryD, List.append_assoc, parseNums_unaryD, parseNums_unaryD]
  have hmat := parseNums_flatMap_mat (List.finRange m) (List.finRange n) (fun i j => (h i j).val) []
  rw [List.append_nil] at hmat
  rw [hmat, parseNums_nil, List.append_nil]

def matOf {q n m : ℕ} (h : Fin m → Fin n → ZMod q) : List (List ℕ) :=
  (List.finRange m).map (fun i => (List.finRange n).map (fun j => (h i j).val))

theorem matOf_length {q n m : ℕ} (h : Fin m → Fin n → ZMod q) :
    (matOf h).length = m := by simp [matOf]

theorem matOf_getD {q n m : ℕ} (h : Fin m → Fin n → ZMod q) (i : ℕ) (hi : i < m) :
    (matOf h).getD i [] = (List.finRange n).map (fun j => (h ⟨i, hi⟩ j).val) := by
  rw [List.getD_eq_getElem _ _ (by rw [matOf_length]; exact hi)]
  simp [matOf]

theorem matOf_spec {q n m : ℕ} (hq : 0 < q) (h : Fin m → Fin n → ZMod q) :
    ∀ i < m, ((matOf h).getD i []).length = n ∧ ∀ a ∈ (matOf h).getD i [], a < q := by
  have _ : NeZero q := ⟨hq.ne'⟩
  intro i hi
  rw [matOf_getD h i hi]
  refine ⟨by simp, fun a ha => ?_⟩
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha
  exact ZMod.val_lt _

theorem parse_mat_eq {q n m L : ℕ} (hmL : m ≤ L) (h : Fin m → Fin n → ZMod q) :
    ((List.range L).take m).map (fun i =>
      (((List.finRange m).flatMap (fun r => (List.finRange n).map (fun j => (h r j).val))).drop
        (i * n)).take n) = matOf h := by
  rw [List.take_range, min_eq_left hmL]
  apply List.ext_getElem (by simp [matOf])
  intro i hi1 hi2
  have him : i < m := by simpa using hi1
  simp only [List.getElem_map, List.getElem_range, matOf, List.getElem_finRange]
  have hprefix_flat : ∀ (k : ℕ), k ≤ m →
      (((List.finRange m).take k).flatMap (fun idx => (List.finRange n).map (fun j => (h idx j).val))).length =
        k * n := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_len : k < (List.finRange m).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hk_len, List.flatMap_append, List.length_append,
        ih (by omega), List.flatMap_singleton, List.length_map, List.length_finRange, Nat.succ_mul]
  have hsplit : (List.finRange m) =
      (List.finRange m).take i ++ (⟨i, him⟩ :: (List.finRange m).drop (i + 1)) := by
    have h1 := List.take_append_drop i (List.finRange m)
    have h2 : (List.finRange m).drop i = ⟨i, him⟩ :: (List.finRange m).drop (i + 1) := by
      have hi_lt : i < (List.finRange m).length := by simp [him]
      rw [List.drop_eq_getElem_cons hi_lt]
      simp
    rw [← h2]; exact h1.symm
  have hpref_len : (((List.finRange m).take i).flatMap
      (fun idx => (List.finRange n).map (fun j => (h idx j).val))).length = i * n :=
    hprefix_flat i him.le
  conv_lhs =>
    rw [hsplit, List.flatMap_append, List.flatMap_cons, List.drop_append, hpref_len,
      Nat.sub_self, List.drop_zero, List.drop_of_length_le hpref_len.le, List.nil_append,
      List.take_left' (by simp)]
  simp

theorem natSize_eq {q : ℕ} (hq : 1 ≤ q) : natSize (List.range q) q = q.size := by
  let f : ℕ × ℕ → ℕ → ℕ × ℕ := fun st _ =>
    if (st.2 ≤ q) && (st.1 ≤ q) then (st.1 + 1, min (st.2 * 2) (q + 1)) else st
  have hlt_size : ∀ k ≤ q.size, (List.range k).foldl f (0, 1) = (k, min (2 ^ k) (q + 1)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, Nat.pow_zero]
      rw [min_eq_left (by omega)]
    | succ k ih =>
      rw [List.range_succ, List.foldl_concat, ih (by omega)]
      have h2k_le : 2 ^ k ≤ q := by
        by_contra hgt
        have hlt : q < 2 ^ k := by omega
        have hs : q.size ≤ k := Nat.size_le.2 hlt
        omega
      have hk_le : k ≤ q := (by omega : k ≤ q.size).trans (Nat.size_le.2 Nat.lt_two_pow_self)
      have hmin : min (2 ^ k) (q + 1) = 2 ^ k := min_eq_left (by omega)
      dsimp only [f]
      rw [hmin, if_pos (by simp [h2k_le, hk_le])]
      rw [Nat.pow_succ]
  have hs_le : q.size ≤ q := Nat.size_le.2 Nat.lt_two_pow_self
  have hqs := hlt_size q.size le_rfl
  have hq_lt : q < 2 ^ q.size := Nat.lt_size_self q
  rw [min_eq_right (by omega)] at hqs
  have hge_size : ∀ k, q.size ≤ k → (List.range k).foldl f (0, 1) = (q.size, q + 1) := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => simpa using hqs
    | succ d ih =>
      rw [← add_assoc, List.range_succ, List.foldl_concat, ih (by omega)]
      dsimp only [f]
      rw [if_neg (by simp)]
  exact congrArg Prod.fst (hge_size q hs_le)

theorem mBlkCap_eq_mBlk {q d' cap : ℕ} (hq : 5 ≤ q) (hcap : T10Prob.mBlk q d' ≤ cap) :
    mBlkCap (List.range q) q d' cap = T10Prob.mBlk q d' := by
  unfold mBlkCap T10Prob.mBlk
  dsimp only
  set k := (q + 3) / 4
  set p := k - 1
  have hk2 : 2 ≤ k := by omega
  have hp1 : 1 ≤ p := by omega
  have hkp : k = p + 1 := by omega
  have hp_le_q : p ≤ q := by omega
  rw [List.take_range, min_eq_left hp_le_q]
  let P : ℕ → ℕ := fun j => ∏ i ∈ Finset.range j, (p ^ i * d' + k)
  have hP_le : ∀ j ≤ p, P j ≤ P p := by
    intro j hj
    dsimp only [P]
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_of_le hj
    suffices hsub : ∀ d_m, ∏ i ∈ Finset.range j, (p ^ i * d' + k) ≤
        ∏ i ∈ Finset.range (j + d_m), (p ^ i * d' + k) from hm_eq ▸ hsub m
    intro d_m
    induction d_m with
    | zero => simp
    | succ d_m ih =>
      rw [← add_assoc, Finset.prod_range_succ]
      have h2 : 1 ≤ p ^ (j + d_m) * d' + k := by omega
      calc ∏ i ∈ Finset.range j, (p ^ i * d' + k)
          ≤ (∏ i ∈ Finset.range (j + d_m), (p ^ i * d' + k)) * 1 := by simpa using ih
        _ ≤ (∏ i ∈ Finset.range (j + d_m), (p ^ i * d' + k)) * (p ^ (j + d_m) * d' + k) :=
          Nat.mul_le_mul_left _ h2
  have hPp_le_cap : P p ≤ cap := by
    have h1 : 1 ≤ d' + 1 := Nat.succ_pos _
    calc P p = 1 * P p := (one_mul _).symm
      _ ≤ (d' + 1) * P p := Nat.mul_le_mul_right _ h1
      _ ≤ cap := hcap
  have hp_pow_le_Pp : ∀ j ≤ p, p ^ j ≤ P p := by
    intro j hj
    have hpow_j : p ^ j ≤ p ^ p := Nat.pow_le_pow_right hp1 hj
    have hk_pow : p ^ p ≤ k ^ p := Nat.pow_le_pow_left (by omega) p
    have hkp_le : k ^ p ≤ P p := by
      calc k ^ p = ∏ _i ∈ Finset.range p, k := by rw [Finset.prod_const, Finset.card_range]
        _ ≤ P p := Finset.prod_le_prod' (fun i _ => by omega)
    exact hpow_j.trans (hk_pow.trans hkp_le)
  have hterm_le_Pp : ∀ j < p, p ^ j * d' + k ≤ P p := by
    intro j hj
    have hsplit : P p = (∏ i ∈ (Finset.range p).erase j, (p ^ i * d' + k)) * (p ^ j * d' + k) := by
      rw [mul_comm]
      exact (Finset.mul_prod_erase (Finset.range p) (fun i => p ^ i * d' + k) (Finset.mem_range.2 hj)).symm
    have hpos : 1 ≤ ∏ i ∈ (Finset.range p).erase j, (p ^ i * d' + k) :=
      Finset.one_le_prod' (fun i _ => by omega)
    calc p ^ j * d' + k = 1 * (p ^ j * d' + k) := (one_mul _).symm
      _ ≤ (∏ i ∈ (Finset.range p).erase j, (p ^ i * d' + k)) * (p ^ j * d' + k) :=
          Nat.mul_le_mul_right _ hpos
      _ = P p := hsplit.symm
  let step : ℕ × ℕ → ℕ → ℕ × ℕ := fun st _ =>
    (mulCap cap st.1 (min (mulCap cap st.2 d' + k) cap), mulCap cap st.2 p)
  have hfold : ∀ j ≤ p, (List.range j).foldl step (1, 1) = (P j, p ^ j) := by
    intro j hj
    induction j with
    | zero => simp [P]
    | succ j ih =>
      rw [List.range_succ, List.foldl_concat, ih (by omega)]
      dsimp only [step, mulCap]
      have h1 : p ^ j * d' ≤ cap := by
        have := (hterm_le_Pp j (by omega)).trans hPp_le_cap
        omega
      have h2 : p ^ j * d' + k ≤ cap := (hterm_le_Pp j (by omega)).trans hPp_le_cap
      have h3 : P j * (p ^ j * d' + k) ≤ cap := by
        have heq : P j * (p ^ j * d' + k) = P (j + 1) := (Finset.prod_range_succ _ j).symm
        rw [heq]
        exact (hP_le (j + 1) hj).trans hPp_le_cap
      have h4 : p ^ j * p ≤ cap := by
        rw [← Nat.pow_succ]
        exact (hp_pow_le_Pp (j + 1) hj).trans hPp_le_cap
      rw [min_eq_left h1, min_eq_left h2, min_eq_left h3, min_eq_left h4, ← Finset.prod_range_succ,
        ← Nat.pow_succ]
  rw [hfold p le_rfl]
  dsimp only [mulCap]
  exact min_eq_left hcap

theorem mBlkNat_eq_mBlk {q d' : ℕ} (hq : 5 ≤ q) :
    T10Signed.mBlkNat q d' = T10Prob.mBlk q d' := by
  rw [mBlkNat_eq, batchSzNat_eq, remBatchProd_zero]
  unfold T10Prob.mBlk
  dsimp only
  congr 1
  set p := (q + 3) / 4 - 1
  have hkp : (q + 3) / 4 = p + 1 := by omega
  rw [hkp]
  clear hkp
  have hgen : ∀ (p₀ m : ℕ),
      ((List.range m).map (fun j => p₀ ^ j * d' + (p₀ + 1))).prod =
        ∏ j ∈ Finset.range m, (p₀ ^ j * d' + (p₀ + 1)) := by
    intro p₀ m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        Finset.prod_range_succ, ih]
  exact hgen p p

theorem sumModQ_spec {q : ℕ} (hq : 0 < q) (xs : List ℕ) :
    sumModQ q xs < q ∧ ((sumModQ q xs : ℕ) : ZMod q) = (xs.map (fun a : ℕ => (a : ZMod q))).sum := by
  have hgen : ∀ (init : ℕ) (hinit : init < q),
      xs.foldl (addq q) init < q ∧
      ((xs.foldl (addq q) init : ℕ) : ZMod q) = (init : ZMod q) + (xs.map (fun a : ℕ => (a : ZMod q))).sum := by
    induction xs with
    | nil =>
      intro init hinit
      simp [hinit]
    | cons x xs ih =>
      intro init hinit
      simp only [List.foldl_cons]
      have h1 := ih (addq q init x) (addq_lt hq _ _)
      refine ⟨h1.1, ?_⟩
      have hcons : ((x :: xs).map (fun a : ℕ => (a : ZMod q))).sum =
          (x : ZMod q) + (xs.map (fun a : ℕ => (a : ZMod q))).sum := rfl
      rw [h1.2, cast_addq hq.ne', hcons, add_assoc]
  have h0 := hgen 0 hq
  simpa [sumModQ] using h0

theorem vsum_range_spec {q n : ℕ} (hq : 0 < q) (vs : List (List ℕ))
    (hvs : ∀ v ∈ vs, v.length = n ∧ ∀ a ∈ v, a < q) :
    (vsum q (List.range n) vs).length = n ∧
    (∀ a ∈ vsum q (List.range n) vs, a < q) ∧
    toV q (vsum q (List.range n) vs) = (vs.map (toV q)).sum := by
  have hgen : ∀ (vs : List (List ℕ)), (∀ v ∈ vs, v.length = n ∧ ∀ a ∈ v, a < q) →
      ∀ (acc : List ℕ), acc.length = n → (∀ a ∈ acc, a < q) →
      (vs.foldl (vadd q) acc).length = n ∧
      (∀ a ∈ vs.foldl (vadd q) acc, a < q) ∧
      toV q (vs.foldl (vadd q) acc) = toV q acc + (vs.map (toV q)).sum := by
    intro vs'
    induction vs' with
    | nil =>
      intro _ acc hlen hlt
      refine ⟨hlen, hlt, by simp⟩
    | cons v vs' ih =>
      intro hvs' acc hlen hlt
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hv := hvs' v List.mem_cons_self
      have h1 := ih (fun w hw => hvs' w (List.mem_cons_of_mem _ hw)) (vadd q acc v)
        (by rw [length_vadd q acc v (hlen.trans hv.1.symm)]; exact hlen)
        (vadd_lt hq acc v)
      refine ⟨h1.1, h1.2.1, ?_⟩
      rw [h1.2.2, toV_vadd hq.ne' acc v (hlen.trans hv.1.symm), add_assoc]
  have h0 := hgen vs hvs (vzero (List.range n)) (length_vzero_range n) (vzero_lt hq _)
  rw [toV_vzero, zero_add] at h0
  exact h0

private theorem okExtract_nil (q n M : ℕ) : okExtract q n M ([], []) = true := by
  simp [okExtract]

theorem extractBasisP_eq {q n m L : ℕ} [Fact q.Prime] (hq : 2 ≤ q) (hmL : m ≤ L)
    (basIn : List (List ℕ)) (hblen : basIn.length = m)
    (hb : ∀ idx < m, (basIn.getD idx []).length = n ∧ ∀ a ∈ basIn.getD idx [], a < q) :
    extractBasisP (List.range L) (List.range q) (List.range n) q n basIn =
      extractBasis (List.range L) (List.range q) (List.range n) q n basIn := by
  unfold extractBasisP extractBasis
  have hnRange : min n (List.range n).length = n := by simp
  have hprefix : ∀ t ≤ m,
      (List.range t).foldl (extractBasisStepP (List.range q) (List.range n) q n basIn) ([], []) =
      (List.range t).foldl (extractBasisStep (List.range q) (List.range n) q n basIn) ([], []) ∧
      ExtractInv q n basIn t ((List.range t).foldl (extractBasisStep (List.range q) (List.range n) q n basIn) ([], [])) := by
    intro t ht
    induction t with
    | zero =>
      rw [List.range_zero]
      repeat rw [List.foldl_nil]
      refine ⟨rfl, rfl, Nat.zero_le n, fun _ h => by simp at h, trivial, fun _ h => by simp at h,
        fun _ h => by simp at h, fun _ h => by simp at h, List.nodup_nil, fun _ h => by simp at h, ?_⟩
      have h1 : vecs q [] = ∅ := by ext x; simp [vecs]
      have h2 : {v : ℕ → ZMod q | ∃ idx < 0, v = toV q (basIn.getD idx [])} = ∅ := by ext x; simp
      rw [h1, h2]
    | succ t ih =>
      obtain ⟨ih_eq, ih_inv⟩ := ih (by omega)
      simp only [List.range_succ, List.foldl_concat]
      rw [ih_eq]
      have hnext_inv := extractBasisStep_preserves hq basIn hblen hb t (by omega) _ ih_inv
      have hok : okExtract q (min n (List.range n).length) basIn.length
          (extractBasisStep (List.range q) (List.range n) q n basIn
            ((List.range t).foldl (extractBasisStep (List.range q) (List.range n) q n basIn) ([], [])) t) = true := by
        rw [hnRange]
        rcases hnext_inv with ⟨hlen_eq, hle_n, hsh, _, hent, _, _, _, hlt_i, _⟩
        unfold okExtract
        rw [hblen]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]
        refine ⟨hle_n, by rw [← hlen_eq]; exact hle_n, fun row hrow => ?_, fun idx hidx => ?_⟩
        · have hs := hsh row hrow
          have he := hent row hrow
          exact ⟨hs.2.2.le, hs.1.le, hs.2.1.le, fun a ha => (he.1 a ha).le, fun a ha => (he.2 a ha).le⟩
        · exact (hlt_i idx hidx).le.trans (by omega)
      refine ⟨?_, hnext_inv⟩
      unfold extractBasisStepP
      exact if_pos hok
  have hmRange : (List.range L).take basIn.length = List.range m := by
    rw [hblen, List.take_range, min_eq_left hmL]
  rw [hmRange]
  exact (hprefix m le_rfl).1

theorem findANontrivDepP_eq {q D E L : ℕ} [Fact q.Prime] (hq : 2 ≤ q) (hqL : q ≤ L) (hEL : E ≤ L)
    (hDE : D < E) (V : List (List ℕ)) (hVlen : V.length = E)
    (hV : ∀ idx < E, (V.getD idx []).length = D ∧ ∀ a ∈ V.getD idx [], a < q) (reps : List ℕ) :
    findANontrivDepP (List.range L) (List.range q) q D V reps =
      findANontrivDep (List.range L) (List.range q) q D V reps := by
  have hmin : min D V.length = D := min_eq_left (by omega)
  have hprefix : ∀ t ≤ E,
      (List.range t).foldl (depBasisStepP (List.range L) (List.range q) q D V) ([], []) =
      (List.range t).foldl (depBasisStep (List.range L) (List.range q) q D V) ([], []) ∧
      FindBasisInv q D E V t ((List.range t).foldl (depBasisStep (List.range L) (List.range q) q D V) ([], [])) := by
    intro t ht
    induction t with
    | zero =>
      rw [List.range_zero, List.foldl_nil]
      refine ⟨rfl, rfl, fun _ h => by simp at h, trivial, fun _ h => by simp at h,
        fun _ h => by simp at h, List.nodup_nil, fun _ h => by simp at h,
        fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩
    | succ t ih =>
      obtain ⟨ih_eq, ih_inv⟩ := ih (by omega)
      simp only [List.range_succ, List.foldl_concat]
      rw [ih_eq]
      have hnext_inv := depBasisStep_preserves hq hqL hEL V hVlen hV t (by omega) _ ih_inv
      have hok : okFindBasis q (min D V.length) V.length
          (depBasisStep (List.range L) (List.range q) q D V
            ((List.range t).foldl (depBasisStep (List.range L) (List.range q) q D V) ([], [])) t) = true := by
        rw [hmin]
        rcases hnext_inv with ⟨hcard, hsh, hech, hent, _, _, hlt_idx, _, _, _⟩
        have hnd_piv := (echelon_pivots_nodup hq _ hsh hech).2
        unfold okFindBasis
        rw [hVlen]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]
        refine ⟨hnd_piv, fun row hrow => ?_, by omega, fun j hj => (hlt_idx j hj).le.trans (by omega)⟩
        have hs := hsh row hrow
        have he := hent row hrow
        exact ⟨hs.2.2.le, hs.1.le, hs.2.1.le, fun a ha => (he.1 a ha).le, fun a ha => (he.2 a ha).le⟩
      refine ⟨?_, hnext_inv⟩
      unfold depBasisStepP
      exact if_pos hok
  have heRange : (List.range L).take V.length = List.range E := by
    rw [hVlen, List.take_range, min_eq_left hEL]
  have hst_eq := (hprefix E le_rfl).1
  unfold findANontrivDepP findANontrivDep
  dsimp only
  rw [heRange, hst_eq]

theorem subsetSumDPP_eq (q : ℕ) (hq : 1 ≤ q) (betas : List ℕ) :
    subsetSumDPP (List.range q) q betas = subsetSumDP (List.range q) q betas := by
  unfold subsetSumDPP subsetSumDP
  have hmin : min q (List.range q).length = q := by simp
  have hstep_eq : ∀ (dp : List (Bool × List ℕ)) (jb : ℕ × ℕ),
      dpStepP (List.range q) q betas.length dp jb = dpStep (List.range q) q betas.length dp jb := by
    intro dp jb
    unfold dpStepP
    rw [hmin]
    have hok_self : okDP q betas.length (dpStep (List.range q) q betas.length dp jb) = true := by
      unfold dpStep
      dsimp only
      have hq0 : (q == 0) = false := beq_false_of_ne (by omega)
      simp only [hq0, Bool.false_eq_true, ↓reduceIte]
      split_ifs with h_if
      · exact h_if
      · simp [okDP]
    exact if_pos hok_self
  dsimp only
  congr 1
  funext dp jb
  exact hstep_eq dp jb

theorem redStepNodeP_eq {L q p d' : ℕ} [Fact q.Prime] (hq : 5 ≤ q) (hd' : 1 ≤ d')
    (hqL : q ≤ L) (hbatchL : batchSzNat q d' ≤ L)
    (V : List (List ℕ)) (hVlen : V.length = batchSzNat q d')
    (hV : ∀ idx < batchSzNat q d', (V.getD idx []).length = d' ∧ ∀ a ∈ V.getD idx [], a < q)
    (hp : p = (q + 3) / 4 - 1) (reps : List ℕ) (hreps : reps = aReps (List.range q) q) :
    let initNodes : List Node := ((List.range L).take V.length).map (fun idx => (V.getD idx [], [(idx, [], [], [])]))
    ((List.range L).take p).foldl (redStepNodeP (List.range L) (List.range q) q p reps L) (initNodes, d') =
    ((List.range L).take p).foldl (redStepNode (List.range L) (List.range q) q p reps L) (initNodes, d') := by
  intro initNodes
  have hp1 : 1 ≤ p := by omega
  have hpL : p ≤ L := by omega
  have hp_min : min p (List.range L).length = p := by simp [hpL]
  have hL_min : min L (List.range L).length = L := by simp
  have hvRange : (List.range L).take V.length = List.range V.length := by
    rw [List.take_range, min_eq_left (by omega)]
  have hpRange : (List.range L).take p = List.range p := by
    rw [List.take_range, min_eq_left hpL]
  have hinit_eq : initNodes = (List.range V.length).map (fun idx => (V.getD idx [], [(idx, [], [], [])])) := by
    dsimp only [initNodes]; rw [hvRange]
  have hinv0 : RedNodesInv q p d' reps V 0 (initNodes, d') := by
    rw [hinit_eq]
    refine ⟨by simp, by rw [List.length_map, List.length_range, hVlen, batchSzNat_eq, ← hp], ?_, ?_, ?_, ?_, ?_⟩
    · intro nd hnd
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.1 hnd
      rw [List.mem_range] at hidx
      have hVi := hV idx (by omega)
      refine ⟨by simpa using hVi.1, hVi.2, ?_⟩
      intro lf hlf
      rw [List.mem_singleton] at hlf; subst hlf
      refine ⟨hidx, rfl, rfl, rfl, fun c hc => by simp at hc, fun b hb => by simp at hb, fun m hm => by omega⟩
    · have hflat : (((List.range V.length).map (fun idx => (V.getD idx [], ([(idx, [], [], [])] : List Leaf)))).flatMap
          Prod.snd).map Prod.fst = List.range V.length := by
        rw [List.flatMap_map]
        induction List.range V.length with
        | nil => rfl
        | cons x xs ih => simp [ih]
      rw [hflat]; exact List.nodup_range
    · intro nd hnd lbls hlen _
      obtain ⟨idx, _, rfl⟩ := List.mem_map.1 hnd
      rw [List.length_eq_zero_iff] at hlen; subst hlen
      exact ⟨(idx, [], [], []), List.mem_singleton.2 rfl, rfl⟩
    · intro nd hnd lbls hlen _ j _
      obtain ⟨idx, _, rfl⟩ := List.mem_map.1 hnd
      rw [List.length_eq_zero_iff] at hlen; subst hlen
      dsimp only; rw [List.map_singleton, List.sum_singleton, if_pos rfl]
      unfold Xnode leafTerm posLbls
      have hp1_eq : ((prodBts q [] : ℕ) : ZMod q) = 1 := by simp [prodBts]
      simp [hp1_eq]
    · intro _ _ m hm; omega
  have hprefix : ∀ t ≤ p,
      (List.range t).foldl (redStepNodeP (List.range L) (List.range q) q p reps L) (initNodes, d') =
      (List.range t).foldl (redStepNode (List.range L) (List.range q) q p reps L) (initNodes, d') ∧
      RedNodesInv q p d' reps V t
        ((List.range t).foldl (redStepNode (List.range L) (List.range q) q p reps L) (initNodes, d')) := by
    intro t ht
    induction t with
    | zero =>
      rw [List.range_zero, List.foldl_nil]
      exact ⟨rfl, hinv0⟩
    | succ t ih =>
      obtain ⟨ih_eq, ih_inv⟩ := ih (by omega)
      simp only [List.range_succ, List.foldl_concat]
      rw [ih_eq]
      have hnext_inv := redStepNode_preserves hq hp hd' hqL hbatchL V hVlen reps hreps (by omega : t < p) _ ih_inv t
      refine ⟨?_, hnext_inv⟩
      set st := (List.range t).foldl (redStepNode (List.range L) (List.range q) q p reps L) (initNodes, d')
      rcases ih_inv with ⟨hD, hlen, hwf, _, _, _, _⟩
      set chunkSz := st.2 + (p + 1)
      set numChunks := if chunkSz == 0 then 0 else st.1.length / chunkSz
      have hchunkSz_eq : chunkSz = chunkSzAt p d' t := by dsimp only [chunkSz, chunkSzAt]; rw [hD]
      have hnumChunks_eq : numChunks = remBatchProd p d' (t + 1) := by
        dsimp only [numChunks]
        have hpos : chunkSz ≠ 0 := by rw [hchunkSz_eq]; unfold chunkSzAt; omega
        rw [if_neg (by simp [hpos]), hlen, hchunkSz_eq, remBatchProd_step (by omega),
          Nat.mul_div_cancel_left _ (by unfold chunkSzAt; omega)]
      have hrem0L : remBatchProd p d' 0 ≤ L := by
        rw [hp, ← batchSzNat_eq]; exact hbatchL
      have hnumChunks_le : numChunks ≤ L := by
        rw [hnumChunks_eq]
        exact (remBatchProd_le_batch (p := p) (d' := d') (by omega : t + 1 ≤ p)).trans hrem0L
      have hmap_eq : (List.range numChunks).map (fun c =>
            redChunkP (List.range L) (List.range q) q p st.2 reps ((st.1.drop (c * chunkSz)).take chunkSz)) =
          (List.range numChunks).map (fun c =>
            redChunk (List.range L) (List.range q) q p st.2 reps ((st.1.drop (c * chunkSz)).take chunkSz)) := by
        refine List.map_congr_left fun c hc => ?_
        rw [List.mem_range] at hc
        set ch := (st.1.drop (c * chunkSz)).take chunkSz
        have hmul_le : (c + 1) * chunkSz ≤ st.1.length := by
          rw [hlen, hchunkSz_eq, remBatchProd_step (by omega), ← hnumChunks_eq,
            mul_comm (chunkSzAt p d' t) numChunks]
          exact Nat.mul_le_mul_right _ hc
        have hch_len : ch.length = chunkSz := by
          dsimp only [ch]
          rw [List.length_take, List.length_drop, min_eq_left]
          rw [Nat.succ_mul] at hmul_le; omega
        have hch_vecs_len : (ch.map Prod.fst).length = chunkSz := by simp [hch_len]
        have hch_lt_L : chunkSz ≤ L := by
          rw [hchunkSz_eq]
          exact (chunkSzAt_le_remBatchProd (p := p) (d' := d') (by omega)).trans
            ((remBatchProd_le_batch (p := p) (d' := d') (by omega)).trans hrem0L)
        have hD_lt_ch : st.2 < chunkSz := by dsimp only [chunkSz]; omega
        have hch_vecs : ∀ idx < chunkSz,
            ((ch.map Prod.fst).getD idx []).length = st.2 ∧
            ∀ a ∈ (ch.map Prod.fst).getD idx [], a < q := by
          intro idx hidx
          have hmem : ch.getD idx ([], []) ∈ st.1 := by
            rw [List.getD_eq_getElem ch ([], []) (by rw [hch_len]; exact hidx)]
            exact List.mem_of_mem_drop (List.mem_of_mem_take (List.getElem_mem _))
          have hget : (ch.map Prod.fst).getD idx [] = (ch.getD idx ([], [])).1 := by
            rw [List.getD_eq_getElem _ [] (by rw [hch_vecs_len]; exact hidx), List.getElem_map,
              ← List.getD_eq_getElem ch ([], []) (by rw [hch_len]; exact hidx)]
          rw [hget, hD]
          exact ⟨(hwf _ hmem).1, (hwf _ hmem).2.1⟩
        unfold redChunkP redChunk
        dsimp only
        rw [findANontrivDepP_eq (by omega) hqL (by omega) hD_lt_ch (ch.map Prod.fst) hch_vecs_len hch_vecs reps]
      unfold redStepNodeP redStepNode
      dsimp only
      rw [hp_min, hL_min, List.take_range, min_eq_left hnumChunks_le]
      change (if okNodes L q p ((List.range numChunks).map fun c =>
          redChunkP (List.range L) (List.range q) q p st.2 reps ((st.1.drop (c * chunkSz)).take chunkSz)) &&
          (st.2 * p ≤ L) then
        ((List.range numChunks).map fun c =>
          redChunkP (List.range L) (List.range q) q p st.2 reps ((st.1.drop (c * chunkSz)).take chunkSz),
         st.2 * p) else ([], 0)) =
        (if okNodes L q p ((List.range numChunks).map fun c =>
          redChunk (List.range L) (List.range q) q p st.2 reps ((st.1.drop (c * chunkSz)).take chunkSz)) &&
          (st.2 * p ≤ L) then
        ((List.range numChunks).map fun c =>
          redChunk (List.range L) (List.range q) q p st.2 reps ((st.1.drop (c * chunkSz)).take chunkSz),
         st.2 * p) else ([], 0))
      rw [hmap_eq]
  rw [hpRange]
  exact (hprefix p le_rfl).1

theorem signedZeroSumP_eq {q d' L : ℕ} [Fact q.Prime] (hq : 5 ≤ q) (hqL : q ≤ L)
    (hmL : T10Signed.mBlkNat q d' ≤ L) (V : List (List ℕ)) (hVlen : V.length = T10Signed.mBlkNat q d')
    (hV : ∀ idx < T10Signed.mBlkNat q d', (V.getD idx []).length = d' ∧ ∀ a ∈ V.getD idx [], a < q) :
    signedZeroSumP (List.range L) (List.range q) q d' V =
      signedZeroSum (List.range L) (List.range q) q d' V := by
  by_cases hd0 : d' = 0
  · subst hd0; simp [signedZeroSumP, signedZeroSum]
  · have hd' : 1 ≤ d' := Nat.pos_of_ne_zero hd0
    have hbatchL : batchSzNat q d' ≤ L := (batchSzNat_le_mBlkNat q d').trans hmL
    have hVb_len : ∀ b < d' + 1, ((V.drop (b * (V.length / (d' + 1)))).take (V.length / (d' + 1))).length =
        batchSzNat q d' := by
      intro b hb
      rw [hVlen, mBlkNat_eq, Nat.mul_div_cancel_left _ (Nat.succ_pos d'), List.length_take, List.length_drop,
        hVlen, mBlkNat_eq, min_eq_left]
      have hmul : (b + 1) * batchSzNat q d' ≤ (d' + 1) * batchSzNat q d' := Nat.mul_le_mul_right _ hb
      rw [Nat.succ_mul] at hmul; omega
    have hVb_spec : ∀ b < d' + 1, ∀ idx < batchSzNat q d',
        (((V.drop (b * (V.length / (d' + 1)))).take (V.length / (d' + 1))).getD idx []).length = d' ∧
        ∀ a ∈ ((V.drop (b * (V.length / (d' + 1)))).take (V.length / (d' + 1))).getD idx [], a < q := by
      intro b hb idx hidx
      have hdiv : V.length / (d' + 1) = batchSzNat q d' := by
        rw [hVlen, mBlkNat_eq, Nat.mul_div_cancel_left _ (Nat.succ_pos d')]
      rw [hdiv]
      have hlt : b * batchSzNat q d' + idx < T10Signed.mBlkNat q d' := by
        rw [mBlkNat_eq]
        have hmul : (b + 1) * batchSzNat q d' ≤ (d' + 1) * batchSzNat q d' := Nat.mul_le_mul_right _ hb
        rw [Nat.succ_mul] at hmul; omega
      rw [List.getD_eq_getElem _ [] (by rw [← hdiv, hVb_len b hb]; exact hidx), List.getElem_take,
        List.getElem_drop, ← List.getD_eq_getElem V [] (by rw [hVlen]; exact hlt)]
      exact hV _ hlt
    have hdpL : d' + 1 ≤ L := by
      have h1 : d' + 1 ≤ (d' + 1) * batchSzNat q d' := Nat.le_mul_of_pos_right _ (batchSzNat_pos q d')
      rw [← mBlkNat_eq] at h1; exact h1.trans hmL
    unfold signedZeroSumP signedZeroSum
    simp only [beq_iff_eq, hd0, ↓reduceIte]
    rw [List.take_range, min_eq_left hdpL]
    have hbatches_eq : (List.range (d' + 1)).map (fun b =>
          buildReducibleP (List.range L) (List.range q) q ((q + 3) / 4 - 1) d' (aReps (List.range q) q)
            ((V.drop (b * (V.length / (d' + 1)))).take (V.length / (d' + 1)))) =
        (List.range (d' + 1)).map (fun b =>
          buildReducible (List.range L) (List.range q) q ((q + 3) / 4 - 1) d' (aReps (List.range q) q)
            ((V.drop (b * (V.length / (d' + 1)))).take (V.length / (d' + 1)))) := by
      refine List.map_congr_left fun b hb => ?_
      rw [List.mem_range] at hb
      unfold buildReducibleP buildReducible
      dsimp only
      rw [List.length_range]
      rw [redStepNodeP_eq hq hd' hqL hbatchL _ (hVb_len b hb) (hVb_spec b hb) rfl (aReps (List.range q) q) rfl]
    rw [hbatches_eq]

end ParsingAndWrappers

section AlgoAndDeterministic

open F3SubsetSum F3SubsetSum.Supplement

noncomputable def alg (q n m : ℕ) (h : Fin m → Fin n → ZMod q) : Finset (Fin m) :=
  if n = 0 then ∅
  else if q = 3 then
    if (n + 1) * (n + 1) ≤ m then
      let sel := solveQ3 (List.range m) (List.range 3) (List.range n) n (matOf h)
      Finset.univ.filter (fun i : Fin m => sel.any (· == i.1))
    else ∅
  else if 5 ≤ q then
    let B := 2 * q.size + 2
    let T := 4 * n + 2
    let m_n1 := T10Prob.mBlk q (n - 1)
    let pos0 := 2 * n + T * (B * m_n1)
    if pos0 + 1 ≤ m then
      let sel := runQ5 (List.range m) (List.range q) (List.range n) q n B T m_n1 pos0 (matOf h)
      Finset.univ.filter (fun i : Fin m => sel.any (· == i.1))
    else ∅
  else ∅

theorem evalUniv_encodeSubset {q : ℕ} [Fact q.Prime] (hq : 3 ≤ q) {n m : ℕ}
    (hm : q ^ (q ^ 2) * n ^ (1 + (q + 3) / 4) ≤ m) (h : Fin m → Fin n → ZMod q) :
    evalUniv (if n = 0 then encodeSubsetSumInstance h else unaryD q ++ encodeSubsetSumInstance h) =
      encodeSubset (alg q n m h) := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [if_pos rfl]
    have hm_len : m < (encodeSubsetSumInstance h).length := by
      unfold encodeSubsetSumInstance
      simp only [List.length_append, unaryD_length_eq]
      omega
    unfold evalUniv
    dsimp only
    rw [parseNums_inst_neg, List.getD_cons_zero, beq_self_eq_true, if_pos rfl,
      List.getD_cons_succ, List.getD_cons_zero, List.take_range, min_eq_left hm_len.le]
    simp only [alg, ↓reduceIte, encodeSubset]
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hq_pos : 0 < q := by omega
    have hpow_q : q ≤ q ^ (q ^ 2) := Nat.le_self_pow (by nlinarith) q
    have hpow_n1 : 1 ≤ n ^ (1 + (q + 3) / 4) := Nat.one_le_pow _ _ hn
    have hpow_q1 : 1 ≤ q ^ (q ^ 2) := Nat.one_le_pow _ _ hq_pos
    have hpow_n : n ≤ n ^ (1 + (q + 3) / 4) := Nat.le_self_pow (by omega) n
    have hqm : q ≤ m := le_trans (by simpa using Nat.mul_le_mul hpow_q hpow_n1) hm
    have hnm : n ≤ m := le_trans (by simpa using Nat.mul_le_mul hpow_q1 hpow_n) hm
    rw [if_neg hn0]
    let raw := unaryD q ++ encodeSubsetSumInstance h
    have hraw_len : q + 1 + (n + 1) + (m + 1) ≤ raw.length := by
      dsimp only [raw, encodeSubsetSumInstance]
      simp only [List.length_append, unaryD_length_eq]
      omega
    have hqL : q < raw.length := by omega
    have hnL : n < raw.length := by omega
    have hmL : m < raw.length := by omega
    have hH_parse : ((List.range raw.length).take m).map (fun i =>
        (((parseNums raw).drop 3).drop (i * n)).take n) = matOf h := by
      rw [parseNums_inst_pos]
      exact parse_mat_eq hmL.le h
    have hmat_ok : ((matOf h).length == m) &&
        (matOf h).all (fun r => (r.length == n) && r.all (· < q)) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true]
      refine ⟨matOf_length h, fun r hr => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
      have hsp := matOf_spec hq_pos h i.1 i.2
      rw [matOf_getD h i.1 i.2] at hsp
      exact ⟨hsp.1, hsp.2⟩
    have hmap_encode : ∀ sel : List ℕ,
        (List.range m).map (fun i => sel.any (· == i)) =
          encodeSubset (Finset.univ.filter (fun i : Fin m => sel.any (· == i.1))) := by
      intro sel
      unfold encodeSubset
      apply List.ext_getElem (by simp)
      intro i _ _
      simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, Finset.mem_filter,
        Finset.mem_univ, true_and, Bool.decide_eq_true]
      rfl
    have hqR : (List.range raw.length).take q = List.range q := by
      rw [List.take_range, min_eq_left hqL.le]
    have hnR : (List.range raw.length).take n = List.range n := by
      rw [List.take_range, min_eq_left hnL.le]
    have hmR : (List.range raw.length).take m = List.range m := by
      rw [List.take_range, min_eq_left hmL.le]
    unfold evalUniv
    dsimp only
    rw [parseNums_inst_pos]
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero]
    rw [if_neg (by simp [hq_pos.ne'])]
    rw [show ((List.range raw.length).take m).map (fun i =>
        (((List.finRange m).flatMap (fun i => (List.finRange n).map (fun j => (h i j).val))).drop
          (i * n)).take n) = matOf h from parse_mat_eq hmL.le h]
    have hbv : ((3 ≤ q) && (1 ≤ n) && (q < raw.length) && (n < raw.length) && (m < raw.length) &&
        ((matOf h).length == m) &&
        (matOf h).all (fun r => (r.length == n) && r.all (· < q))) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, hq, hn, hqL, hnL, hmL, true_and]
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using hmat_ok
    rw [hbv, Bool.not_true, if_neg Bool.false_ne_true]
    by_cases hq3 : q = 3
    · subst hq3
      have hnp1 : (n + 1) * (n + 1) ≤ m := by
        have h1 : (n + 1) ^ 2 ≤ 3 ^ 9 * n ^ 2 := T10Prob.threshold_bounds_q3 n hn
        have h2 : 3 ^ (3 ^ 2) * n ^ (1 + (3 + 3) / 4) = 3 ^ 9 * n ^ 2 := by norm_num
        rw [h2] at hm
        nlinarith
      rw [if_pos (by simp), if_pos (by simp [hnp1])]
      simp only [alg, hn0, ↓reduceIte, hnp1]
      rw [hqR, hnR, hmR]
      exact hmap_encode _
    · have hq5 : 5 ≤ q := by
        have hne4 : q ≠ 4 := by
          intro h4; subst h4
          exact absurd (Fact.out : Nat.Prime 4) (by norm_num)
        omega
      rw [if_neg (by simp [hq3])]
      rw [hqR, hnR, hmR, natSize_eq (by omega)]
      have htb : 2 * n + 1 + (4 * n + 2) * (2 * q.size + 2) * T10Prob.mBlk q (n - 1) ≤ m :=
        (T10Prob.threshold_bounds_q5 q n hq5 hn).trans hm
      have hmb_le : T10Prob.mBlk q (n - 1) ≤ m + 1 := by
        have h1 : 1 ≤ (4 * n + 2) * (2 * q.size + 2) := by
          exact Nat.mul_pos (by omega) (by omega)
        have h2 : T10Prob.mBlk q (n - 1) ≤ (4 * n + 2) * (2 * q.size + 2) * T10Prob.mBlk q (n - 1) :=
          Nat.le_mul_of_pos_left _ h1
        omega
      rw [mBlkCap_eq_mBlk hq5 hmb_le]
      have hB_lt : 2 * q.size + 2 < raw.length := by
        have hsz : q.size ≤ q := Nat.size_le.2 Nat.lt_two_pow_self
        have hqq : 2 * q + 2 ≤ q * q := by nlinarith
        have hq2 : q * q ≤ q ^ (q ^ 2) := by
          rw [← sq]
          exact Nat.pow_le_pow_right (by omega) (by nlinarith)
        have hqpow : q ^ (q ^ 2) ≤ m :=
          (Nat.le_mul_of_pos_right _ hpow_n1).trans hm
        omega
      have hcond5 : ((5 ≤ q) && (2 * q.size + 2 < (unaryD q ++ encodeSubsetSumInstance h).length) &&
          (2 * n + (4 * n + 2) * ((2 * q.size + 2) * T10Prob.mBlk q (n - 1)) + 1 ≤ m)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hq5, hB_lt⟩, ?_⟩
        rw [← mul_assoc]; linarith
      rw [if_pos hcond5]
      simp only [alg, hn0, ↓reduceIte, hq3, hq5]
      have hpos_le : 2 * n + (4 * n + 2) * ((2 * q.size + 2) * T10Prob.mBlk q (n - 1)) + 1 ≤ m := by
        rw [← mul_assoc]; linarith
      rw [if_pos hpos_le]
      exact hmap_encode _

theorem alg_q3_correct {n m : ℕ} (hn : 1 ≤ n)
    (hm : 3 ^ (3 ^ 2) * n ^ (1 + (3 + 3) / 4) ≤ m) (h : Fin m → Fin n → ZMod 3) :
    IsZeroSubsetSumQ h (alg 3 n m h) := by
  have hn0 : n ≠ 0 := by omega
  have hnp1 : (n + 1) * (n + 1) ≤ m := by
    have h1 : (n + 1) ^ 2 ≤ 3 ^ 9 * n ^ 2 := T10Prob.threshold_bounds_q3 n hn
    have h2 : 3 ^ (3 ^ 2) * n ^ (1 + (3 + 3) / 4) = 3 ^ 9 * n ^ 2 := by norm_num
    rw [h2] at hm
    nlinarith
  have hm4 : 4 ≤ m := by
    have : 4 ≤ (n + 1) * (n + 1) := by nlinarith
    omega
  have hsq : (n + 1) ^ 2 ≤ m := by nlinarith
  have h3c := solveQ3_correct hn hsq (le_rfl : m ≤ m) (by omega : 3 ≤ m) h
  rcases h3c with ⟨_, hlt, hne, hsum⟩
  set sel := solveQ3 (List.range m) (List.range 3) (List.range n) n (matOf h)
  change ∀ x ∈ sel, x < m at hlt
  change sel ≠ [] at hne
  have halg_eq : alg 3 n m h = Finset.univ.filter (fun i : Fin m => sel.any (· == i.1)) := by
    simp only [alg, hn0, ↓reduceIte, hnp1]
    rfl
  rw [halg_eq]
  have hbij : Finset.univ.filter (fun i : Fin m => sel.any (· == i.1)) =
      sel.toFinset.attach.image (fun x => ⟨x.1, hlt x.1 (List.mem_toFinset.1 x.2)⟩) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.any_eq_true, beq_iff_eq,
      Finset.mem_image, Finset.mem_attach, List.mem_toFinset, Subtype.exists]
    constructor
    · rintro ⟨x, hx, hxi⟩
      refine ⟨x, hx, Fin.ext hxi⟩
    · rintro ⟨x, hx, _, rfl⟩
      exact ⟨x, hx, rfl⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil sel hne
    exact ⟨⟨x, hlt x hx⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      List.any_eq_true.2 ⟨x, hx, beq_self_eq_true _⟩⟩⟩
  · funext j
    simp only [Finset.sum_apply, Pi.zero_apply]
    have hsum_j := hsum j
    have heqv : ∑ i ∈ Finset.univ.filter (fun i : Fin m => sel.any (· == i.1)), h i j =
        ∑ x ∈ sel.toFinset, (if hx : x < m then h ⟨x, hx⟩ j else 0) := by
      symm
      refine Finset.sum_bij (fun x hx => ⟨x, hlt x (List.mem_toFinset.1 hx)⟩) ?_ ?_ ?_ ?_
      · intro x hx
        rw [List.mem_toFinset] at hx
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, List.any_eq_true.2 ⟨x, hx, beq_self_eq_true _⟩⟩
      · intro x₁ _ x₂ _ heq
        exact congrArg Fin.val heq
      · intro i hi
        rw [Finset.mem_filter] at hi
        obtain ⟨x, hx, hxi⟩ := List.any_eq_true.1 hi.2
        rw [beq_iff_eq] at hxi
        refine ⟨x, List.mem_toFinset.2 hx, Fin.ext hxi⟩
      · intro x hx
        rw [dif_pos (hlt x (List.mem_toFinset.1 hx))]
    rw [heqv]
    exact hsum_j

private theorem list_sum_flatMap {α R : Type*} [AddCommMonoid R] (l : List α) (f : α → List R) :
    (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem sum_ite_sub {ι R : Type*} [DecidableEq ι] [AddCommGroup R] (T_set s : Finset ι) (f g : ι → R) :
    (∑ r ∈ s, if r ∈ T_set then f r else g r) =
      (∑ r ∈ s, g r) + ∑ r ∈ s ∩ T_set, (f r - g r) := by
  have h1 : ∀ r ∈ s, (if r ∈ T_set then f r else g r) = g r + (if r ∈ T_set then f r - g r else 0) := by
    intro r _; split_ifs <;> abel
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_mem]

private theorem list_toFinset_sub_eq_alpha {m : ℕ} {R : Type*} [Ring R]
    (P N : List ℕ) (_hP : P.Nodup) (_hN : N.Nodup) (hdisj : List.Disjoint P N)
    (hPlt : ∀ i ∈ P, i < m) (hNlt : ∀ i ∈ N, i < m) (v : Fin m → R) :
    (∑ i ∈ P.toFinset, if hi : i < m then v ⟨i, hi⟩ else 0) -
        (∑ i ∈ N.toFinset, if hi : i < m then v ⟨i, hi⟩ else 0) =
      ∑ i : Fin m, (if P.any (· == i.1) then (1 : R) else if N.any (· == i.1) then (-1 : R) else 0) * v i := by
  have hP_eq : (∑ i ∈ P.toFinset, if hi : i < m then v ⟨i, hi⟩ else 0) =
      ∑ i : Fin m, (if P.any (· == i.1) then v i else 0) := by
    rw [← Finset.sum_filter (p := fun i : Fin m => P.any (· == i.1))]
    refine Finset.sum_bij (fun i hi => ⟨i, hPlt i (List.mem_toFinset.1 hi)⟩) ?_ ?_ ?_ ?_
    · intro i hi
      rw [List.mem_toFinset] at hi
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, List.any_eq_true.2 ⟨i, hi, beq_self_eq_true _⟩⟩
    · intro i₁ _ i₂ _ heq; exact congrArg Fin.val heq
    · intro i hi
      rw [Finset.mem_filter] at hi
      obtain ⟨x, hx, hxi⟩ := List.any_eq_true.1 hi.2
      rw [beq_iff_eq] at hxi
      exact ⟨x, List.mem_toFinset.2 hx, Fin.ext hxi⟩
    · intro i hi
      rw [dif_pos (hPlt i (List.mem_toFinset.1 hi))]
  have hN_eq : (∑ i ∈ N.toFinset, if hi : i < m then v ⟨i, hi⟩ else 0) =
      ∑ i : Fin m, (if N.any (· == i.1) then v i else 0) := by
    rw [← Finset.sum_filter (p := fun i : Fin m => N.any (· == i.1))]
    refine Finset.sum_bij (fun i hi => ⟨i, hNlt i (List.mem_toFinset.1 hi)⟩) ?_ ?_ ?_ ?_
    · intro i hi
      rw [List.mem_toFinset] at hi
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, List.any_eq_true.2 ⟨i, hi, beq_self_eq_true _⟩⟩
    · intro i₁ _ i₂ _ heq; exact congrArg Fin.val heq
    · intro i hi
      rw [Finset.mem_filter] at hi
      obtain ⟨x, hx, hxi⟩ := List.any_eq_true.1 hi.2
      rw [beq_iff_eq] at hxi
      exact ⟨x, List.mem_toFinset.2 hx, Fin.ext hxi⟩
    · intro i hi
      rw [dif_pos (hNlt i (List.mem_toFinset.1 hi))]
  rw [hP_eq, hN_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hPi : P.any (· == i.1) = true
  · have hNi : N.any (· == i.1) = false := by
      rw [Bool.eq_false_iff]; intro hni
      obtain ⟨x, hx, hxi⟩ := List.any_eq_true.1 hPi
      obtain ⟨y, hy, hyi⟩ := List.any_eq_true.1 hni
      rw [beq_iff_eq] at hxi hyi
      subst hxi; rw [← hyi] at hx
      exact hdisj hx hy
    simp [hPi, hNi]
  · have hPif : P.any (· == i.1) = false := Bool.eq_false_iff.2 hPi
    by_cases hNi : N.any (· == i.1) = true
    · simp [hPif, hNi]
    · have hNif : N.any (· == i.1) = false := Bool.eq_false_iff.2 hNi
      simp [hPif, hNif]

noncomputable def alphaOfW (q m d' : ℕ)
    (w : Fin (T10Prob.mBlk q d') → Fin d' → ZMod q) :
    Fin (T10Prob.mBlk q d') → ZMod q :=
  let pn := signedZeroSum (List.range m) (List.range q) q d' (matOf w)
  fun i => if pn.1.any (· == i.1) then 1 else if pn.2.any (· == i.1) then -1 else 0

theorem alphaOfW_ne {q m d' : ℕ} [Fact q.Prime] (hq : 5 ≤ q) (hqm : q ≤ m)
    (hmb_m : T10Prob.mBlk q d' ≤ m) (w : Fin (T10Prob.mBlk q d') → Fin d' → ZMod q) :
    ∃ i : Fin (T10Prob.mBlk q d'), alphaOfW q m d' w i ≠ 0 := by
  have _ : NeZero q := ⟨by omega⟩
  have hmb_eq : T10Signed.mBlkNat q d' = T10Prob.mBlk q d' := mBlkNat_eq_mBlk hq
  let w' : Fin (T10Signed.mBlkNat q d') → Fin d' → ZMod q := fun i => w ⟨i.1, by rw [← hmb_eq]; exact i.2⟩
  have hmat_eq : matOf w = matOf w' := by
    apply List.ext_getElem (by simp [matOf, hmb_eq])
    intro i _ _
    simp [matOf, w']
  have hc := signedZeroSum_correct hq hqm (by rw [hmb_eq]; exact hmb_m) w'
  rcases hc with ⟨_, _, _, hPlt, hNlt, hne, _⟩
  set pn := signedZeroSum (List.range m) (List.range q) q d' (matOf w)
  have hpn_eq : pn = signedZeroSum (List.range m) (List.range q) q d' (matOf w') := by
    dsimp only [pn]; rw [hmat_eq]
  rw [hpn_eq] at *
  have h1ne0 : (1 : ZMod q) ≠ 0 := one_ne_zero
  have hm1ne0 : (-1 : ZMod q) ≠ 0 := neg_ne_zero.2 one_ne_zero
  rcases hne with hPne | hNne
  · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hPne
    have hxm : x < T10Prob.mBlk q d' := by rw [← hmb_eq]; exact hPlt x hx
    refine ⟨⟨x, hxm⟩, ?_⟩
    have hany : (signedZeroSum (List.range m) (List.range q) q d' (matOf w')).1.any (· == x) = true :=
      List.any_eq_true.2 ⟨x, hx, beq_self_eq_true _⟩
    unfold alphaOfW
    dsimp only
    rw [hmat_eq, if_pos hany]
    exact h1ne0
  · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hNne
    have hxm : x < T10Prob.mBlk q d' := by rw [← hmb_eq]; exact hNlt x hx
    refine ⟨⟨x, hxm⟩, ?_⟩
    have hanyN : (signedZeroSum (List.range m) (List.range q) q d' (matOf w')).2.any (· == x) = true :=
      List.any_eq_true.2 ⟨x, hx, beq_self_eq_true _⟩
    unfold alphaOfW
    dsimp only
    rw [hmat_eq]
    by_cases hPx : (signedZeroSum (List.range m) (List.range q) q d' (matOf w')).1.any (· == x) = true
    · rw [if_pos hPx]; exact h1ne0
    · rw [if_neg hPx, if_pos hanyN]; exact hm1ne0

noncomputable def sliceOK (q m n B : ℕ) (d : ℕ)
    (s : Fin (B * T10Prob.mBlk q (n - 1)) → Fin n → ZMod q) : Prop :=
  ∀ (hd1 : 1 ≤ d) (hdn : d ≤ n),
    ∀ a : ZMod q, ∃ T : Finset (Fin B),
      (∑ r ∈ T, ∑ i : Fin (T10Prob.mBlk q (d - 1)),
        alphaOfW q m (d - 1)
          (fun idx j =>
            s ⟨r.1 * T10Prob.mBlk q (d - 1) + idx.1, by
                have hmb_le : T10Prob.mBlk q (d - 1) ≤ T10Prob.mBlk q (n - 1) :=
                  T10Prob.mBlk_mono (by omega)
                calc r.1 * T10Prob.mBlk q (d - 1) + idx.1
                    < r.1 * T10Prob.mBlk q (d - 1) + T10Prob.mBlk q (d - 1) := Nat.add_lt_add_left idx.2 _
                  _ = (r.1 + 1) * T10Prob.mBlk q (d - 1) := by ring
                  _ ≤ B * T10Prob.mBlk q (d - 1) := Nat.mul_le_mul_right _ r.2
                  _ ≤ B * T10Prob.mBlk q (n - 1) := Nat.mul_le_mul_left _ hmb_le⟩
              ⟨j.1, by omega⟩) i *
          s ⟨r.1 * T10Prob.mBlk q (d - 1) + i.1, by
              have hmb_le : T10Prob.mBlk q (d - 1) ≤ T10Prob.mBlk q (n - 1) :=
                T10Prob.mBlk_mono (by omega)
              calc r.1 * T10Prob.mBlk q (d - 1) + i.1
                  < r.1 * T10Prob.mBlk q (d - 1) + T10Prob.mBlk q (d - 1) := Nat.add_lt_add_left i.2 _
                _ = (r.1 + 1) * T10Prob.mBlk q (d - 1) := by ring
                _ ≤ B * T10Prob.mBlk q (d - 1) := Nat.mul_le_mul_right _ r.2
                _ ≤ B * T10Prob.mBlk q (n - 1) := Nat.mul_le_mul_left _ hmb_le⟩
            ⟨d - 1, by omega⟩) = a

noncomputable instance instDecidableSliceOK (q m n B : ℕ) (d : ℕ)
    (s : Fin (B * T10Prob.mBlk q (n - 1)) → Fin n → ZMod q) :
    Decidable (sliceOK q m n B d s) := Classical.propDecidable _

def RecValid (q m n B : ℕ) (h' : Fin m → Fin n → ZMod q)
    (rec : FwdRec) (t_prev t_after : List ℕ) : Prop :=
  let d := rec.1
  let d' := d - 1
  let j := rec.2.1
  let mb := rec.2.2.1
  let PNs := rec.2.2.2.1
  let dp := rec.2.2.2.2.1
  let target_d' := rec.2.2.2.2.2
  1 ≤ d ∧ d ≤ n ∧ j < 4 * n + 2 ∧ mb = T10Prob.mBlk q d' ∧
  2 * n + (4 * n + 2) * (B * T10Prob.mBlk q (n - 1)) < m ∧
  PNs.length = B ∧
  (∀ r < B,
    let pn := PNs.getD r ([], [])
    pn.1.Nodup ∧ pn.2.Nodup ∧ List.Disjoint pn.1 pn.2 ∧
    (∀ i ∈ pn.1, i < mb) ∧ (∀ i ∈ pn.2, i < mb) ∧
    (pn.1 ≠ [] ∨ pn.2 ≠ []) ∧
    ∀ x : Fin d',
      (∑ i ∈ pn.1.toFinset,
          if hidx : 2 * n + j * (B * T10Prob.mBlk q (n - 1)) + r * mb + i < m then
            if hx : x.1 < n then
              h' ⟨2 * n + j * (B * T10Prob.mBlk q (n - 1)) + r * mb + i, hidx⟩ ⟨x.1, hx⟩
            else 0 else 0) -
      (∑ i ∈ pn.2.toFinset,
          if hidx : 2 * n + j * (B * T10Prob.mBlk q (n - 1)) + r * mb + i < m then
            if hx : x.1 < n then
              h' ⟨2 * n + j * (B * T10Prob.mBlk q (n - 1)) + r * mb + i, hidx⟩ ⟨x.1, hx⟩
            else 0 else 0) = 0) ∧
  dp.length = q ∧
  (∀ a < q,
    let T_a := (dp.getD a (false, [])).2
    T_a.Nodup ∧ T_a.Sublist (List.range B) ∧
    (∑ r ∈ T_a.toFinset,
      if _hr : r < B then
        (∑ i ∈ (PNs.getD r ([], [])).1.toFinset,
            if hidx : 2 * n + j * (B * T10Prob.mBlk q (n - 1)) + r * mb + i < m then
              if hd' : d' < n then
                h' ⟨2 * n + j * (B * T10Prob.mBlk q (n - 1)) + r * mb + i, hidx⟩ ⟨d', hd'⟩
              else 0 else 0) -
        (∑ i ∈ (PNs.getD r ([], [])).2.toFinset,
            if hidx : 2 * n + j * (B * T10Prob.mBlk q (n - 1)) + r * mb + i < m then
              if hd' : d' < n then
                h' ⟨2 * n + j * (B * T10Prob.mBlk q (n - 1)) + r * mb + i, hidx⟩ ⟨d', hd'⟩
              else 0 else 0)
      else 0) = (a : ZMod q)) ∧
  target_d' < q ∧
  t_prev.length = d ∧ (∀ a ∈ t_prev, a < q) ∧
  t_after.length = d' ∧ (∀ a ∈ t_after, a < q) ∧
  (let c_neg : Fin n → ZMod q := ∑ r : Fin B, ∑ i ∈ (PNs.getD r.1 ([], [])).2.toFinset,
    if hidx : 2 * n + j * (B * T10Prob.mBlk q (n - 1)) + r.1 * mb + i < m then
      h' ⟨2 * n + j * (B * T10Prob.mBlk q (n - 1)) + r.1 * mb + i, hidx⟩
    else 0;
  ((target_d' : ℕ) : ZMod q) = ((t_prev.getD d' 0 : ℕ) : ZMod q) -
    (if hd' : d' < n then c_neg ⟨d', hd'⟩ else 0) ∧
  ∀ x : ℕ, x < d' →
    ((t_after.getD x 0 : ℕ) : ZMod q) = ((t_prev.getD x 0 : ℕ) : ZMod q) -
      (if hx : x < n then c_neg ⟨x, hx⟩ else 0))

def RecChain (q m n B : ℕ) (h' : Fin m → Fin n → ZMod q) :
    List ℕ → ℕ → ℕ → List FwdRec → Prop
  | t_cur, d_cur, _, [] => d_cur = n ∧ t_cur.length = n ∧ ∀ x < n, t_cur.getD x 0 = 0
  | t_cur, d_cur, k_bound, rec :: rest =>
    ∃ t_prev : List ℕ, d_cur + 1 = rec.1 ∧ rec.1 ≤ n ∧ rec.2.1 < k_bound ∧
      RecValid q m n B h' rec t_prev t_cur ∧
      RecChain q m n B h' t_prev (d_cur + 1) rec.2.1 rest

theorem recChain_valid_all {q m n B : ℕ} {h' : Fin m → Fin n → ZMod q}
    {t_cur : List ℕ} {d_cur k_bound : ℕ} {recs : List FwdRec}
    (hc : RecChain q m n B h' t_cur d_cur k_bound recs) :
    ∀ rec ∈ recs, ∃ t1 t2, RecValid q m n B h' rec t1 t2 := by
  induction recs generalizing t_cur d_cur k_bound with
  | nil => intro _ h; simp at h
  | cons rec rest ih =>
    rcases hc with ⟨t_prev, _, _, _, hrv, hrest⟩
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr'
    · exact ⟨t_prev, t_cur, hrv⟩
    · exact ih hrest r hr'

theorem recChain_mono_k {q m n B : ℕ} {h' : Fin m → Fin n → ZMod q}
    {t_cur : List ℕ} {d_cur k₁ k₂ : ℕ} {recs : List FwdRec} (hle : k₁ ≤ k₂)
    (hc : RecChain q m n B h' t_cur d_cur k₁ recs) :
    RecChain q m n B h' t_cur d_cur k₂ recs := by
  cases recs with
  | nil => exact hc
  | cons rec rest =>
    rcases hc with ⟨t_prev, hd, hdn, hj, hrv, hrest⟩
    exact ⟨t_prev, hd, hdn, hj.trans_le hle, hrv, hrest⟩

theorem okFwd_of_recChain {q m n B : ℕ} (hq : 5 ≤ q) (hn : 1 ≤ n)
    (hqm : q ≤ m) (hB_pos : 1 ≤ B) (hB_le : B ≤ m)
    (hm_pos : 2 * n + (4 * n + 2) * (B * T10Prob.mBlk q (n - 1)) < m)
    {h' : Fin m → Fin n → ZMod q}
    {st : FwdState} (hd : st.1 ≤ n) (ht_len : st.2.1.length = st.1) (ht_lt : ∀ a ∈ st.2.1, a < q)
    (hlen_recs : st.2.2.length ≤ n)
    {k_bound : ℕ} (hc : RecChain q m n B h' st.2.1 st.1 k_bound st.2.2) :
    okFwd (m + 1) q st = true := by
  unfold okFwd
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]
  have hn_le : n ≤ m + 1 := by omega
  refine ⟨hd.trans hn_le, ht_len.le.trans (hd.trans hn_le), fun a ha => (ht_lt a ha).le,
    hlen_recs.trans hn_le, fun rec hrec => ?_⟩
  obtain ⟨t1, t2, hrv⟩ := recChain_valid_all hc rec hrec
  rcases hrv with ⟨hd1, hdn, hjT, hmb, _, hPNlen, hPN, hdp_len, hdp, htd, _⟩
  have hmb_le : rec.2.2.1 ≤ m + 1 := by
    have hle : rec.2.2.1 ≤ T10Prob.mBlk q (n - 1) := by rw [hmb]; exact T10Prob.mBlk_mono (by omega)
    have hle2 : T10Prob.mBlk q (n - 1) ≤ (4 * n + 2) * (B * T10Prob.mBlk q (n - 1)) := by
      calc T10Prob.mBlk q (n - 1)
          = 1 * (1 * T10Prob.mBlk q (n - 1)) := by ring
        _ ≤ (4 * n + 2) * (B * T10Prob.mBlk q (n - 1)) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ hB_pos)
    omega
  have hT_le : 4 * n + 2 ≤ m + 1 := by
    have h1 : 1 ≤ B * T10Prob.mBlk q (n - 1) := Nat.mul_pos hB_pos (T10Prob.mBlk_pos q (n - 1) hq)
    have h2 : 4 * n + 2 ≤ (4 * n + 2) * (B * T10Prob.mBlk q (n - 1)) := Nat.le_mul_of_pos_right _ h1
    omega
  have hq_le : q ≤ m + 1 := hqm.trans (Nat.le_succ m)
  refine ⟨hdn.trans hn_le, hjT.le.trans hT_le, hmb_le, hPNlen.le.trans (hB_le.trans (Nat.le_succ m)),
    fun pn hpn => ?_, hdp_len.le.trans hq_le, fun e he => ?_, htd.le⟩
  · obtain ⟨r, hr, hreq⟩ := List.mem_iff_getElem.1 hpn
    have hrB : r < B := by rw [← hPNlen]; exact hr
    have hpn_eq : pn = rec.2.2.2.1.getD r ([], []) := by
      rw [← hreq, List.getD_eq_getElem _ _ hr]
    rw [hpn_eq]
    have hr_sp := hPN r hrB
    have hP_len : (rec.2.2.2.1.getD r ([], [])).1.length ≤ rec.2.2.1 := by
      have hsub : ((rec.2.2.2.1.getD r ([], [])).1.toFinset).card ≤ (Finset.range rec.2.2.1).card :=
        Finset.card_le_card fun x hx => Finset.mem_range.2 (hr_sp.2.2.2.1 x (List.mem_toFinset.1 hx))
      rw [List.toFinset_card_of_nodup hr_sp.1, Finset.card_range] at hsub
      exact hsub
    have hN_len : (rec.2.2.2.1.getD r ([], [])).2.length ≤ rec.2.2.1 := by
      have hsub : ((rec.2.2.2.1.getD r ([], [])).2.toFinset).card ≤ (Finset.range rec.2.2.1).card :=
        Finset.card_le_card fun x hx => Finset.mem_range.2 (hr_sp.2.2.2.2.1 x (List.mem_toFinset.1 hx))
      rw [List.toFinset_card_of_nodup hr_sp.2.1, Finset.card_range] at hsub
      exact hsub
    exact ⟨hP_len.trans hmb_le, fun i hi => (hr_sp.2.2.2.1 i hi).le.trans hmb_le,
      hN_len.trans hmb_le, fun i hi => (hr_sp.2.2.2.2.1 i hi).le.trans hmb_le⟩
  · obtain ⟨a, ha, hae⟩ := List.mem_iff_getElem.1 he
    have haq : a < q := by rw [← hdp_len]; exact ha
    have he_eq : e = rec.2.2.2.2.1.getD a (false, []) := by
      rw [← hae, List.getD_eq_getElem _ _ ha]
    rw [he_eq]
    have ha_sp := hdp a haq
    have hlen_le : (rec.2.2.2.2.1.getD a (false, [])).2.length ≤ B := by
      have h1 := ha_sp.2.1.length_le
      simpa using h1
    refine ⟨hlen_le.trans (hB_le.trans (Nat.le_succ m)), fun r hr => ?_⟩
    have hm_r : r < B := by simpa using ha_sp.2.1.subset hr
    exact hm_r.le.trans (hB_le.trans (Nat.le_succ m))

private theorem list_map_sum_toZMod_eq_toFinset {q mb : ℕ} (l : List ℕ) (hnd : l.Nodup)
    (hlt : ∀ i ∈ l, i < mb) (f : ℕ → ℕ) (g : Fin mb → ZMod q)
    (hfg : ∀ (i : ℕ) (hi : i < mb), ((f i : ℕ) : ZMod q) = g ⟨i, hi⟩) :
    (l.map (fun i => (f i : ZMod q))).sum =
      ∑ i ∈ l.toFinset, (if hi : i < mb then g ⟨i, hi⟩ else 0) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    have hlt_a : a < mb := hlt a List.mem_cons_self
    have ih' := ih hnd.2 (fun i hi => hlt i (List.mem_cons_of_mem _ hi))
    have hcons : ((a :: l).map (fun i => (f i : ZMod q))).sum =
        ((f a : ℕ) : ZMod q) + (l.map (fun i => (f i : ZMod q))).sum := rfl
    rw [hcons, List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1),
      dif_pos hlt_a, hfg a hlt_a, ih']

private theorem take_eq_finRange_map {q n d' : ℕ} [NeZero q] (hd' : d' ≤ n)
    (v : List ℕ) (hlen : v.length = n) (hlt : ∀ a ∈ v, a < q)
    (w : Fin d' → ZMod q) (hw : ∀ x : Fin d', toFinV n v ⟨x.1, by omega⟩ = w x) :
    v.take d' = (List.finRange d').map (fun x => (w x).val) := by
  apply List.ext_getElem (by simp [hlen, hd'])
  intro x hx1 hx2
  have hxd : x < d' := by simpa using hx2
  have hxn : x < n := by omega
  rw [List.getElem_take, List.getElem_map, List.getElem_finRange]
  have hv_lt : v[x]'(by rw [hlen]; exact hxn) < q := hlt _ (List.getElem_mem _)
  have hcast : ((v[x]'(by rw [hlen]; exact hxn) : ℕ) : ZMod q) = w ⟨x, hxd⟩ := by
    have := hw ⟨x, hxd⟩
    unfold toFinV at this
    rwa [List.getD_eq_getElem v 0 (by rw [hlen]; exact hxn)] at this
  have hfin : ∀ {k : ℕ} (h1 : k = d') (h2 : x < k), Fin.cast h1 ⟨x, h2⟩ = (⟨x, hxd⟩ : Fin d') :=
    fun _ _ => Fin.ext rfl
  rw [hfin, ← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hv_lt]

private theorem list_map_toV_sum_eq_toFinset {q n m : ℕ} (R : List ℕ) (hnd : R.Nodup)
    (hR : ∀ idx ∈ R, 2 * n ≤ idx ∧ idx < m)
    (f : Fin m → Fin n → ZMod q) (V' : List (List ℕ))
    (hV' : ∀ idx (_h2n : 2 * n ≤ idx) (hm : idx < m),
      (V'.getD (idx - 2 * n) []).length = n ∧ toFinV n (V'.getD (idx - 2 * n) []) = f ⟨idx, hm⟩)
    (x : Fin n) :
    ((R.map (fun idx => V'.getD (idx - 2 * n) [])).map (fun v => toV q v x.1)).sum =
      ∑ idx ∈ R.toFinset, if hidx : idx < m then f ⟨idx, hidx⟩ x else 0 := by
  induction R with
  | nil => simp
  | cons a R ih =>
    rw [List.nodup_cons] at hnd
    have ha := hR a List.mem_cons_self
    have ih' := ih hnd.2 (fun idx hi => hR idx (List.mem_cons_of_mem _ hi))
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
    rw [Finset.sum_insert (by rw [List.mem_toFinset]; exact hnd.1), dif_pos ha.2, ih']
    have hsp := (hV' a ha.1 ha.2).2
    have hx := congrFun hsp x
    change toV q (V'.getD (a - 2 * n) []) x.1 + _ = f ⟨a, ha.2⟩ x + _
    have htv : toV q (V'.getD (a - 2 * n) []) x.1 = toFinV n (V'.getD (a - 2 * n) []) x := rfl
    rw [htv, hx]

theorem foldl_fwdStep_preserves {q n m : ℕ} [Fact q.Prime] (hq : 5 ≤ q) (hn : 1 ≤ n)
    (hqm : q ≤ m) (hB_le : 2 * q.size + 2 ≤ m)
    (hm : 2 * n + 1 + (4 * n + 2) * (2 * q.size + 2) * T10Prob.mBlk q (n - 1) ≤ m)
    (h' : Fin m → Fin n → ZMod q)
    (V' : List (List ℕ)) (hV'_len : V'.length = m - 2 * n)
    (hV'_spec : ∀ idx (h2n : 2 * n ≤ idx) (hm' : idx < m),
      (V'.getD (idx - 2 * n) []).length = n ∧
      (∀ a ∈ V'.getD (idx - 2 * n) [], a < q) ∧
      toFinV n (V'.getD (idx - 2 * n) []) = h' ⟨idx, hm'⟩) :
    let B := 2 * q.size + 2
    let T := 4 * n + 2
    let m_n1 := T10Prob.mBlk q (n - 1)
    let xs : Fin T → Fin (B * m_n1) → Fin n → ZMod q := fun j k =>
      h' ⟨2 * n + j.1 * (B * m_n1) + k.1, by
        have hm' : 2 * n + 1 + T * (B * m_n1) ≤ m := by
          dsimp only [T, B, m_n1]; rw [← mul_assoc]; exact hm
        have hk_lt : k.1 < B * m_n1 := k.2
        have h1 : (j.1 + 1) * (B * m_n1) ≤ T * (B * m_n1) := Nat.mul_le_mul_right _ j.2
        rw [Nat.succ_mul] at h1; omega⟩
    ∀ k ≤ T,
      let st := (List.range k).foldl (fwdStep (List.range m) (List.range q) (List.range n) q B m_n1 V')
        (n, vzero (List.range n), [])
      st.1 ≤ n ∧
      st.1 = T10Prob.remAfter (fun _ => sliceOK q m n B) n xs k ∧
      st.2.1.length = st.1 ∧ (∀ a ∈ st.2.1, a < q) ∧
      st.2.2.length = n - st.1 ∧
      RecChain q m n B h' st.2.1 st.1 k st.2.2 := by
  have _ : NeZero q := ⟨by omega⟩
  have hq0 : q ≠ 0 := by omega
  have hqpos : 0 < q := by omega
  intro B T m_n1 xs k hk
  have hB_pos : 1 ≤ B := by dsimp only [B]; omega
  have hm_pos : 2 * n + T * (B * m_n1) < m := by
    dsimp only [T, B, m_n1] at *; rw [← mul_assoc]; omega
  induction k with
  | zero =>
    rw [List.range_zero, List.foldl_nil]
    dsimp only [T10Prob.remAfter]
    refine ⟨le_rfl, rfl, length_vzero_range n, vzero_lt hqpos _, by simp, rfl,
      length_vzero_range n, fun x hx => ?_⟩
    simp [vzero, hx]
  | succ k ih =>
    have hkT : k < T := by omega
    obtain ⟨ih_le, ih_rem, ih_len, ih_lt, ih_recs_len, ih_chain⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_concat]
    set st := (List.range k).foldl (fwdStep (List.range m) (List.range q) (List.range n) q B m_n1 V')
      (n, vzero (List.range n), [])
    have hok_st : okFwd (m + 1) q st = true :=
      okFwd_of_recChain hq hn hqm hB_pos hB_le hm_pos ih_le ih_len ih_lt (by omega) ih_chain
    by_cases hst0 : st.1 = 0
    · have hrem_s : T10Prob.remAfter (fun _ => sliceOK q m n B) n xs (k + 1) = 0 := by
        dsimp only [T10Prob.remAfter]
        rw [dif_pos hkT, ← ih_rem, hst0, if_pos rfl]
      have hstep_eq : fwdStep (List.range m) (List.range q) (List.range n) q B m_n1 V' st k = st := by
        unfold fwdStep
        dsimp only
        have hbeq : (st.1 == 0) = true := beq_iff_eq.2 hst0
        rw [List.length_range, if_pos hbeq, if_pos hok_st]
      rw [hstep_eq, hrem_s]
      exact ⟨ih_le, hst0, ih_len, ih_lt, ih_recs_len, recChain_mono_k (Nat.le_succ k) ih_chain⟩
    · have hd1 : 1 ≤ st.1 := Nat.pos_of_ne_zero hst0
      set d := st.1
      set d' := d - 1
      have hdd' : d = d' + 1 := by omega
      have hd'_lt : d' < n := by omega
      have hmb_le : T10Prob.mBlk q d' ≤ m_n1 := T10Prob.mBlk_mono (by omega)
      have h1_mn1 : m_n1 ≤ T * (B * m_n1) := by
        calc m_n1 = 1 * (1 * m_n1) := by ring
          _ ≤ T * (B * m_n1) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ hB_pos)
      have hmb_m1 : T10Prob.mBlk q d' ≤ m + 1 := by
        calc T10Prob.mBlk q d' ≤ m_n1 := hmb_le
          _ ≤ T * (B * m_n1) := h1_mn1
          _ ≤ m + 1 := by omega
      have hmb_eq : mBlkCap (List.range q) q d' (m + 1) = T10Prob.mBlk q d' :=
        mBlkCap_eq_mBlk hq hmb_m1
      set mb := T10Prob.mBlk q d'
      have hmb_nat : T10Signed.mBlkNat q d' = mb := mBlkNat_eq_mBlk hq
      have hmb_m : mb ≤ m := by
        calc mb ≤ m_n1 := hmb_le
          _ ≤ T * (B * m_n1) := h1_mn1
          _ ≤ m := by omega
      have hbRange : (List.range m).take B = List.range B := by
        rw [List.take_range, min_eq_left hB_le]
      have hdRange : (List.range n).take d' = List.range d' := by
        rw [List.take_range, min_eq_left (by omega)]
      set sliceV := (V'.drop (k * (B * m_n1))).take (B * mb)
      have hslice_bd : k * (B * m_n1) + B * mb ≤ V'.length := by
        have h1 : B * mb ≤ B * m_n1 := Nat.mul_le_mul_left B hmb_le
        have h2 : (k + 1) * (B * m_n1) ≤ T * (B * m_n1) := Nat.mul_le_mul_right _ hkT
        rw [Nat.succ_mul] at h2
        omega
      have hslice_len : sliceV.length = B * mb := by
        dsimp only [sliceV]
        rw [List.length_take, List.length_drop, min_eq_left]
        omega
      have hslice_getD : ∀ r < B, ∀ i < mb,
          sliceV.getD (r * mb + i) [] = V'.getD (k * (B * m_n1) + r * mb + i) [] := by
        intro r hr i hi
        have hri : r * mb + i < B * mb := by
          calc r * mb + i < r * mb + mb := Nat.add_lt_add_left hi _
            _ = (r + 1) * mb := by ring
            _ ≤ B * mb := Nat.mul_le_mul_right _ hr
        rw [List.getD_eq_getElem sliceV [] (by rw [hslice_len]; exact hri),
          List.getElem_take, List.getElem_drop,
          ← List.getD_eq_getElem V' [] (by omega), add_assoc]
      have hidx_bd : ∀ r < B, ∀ i < mb,
          2 * n ≤ 2 * n + k * (B * m_n1) + r * mb + i ∧
          2 * n + k * (B * m_n1) + r * mb + i < m := by
        intro r hr i hi
        have hri : r * mb + i < B * mb := by
          calc r * mb + i < r * mb + mb := Nat.add_lt_add_left hi _
            _ = (r + 1) * mb := by ring
            _ ≤ B * mb := Nat.mul_le_mul_right _ hr
        have h1 : B * mb ≤ B * m_n1 := Nat.mul_le_mul_left B hmb_le
        have h2 : (k + 1) * (B * m_n1) ≤ T * (B * m_n1) := Nat.mul_le_mul_right _ hkT
        rw [Nat.succ_mul] at h2
        omega
      have hslice_spec : ∀ (r : ℕ) (hr : r < B) (i : ℕ) (hi : i < mb),
          (sliceV.getD (r * mb + i) []).length = n ∧
          (∀ a ∈ sliceV.getD (r * mb + i) [], a < q) ∧
          toFinV n (sliceV.getD (r * mb + i) []) =
            h' ⟨2 * n + k * (B * m_n1) + r * mb + i, (hidx_bd r hr i hi).2⟩ := by
        intro r hr i hi
        rw [hslice_getD r hr i hi]
        have h2n_eq : 2 * n + k * (B * m_n1) + r * mb + i - 2 * n = k * (B * m_n1) + r * mb + i := by
          omega
        have hsp := hV'_spec (2 * n + k * (B * m_n1) + r * mb + i)
          (hidx_bd r hr i hi).1 (hidx_bd r hr i hi).2
        rwa [h2n_eq] at hsp
      let wOf : ℕ → Fin mb → Fin d' → ZMod q := fun r idx x =>
        if hr : r < B then
          xs ⟨k, hkT⟩ ⟨r * mb + idx.1, by
            calc r * mb + idx.1 < r * mb + mb := Nat.add_lt_add_left idx.2 _
              _ = (r + 1) * mb := by ring
              _ ≤ B * mb := Nat.mul_le_mul_right _ hr
              _ ≤ B * m_n1 := Nat.mul_le_mul_left _ hmb_le⟩ ⟨x.1, by omega⟩
        else 0
      let blkOf : ℕ → List (List ℕ) := fun r =>
        ((sliceV.drop (r * mb)).take mb).map (·.take d')
      have hblk_eq : ∀ r < B, blkOf r = matOf (wOf r) := by
        intro r hr
        have hdrop_len : ((sliceV.drop (r * mb)).take mb).length = mb := by
          rw [List.length_take, List.length_drop, hslice_len, min_eq_left]
          have h1 : (r + 1) * mb ≤ B * mb := Nat.mul_le_mul_right _ hr
          rw [Nat.succ_mul] at h1; omega
        apply List.ext_getElem (by simp only [blkOf, matOf, List.length_map, List.length_finRange, hdrop_len])
        intro idx hidx1 hidx2
        have hidx : idx < mb := by simpa [matOf] using hidx2
        simp only [blkOf, List.getElem_map, List.getElem_take, List.getElem_drop,
          matOf, List.getElem_finRange]
        rw [← List.getD_eq_getElem sliceV [] (by
          rw [hslice_len]
          calc r * mb + idx < r * mb + mb := Nat.add_lt_add_left hidx _
            _ = (r + 1) * mb := by ring
            _ ≤ B * mb := Nat.mul_le_mul_right _ hr)]
        have hsp := hslice_spec r hr idx hidx
        refine take_eq_finRange_map (by omega) _ hsp.1 hsp.2.1 (wOf r ⟨idx, hidx⟩) (fun x => ?_)
        dsimp only [wOf]
        rw [dif_pos hr]
        have heq_f := congrFun hsp.2.2 ⟨x.1, by omega⟩
        rw [heq_f]
        dsimp only [xs]
        congr 1; exact Fin.ext (by ring)
      set PNs := (List.range B).map (fun r => signedZeroSumP (List.range m) (List.range q) q d' (blkOf r))
      have hPNs_len : PNs.length = B := by simp [PNs]
      have hPN_eq : ∀ r < B,
          PNs.getD r ([], []) = signedZeroSum (List.range m) (List.range q) q d' (matOf (wOf r)) := by
        intro r hr
        rw [List.getD_eq_getElem PNs ([], []) (by rw [hPNs_len]; exact hr)]
        simp only [PNs, List.getElem_map, List.getElem_range]
        rw [hblk_eq r hr]
        have hmat_len : (matOf (wOf r)).length = T10Signed.mBlkNat q d' := by
          rw [matOf_length, hmb_nat]
        have hmat_sp : ∀ idx < T10Signed.mBlkNat q d',
            ((matOf (wOf r)).getD idx []).length = d' ∧
            ∀ a ∈ (matOf (wOf r)).getD idx [], a < q := by
          intro idx hidx
          rw [hmb_nat] at hidx
          exact matOf_spec hqpos (wOf r) idx hidx
        exact signedZeroSumP_eq hq hqm (by rw [hmb_nat]; exact hmb_m) (matOf (wOf r)) hmat_len hmat_sp
      have hPN_spec : ∀ r < B,
          let pn := PNs.getD r ([], [])
          pn.1.Nodup ∧ pn.2.Nodup ∧ List.Disjoint pn.1 pn.2 ∧
          (∀ i ∈ pn.1, i < mb) ∧ (∀ i ∈ pn.2, i < mb) ∧
          (pn.1 ≠ [] ∨ pn.2 ≠ []) ∧
          ∀ x : Fin d',
            (∑ i ∈ pn.1.toFinset,
                if hidx : 2 * n + k * (B * m_n1) + r * mb + i < m then
                  if hx : x.1 < n then
                    h' ⟨2 * n + k * (B * m_n1) + r * mb + i, hidx⟩ ⟨x.1, hx⟩
                  else 0 else 0) -
            (∑ i ∈ pn.2.toFinset,
                if hidx : 2 * n + k * (B * m_n1) + r * mb + i < m then
                  if hx : x.1 < n then
                    h' ⟨2 * n + k * (B * m_n1) + r * mb + i, hidx⟩ ⟨x.1, hx⟩
                  else 0 else 0) = 0 := by
        intro r hr
        rw [hPN_eq r hr]
        let w' : Fin (T10Signed.mBlkNat q d') → Fin d' → ZMod q := fun i => wOf r ⟨i.1, by rw [← hmb_nat]; exact i.2⟩
        have hmat_w : matOf (wOf r) = matOf w' := by
          apply List.ext_getElem (by simp [matOf, hmb_nat])
          intro i _ _
          simp [matOf, w']
        rw [hmat_w]
        have hc := signedZeroSum_correct hq hqm (by rw [hmb_nat]; exact hmb_m) w'
        rcases hc with ⟨hPnd, hNnd, hdisj, hPlt, hNlt, hne, hsum⟩
        refine ⟨hPnd, hNnd, hdisj, fun i hi => by rw [← hmb_nat]; exact hPlt i hi,
          fun i hi => by rw [← hmb_nat]; exact hNlt i hi, hne, fun x => ?_⟩
        have hx := hsum x
        have hcongr1 : (∑ i ∈ (signedZeroSum (List.range m) (List.range q) q d' (matOf w')).1.toFinset,
            if hidx : 2 * n + k * (B * m_n1) + r * mb + i < m then
              if hx : x.1 < n then
                h' ⟨2 * n + k * (B * m_n1) + r * mb + i, hidx⟩ ⟨x.1, hx⟩
              else 0 else 0) =
            ∑ i ∈ (signedZeroSum (List.range m) (List.range q) q d' (matOf w')).1.toFinset,
              if hi : i < T10Signed.mBlkNat q d' then w' ⟨i, hi⟩ x else 0 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have him1 : i < mb := by rw [← hmb_nat]; exact hPlt i (List.mem_toFinset.1 hi)
          have him2 : i < T10Signed.mBlkNat q d' := by rw [hmb_nat]; exact him1
          have hidx : 2 * n + k * (B * m_n1) + r * mb + i < m := (hidx_bd r hr i him1).2
          have hxn : x.1 < n := by omega
          rw [dif_pos hidx, dif_pos hxn, dif_pos him2]
          dsimp only [w', wOf, xs]
          rw [dif_pos hr]
          congr 1; exact Fin.ext (by ring)
        have hcongr2 : (∑ i ∈ (signedZeroSum (List.range m) (List.range q) q d' (matOf w')).2.toFinset,
            if hidx : 2 * n + k * (B * m_n1) + r * mb + i < m then
              if hx : x.1 < n then
                h' ⟨2 * n + k * (B * m_n1) + r * mb + i, hidx⟩ ⟨x.1, hx⟩
              else 0 else 0) =
            ∑ i ∈ (signedZeroSum (List.range m) (List.range q) q d' (matOf w')).2.toFinset,
              if hi : i < T10Signed.mBlkNat q d' then w' ⟨i, hi⟩ x else 0 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have him1 : i < mb := by rw [← hmb_nat]; exact hNlt i (List.mem_toFinset.1 hi)
          have him2 : i < T10Signed.mBlkNat q d' := by rw [hmb_nat]; exact him1
          have hidx : 2 * n + k * (B * m_n1) + r * mb + i < m := (hidx_bd r hr i him1).2
          have hxn : x.1 < n := by omega
          rw [dif_pos hidx, dif_pos hxn, dif_pos him2]
          dsimp only [w', wOf, xs]
          rw [dif_pos hr]
          congr 1; exact Fin.ext (by ring)
        rw [hcongr1, hcongr2]
        exact hx
      set betas := (List.range B).map (fun r =>
        let pn := PNs.getD r ([], [])
        let posS := sumModQ q (pn.1.map (fun i => (sliceV.getD (r * mb + i) []).getD d' 0))
        let negS := sumModQ q (pn.2.map (fun i => (sliceV.getD (r * mb + i) []).getD d' 0))
        subq q posS negS)
      have hbetas_len : betas.length = B := by simp [betas]
      have hbetas_val : ∀ (r : ℕ) (hr : r < B),
          ((betas.getD r 0 : ℕ) : ZMod q) =
            (∑ i ∈ (PNs.getD r ([], [])).1.toFinset, if hi : i < mb then
                h' ⟨2 * n + k * (B * m_n1) + r * mb + i, (hidx_bd r hr i hi).2⟩ ⟨d', hd'_lt⟩ else 0) -
            (∑ i ∈ (PNs.getD r ([], [])).2.toFinset, if hi : i < mb then
                h' ⟨2 * n + k * (B * m_n1) + r * mb + i, (hidx_bd r hr i hi).2⟩ ⟨d', hd'_lt⟩ else 0) := by
        intro r hr
        rw [List.getD_eq_getElem betas 0 (by rw [hbetas_len]; exact hr)]
        simp only [betas, List.getElem_map, List.getElem_range]
        rw [cast_subq hq0]
        have hr_sp := hPN_spec r hr
        have hposS := (sumModQ_spec hqpos
          ((PNs.getD r ([], [])).1.map (fun i => (sliceV.getD (r * mb + i) []).getD d' 0))).2
        have hnegS := (sumModQ_spec hqpos
          ((PNs.getD r ([], [])).2.map (fun i => (sliceV.getD (r * mb + i) []).getD d' 0))).2
        rw [List.map_map] at hposS hnegS
        simp only [Function.comp_def] at hposS hnegS
        rw [hposS, hnegS]
        have hg : ∀ i (hi : i < mb),
            (((sliceV.getD (r * mb + i) []).getD d' 0 : ℕ) : ZMod q) =
              h' ⟨2 * n + k * (B * m_n1) + r * mb + i, (hidx_bd r hr i hi).2⟩ ⟨d', hd'_lt⟩ := by
          intro i hi
          have hsp := (hslice_spec r hr i hi).2.2
          exact congrFun hsp ⟨d', hd'_lt⟩
        rw [list_map_sum_toZMod_eq_toFinset _ hr_sp.1 hr_sp.2.2.2.1
            (fun i => (sliceV.getD (r * mb + i) []).getD d' 0)
            (fun i : Fin mb => h' ⟨2 * n + k * (B * m_n1) + r * mb + i.1, (hidx_bd r hr i.1 i.2).2⟩ ⟨d', hd'_lt⟩)
            hg,
          list_map_sum_toZMod_eq_toFinset _ hr_sp.2.1 hr_sp.2.2.2.2.1
            (fun i => (sliceV.getD (r * mb + i) []).getD d' 0)
            (fun i : Fin mb => h' ⟨2 * n + k * (B * m_n1) + r * mb + i.1, (hidx_bd r hr i.1 i.2).2⟩ ⟨d', hd'_lt⟩)
            hg]
      have hbetas_alpha : ∀ (r : Fin B),
          ((betas.getD r.1 0 : ℕ) : ZMod q) =
            ∑ i : Fin mb,
              alphaOfW q m d'
                (fun idx j => xs ⟨k, hkT⟩ ⟨r.1 * mb + idx.1, by
                  calc r.1 * mb + idx.1 < r.1 * mb + mb := Nat.add_lt_add_left idx.2 _
                    _ = (r.1 + 1) * mb := by ring
                    _ ≤ B * mb := Nat.mul_le_mul_right _ r.2
                    _ ≤ B * m_n1 := Nat.mul_le_mul_left _ hmb_le⟩ ⟨j.1, by omega⟩) i *
                xs ⟨k, hkT⟩ ⟨r.1 * mb + i.1, by
                  calc r.1 * mb + i.1 < r.1 * mb + mb := Nat.add_lt_add_left i.2 _
                    _ = (r.1 + 1) * mb := by ring
                    _ ≤ B * mb := Nat.mul_le_mul_right _ r.2
                    _ ≤ B * m_n1 := Nat.mul_le_mul_left _ hmb_le⟩ ⟨d', hd'_lt⟩ := by
        intro r
        rw [hbetas_val r.1 r.2]
        have hr_sp := hPN_spec r.1 r.2
        have hsub := list_toFinset_sub_eq_alpha (PNs.getD r.1 ([], [])).1 (PNs.getD r.1 ([], [])).2
          hr_sp.1 hr_sp.2.1 hr_sp.2.2.1 hr_sp.2.2.2.1 hr_sp.2.2.2.2.1
          (fun i => xs ⟨k, hkT⟩ ⟨r.1 * mb + i.1, by
            calc r.1 * mb + i.1 < r.1 * mb + mb := Nat.add_lt_add_left i.2 _
              _ = (r.1 + 1) * mb := by ring
              _ ≤ B * mb := Nat.mul_le_mul_right _ r.2
              _ ≤ B * m_n1 := Nat.mul_le_mul_left _ hmb_le⟩ ⟨d', hd'_lt⟩)
        have hcongr_pn : ∀ (l : List ℕ) (hlt : ∀ i ∈ l, i < mb),
            (∑ i ∈ l.toFinset, if hi : i < mb then
              h' ⟨2 * n + k * (B * m_n1) + r.1 * mb + i, (hidx_bd r.1 r.2 i hi).2⟩ ⟨d', hd'_lt⟩ else 0) =
            (∑ i ∈ l.toFinset, if hi : i < mb then
              xs ⟨k, hkT⟩ ⟨r.1 * mb + i, by
                calc r.1 * mb + i < r.1 * mb + mb := Nat.add_lt_add_left hi _
                  _ = (r.1 + 1) * mb := by ring
                  _ ≤ B * mb := Nat.mul_le_mul_right _ r.2
                  _ ≤ B * m_n1 := Nat.mul_le_mul_left _ hmb_le⟩ ⟨d', hd'_lt⟩ else 0) := by
          intro l hlt
          refine Finset.sum_congr rfl fun i hi => ?_
          have him := hlt i (List.mem_toFinset.1 hi)
          rw [dif_pos him, dif_pos him]
          dsimp only [xs]; congr 1; exact Fin.ext (by ring)
        rw [hcongr_pn _ hr_sp.2.2.2.1, hcongr_pn _ hr_sp.2.2.2.2.1, hsub]
        refine Finset.sum_congr rfl fun i _ => ?_
        have halpha_eq : alphaOfW q m d'
            (fun idx j => xs ⟨k, hkT⟩ ⟨r.1 * mb + idx.1, by
              calc r.1 * mb + idx.1 < r.1 * mb + mb := Nat.add_lt_add_left idx.2 _
                _ = (r.1 + 1) * mb := by ring
                _ ≤ B * mb := Nat.mul_le_mul_right _ r.2
                _ ≤ B * m_n1 := Nat.mul_le_mul_left _ hmb_le⟩ ⟨j.1, by omega⟩) i =
            if (PNs.getD r.1 ([], [])).1.any (· == i.1) then (1 : ZMod q)
            else if (PNs.getD r.1 ([], [])).2.any (· == i.1) then (-1 : ZMod q) else 0 := by
          rw [hPN_eq r.1 r.2]
          unfold alphaOfW
          have hw_eq : (fun idx j => xs ⟨k, hkT⟩ ⟨r.1 * mb + idx.1, by
              calc r.1 * mb + idx.1 < r.1 * mb + mb := Nat.add_lt_add_left idx.2 _
                _ = (r.1 + 1) * mb := by ring
                _ ≤ B * mb := Nat.mul_le_mul_right _ r.2
                _ ≤ B * m_n1 := Nat.mul_le_mul_left _ hmb_le⟩ ⟨j.1, by omega⟩) = wOf r.1 := by
            funext idx j; dsimp only [wOf]; rw [dif_pos r.2]
          rw [hw_eq]
        rw [halpha_eq]
      set dp := subsetSumDPP (List.range q) q betas
      have hdp_eq : dp = subsetSumDP (List.range q) q betas := subsetSumDPP_eq q hqpos betas
      have hdp_inv := subsetSumDP_sound hqpos betas
      have hdp_cmp := subsetSumDP_complete hqpos betas
      have hok_iff : ((dp.length == q) && dp.all Prod.fst) = true ↔
          sliceOK q m n B d (xs ⟨k, hkT⟩) := by
        rw [hdp_eq]
        have hdplen : (subsetSumDP (List.range q) q betas).length = q := hdp_inv.1
        constructor
        · intro hall _ _ a
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hall
          have ha_mem : (subsetSumDP (List.range q) q betas).getD a.val (false, []) ∈
              subsetSumDP (List.range q) q betas := by
            rw [List.getD_eq_getElem _ _ (by rw [hdplen]; exact ZMod.val_lt a)]
            exact List.getElem_mem _
          have htrue : ((subsetSumDP (List.range q) q betas).getD a.val (false, [])).1 = true :=
            hall.2 _ ha_mem
          have hsd := hdp_inv.2.2 a.val (ZMod.val_lt a) htrue
          refine ⟨Finset.univ.filter (fun r : Fin B =>
            ((subsetSumDP (List.range q) q betas).getD a.val (false, [])).2.any (· == r.1)), ?_⟩
          have hsum_eq :
              (∑ r ∈ Finset.univ.filter (fun r : Fin B =>
                  ((subsetSumDP (List.range q) q betas).getD a.val (false, [])).2.any (· == r.1)),
                ∑ i : Fin mb,
                  alphaOfW q m d' (fun idx j => xs ⟨k, hkT⟩ ⟨r.1 * mb + idx.1, by
                    calc r.1 * mb + idx.1 < r.1 * mb + mb := Nat.add_lt_add_left idx.2 _
                      _ = (r.1 + 1) * mb := by ring
                      _ ≤ B * mb := Nat.mul_le_mul_right _ r.2
                      _ ≤ B * m_n1 := Nat.mul_le_mul_left _ hmb_le⟩ ⟨j.1, by omega⟩) i *
                  xs ⟨k, hkT⟩ ⟨r.1 * mb + i.1, by
                    calc r.1 * mb + i.1 < r.1 * mb + mb := Nat.add_lt_add_left i.2 _
                      _ = (r.1 + 1) * mb := by ring
                      _ ≤ B * mb := Nat.mul_le_mul_right _ r.2
                      _ ≤ B * m_n1 := Nat.mul_le_mul_left _ hmb_le⟩ ⟨d', hd'_lt⟩) =
              (((subsetSumDP (List.range q) q betas).getD a.val (false, [])).2.map
                (fun idx => (betas.getD idx 0 : ZMod q))).sum := by
            have h1 : ∀ r : Fin B,
                (∑ i : Fin mb,
                  alphaOfW q m d' (fun idx j => xs ⟨k, hkT⟩ ⟨r.1 * mb + idx.1, by
                    calc r.1 * mb + idx.1 < r.1 * mb + mb := Nat.add_lt_add_left idx.2 _
                      _ = (r.1 + 1) * mb := by ring
                      _ ≤ B * mb := Nat.mul_le_mul_right _ r.2
                      _ ≤ B * m_n1 := Nat.mul_le_mul_left _ hmb_le⟩ ⟨j.1, by omega⟩) i *
                  xs ⟨k, hkT⟩ ⟨r.1 * mb + i.1, by
                    calc r.1 * mb + i.1 < r.1 * mb + mb := Nat.add_lt_add_left i.2 _
                      _ = (r.1 + 1) * mb := by ring
                      _ ≤ B * mb := Nat.mul_le_mul_right _ r.2
                      _ ≤ B * m_n1 := Nat.mul_le_mul_left _ hmb_le⟩ ⟨d', hd'_lt⟩) =
                (betas.getD r.1 0 : ZMod q) := fun r => (hbetas_alpha r).symm
            rw [Finset.sum_congr rfl (fun r _ => h1 r)]
            have hr_lt : ∀ r ∈ ((subsetSumDP (List.range q) q betas).getD a.val (false, [])).2, r < B := by
              intro r hr
              have := hsd.2.1.subset hr
              rw [List.mem_range, hbetas_len] at this
              exact this
            rw [list_map_sum_toZMod_eq_toFinset _ hsd.1 hr_lt (fun r => betas.getD r 0)
              (fun r : Fin B => (betas.getD r.1 0 : ZMod q)) (fun _ _ => rfl)]
            symm
            refine Finset.sum_bij (fun r hr => ⟨r, hr_lt r (List.mem_toFinset.1 hr)⟩) ?_ ?_ ?_ ?_
            · intro r hr
              rw [List.mem_toFinset] at hr
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _, List.any_eq_true.2 ⟨r, hr, beq_self_eq_true _⟩⟩
            · intro r₁ _ r₂ _ heq; exact congrArg Fin.val heq
            · intro r hr
              rw [Finset.mem_filter] at hr
              obtain ⟨x, hx, hxr⟩ := List.any_eq_true.1 hr.2
              rw [beq_iff_eq] at hxr
              exact ⟨x, List.mem_toFinset.2 hx, Fin.ext hxr⟩
            · intro r hr
              rw [dif_pos (hr_lt r (List.mem_toFinset.1 hr))]
          rw [hsum_eq, hsd.2.2, ZMod.natCast_zmod_val]
        · intro hsok
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
          refine ⟨hdplen, fun e he => ?_⟩
          obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.1 he
          have haq : a < q := by rw [← hdplen]; exact ha
          rw [← List.getD_eq_getElem _ (false, []) ha]
          obtain ⟨T_set, hT_sum⟩ := hsok hd1 ih_le (a : ZMod q)
          rw [hdp_cmp a haq]
          let e_fin : Fin B ↪ Fin betas.length :=
            ⟨fun r => ⟨r.1, by rw [hbetas_len]; exact r.2⟩,
             fun _ _ heq => Fin.ext (congrArg (@Fin.val betas.length) heq)⟩
          let T_fin : Finset (Fin betas.length) := T_set.map e_fin
          refine ⟨T_fin, ?_⟩
          rw [Finset.sum_map]
          change ∑ r ∈ T_set, ((betas.getD r.1 0 : ℕ) : ZMod q) = _
          rw [← hT_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hba := hbetas_alpha r
          dsimp only [mb, d'] at hba
          exact hba
      have hstep_body :
          (fwdStep (List.range m) (List.range q) (List.range n) q B m_n1 V' st k) =
            let next : FwdState :=
              if ((dp.length == q) && dp.all Prod.fst) then
                let negVecs := (List.range B).flatMap (fun r =>
                  (PNs.getD r ([], [])).2.map (fun i => sliceV.getD (r * mb + i) []))
                let c_vec := vsum q (List.range n) negVecs
                let target_d' := subq q (st.2.1.getD d' 0) (c_vec.getD d' 0)
                let t_next := (List.range d').map (fun x =>
                  subq q (st.2.1.getD x 0) (c_vec.getD x 0))
                (d', t_next, (d, k, mb, PNs, dp, target_d') :: st.2.2)
              else st
            if okFwd (m + 1) q next then next else (0, [], []) := by
        unfold fwdStep
        dsimp only
        have hbeq : (st.1 == 0) ≠ true := by simp [show st.1 ≠ 0 from hst0]
        rw [List.length_range, if_neg hbeq, hmb_eq, hbRange, hdRange]
      rw [hstep_body]
      by_cases hpass : ((dp.length == q) && dp.all Prod.fst) = true
      · have hsok : sliceOK q m n B d (xs ⟨k, hkT⟩) := hok_iff.1 hpass
        have hrem_s : T10Prob.remAfter (fun _ => sliceOK q m n B) n xs (k + 1) = d' := by
          dsimp only [T10Prob.remAfter]
          rw [dif_pos hkT, ← ih_rem, if_neg hst0, if_pos hsok]
        set negVecs := (List.range B).flatMap (fun r =>
          (PNs.getD r ([], [])).2.map (fun i => sliceV.getD (r * mb + i) []))
        set c_vec := vsum q (List.range n) negVecs
        set target_d' := subq q (st.2.1.getD d' 0) (c_vec.getD d' 0)
        set t_next := (List.range d').map (fun x => subq q (st.2.1.getD x 0) (c_vec.getD x 0))
        set rec : FwdRec := (d, k, mb, PNs, dp, target_d')
        have hneg_spec : ∀ v ∈ negVecs, v.length = n ∧ ∀ a ∈ v, a < q := by
          intro v hv
          obtain ⟨r, hr, hv_r⟩ := List.mem_flatMap.1 hv
          rw [List.mem_range] at hr
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv_r
          have him := (hPN_spec r hr).2.2.2.2.1 i hi
          exact ⟨(hslice_spec r hr i him).1, (hslice_spec r hr i him).2.1⟩
        have hc_spec := vsum_range_spec hqpos negVecs hneg_spec
        have hc_sum : ∀ (x : Fin n),
            toFinV n c_vec x =
              ∑ r : Fin B, ∑ i ∈ (PNs.getD r.1 ([], [])).2.toFinset,
                if hi : i < mb then
                  h' ⟨2 * n + k * (B * m_n1) + r.1 * mb + i, (hidx_bd r.1 r.2 i hi).2⟩ x
                else 0 := by
          intro x
          have htv : toFinV n c_vec x = toV q c_vec x.1 := rfl
          rw [htv, hc_spec.2.2]
          have htoV_sum : ∀ (vs : List (List ℕ)), ((vs.map (toV q)).sum) x.1 = (vs.map (fun v => toV q v x.1)).sum := by
            intro vs
            induction vs with
            | nil => simp
            | cons v vs ih => simp [ih]
          rw [htoV_sum, show negVecs = (List.range B).flatMap (fun r =>
            (PNs.getD r ([], [])).2.map (fun i => sliceV.getD (r * mb + i) [])) from rfl,
            List.map_flatMap, list_sum_flatMap]
          have hmap_r : ((List.range B).map (fun r =>
              ((PNs.getD r ([], [])).2.map (fun i => sliceV.getD (r * mb + i) []) |>.map (fun v => toV q v x.1)).sum)) =
              (List.range B).map (fun r =>
                if hr : r < B then
                  ∑ i ∈ (PNs.getD r ([], [])).2.toFinset, if hi : i < mb then
                    h' ⟨2 * n + k * (B * m_n1) + r * mb + i, (hidx_bd r hr i hi).2⟩ x else 0
                else 0) := by
            refine List.map_congr_left fun r hr => ?_
            rw [List.mem_range] at hr
            rw [dif_pos hr, List.map_map]
            have hr_sp := hPN_spec r hr
            have hmap_fn : ((PNs.getD r ([], [])).2.map ((fun v => toV q v x.1) ∘
                (fun i => sliceV.getD (r * mb + i) []))) =
                (PNs.getD r ([], [])).2.map (fun i => (((sliceV.getD (r * mb + i) []).getD x.1 0 : ℕ) : ZMod q)) := rfl
            rw [hmap_fn]
            exact list_map_sum_toZMod_eq_toFinset _ hr_sp.2.1 hr_sp.2.2.2.2.1
              (fun i => (sliceV.getD (r * mb + i) []).getD x.1 0)
              (fun i : Fin mb => h' ⟨2 * n + k * (B * m_n1) + r * mb + i.1, (hidx_bd r hr i.1 i.2).2⟩ x)
              (fun i hi => congrFun (hslice_spec r hr i hi).2.2 x)
          rw [hmap_r]
          clear hmap_r
          have hrange_fin : ∀ (m₀ : ℕ) (f : ℕ → ZMod q),
              ((List.range m₀).map f).sum = ∑ r : Fin m₀, (if hr : r.1 < m₀ then f r.1 else 0) := by
            intro m₀ f
            induction m₀ with
            | zero => simp
            | succ m₀ ihm =>
              rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
                ihm, Fin.sum_univ_castSucc]
              simp only [Fin.val_castSucc, Fin.val_last, Nat.lt_succ_self, ↓reduceDIte]
              congr 1
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [dif_pos r.2, dif_pos (Nat.lt_succ_of_lt r.2)]
          rw [hrange_fin]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [dif_pos r.2, dif_pos r.2]
        have htd_lt : target_d' < q := subq_lt hqpos _ _
        have htd_cast : ((target_d' : ℕ) : ZMod q) =
            ((st.2.1.getD d' 0 : ℕ) : ZMod q) - toFinV n c_vec ⟨d', hd'_lt⟩ := by
          dsimp only [target_d']
          rw [cast_subq hq0]
          rfl
        have htn_len : t_next.length = d' := by simp [t_next]
        have htn_lt : ∀ a ∈ t_next, a < q := by
          intro a ha
          obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha
          exact subq_lt hqpos _ _
        have htn_cast : ∀ (x : ℕ) (hx : x < d'),
            ((t_next.getD x 0 : ℕ) : ZMod q) =
              ((st.2.1.getD x 0 : ℕ) : ZMod q) - toFinV n c_vec ⟨x, Nat.lt_trans hx hd'_lt⟩ := by
          intro x hx
          rw [List.getD_eq_getElem t_next 0 (by rw [htn_len]; exact hx)]
          simp only [t_next, List.getElem_map, List.getElem_range]
          rw [cast_subq hq0]
          rfl
        have hrec_valid : RecValid q m n B h' rec st.2.1 t_next := by
          refine ⟨hd1, ih_le, hkT, rfl, hm_pos, hPNs_len, hPN_spec, ?_, fun a ha => ?_,
            htd_lt, ih_len, ih_lt, htn_len, htn_lt, ?_⟩
          · dsimp only [rec]; rw [hdp_eq]; exact hdp_inv.1
          · have htrue : ((dp.getD a (false, [])).1) = true := by
              simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hpass
              apply hpass.2
              rw [List.getD_eq_getElem dp (false, []) (by rw [hdp_eq, hdp_inv.1]; exact ha)]
              exact List.getElem_mem _
            dsimp only [rec]
            rw [hdp_eq] at htrue ⊢
            have hsd := hdp_inv.2.2 a ha htrue
            have hsd_sub : (subsetSumDP (List.range q) q betas |>.getD a (false, [])).2.Sublist (List.range B) := by
              rw [← hbetas_len]; exact hsd.2.1
            refine ⟨hsd.1, hsd_sub, ?_⟩
            have hT_sub_B : ∀ r ∈ (subsetSumDP (List.range q) q betas |>.getD a (false, [])).2, r < B := by
              intro r hr; have := hsd_sub.subset hr; rwa [List.mem_range] at this
            have hsum_dp := hsd.2.2
            rw [list_map_sum_toZMod_eq_toFinset _ hsd.1 hT_sub_B (fun r => betas.getD r 0)
              (fun r : Fin B => (betas.getD r.1 0 : ZMod q)) (fun _ _ => rfl)] at hsum_dp
            rw [← hsum_dp]
            refine Finset.sum_congr rfl fun r hr => ?_
            have hrB : r < B := hT_sub_B r (List.mem_toFinset.1 hr)
            rw [dif_pos hrB, dif_pos hrB]
            dsimp only
            rw [hbetas_val r hrB]
            have hr_sp := hPN_spec r hrB
            refine congrArg₂ (· - ·) ?_ ?_
            · refine Finset.sum_congr rfl fun i hi => ?_
              have him := hr_sp.2.2.2.1 i (List.mem_toFinset.1 hi)
              rw [dif_pos (hidx_bd r hrB i him).2, dif_pos hd'_lt, dif_pos him]
            · refine Finset.sum_congr rfl fun i hi => ?_
              have him := hr_sp.2.2.2.2.1 i (List.mem_toFinset.1 hi)
              rw [dif_pos (hidx_bd r hrB i him).2, dif_pos hd'_lt, dif_pos him]
          · have hc_eq : (∑ r : Fin B, ∑ i ∈ (PNs.getD r.1 ([], [])).2.toFinset,
                if hidx : 2 * n + k * (B * m_n1) + r.1 * mb + i < m then
                  h' ⟨2 * n + k * (B * m_n1) + r.1 * mb + i, hidx⟩
                else 0) = toFinV n c_vec := by
              funext x
              simp only [Finset.sum_apply, dite_apply, Pi.zero_apply]
              rw [hc_sum x]
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i hi => ?_
              have him := (hPN_spec r.1 r.2).2.2.2.2.1 i (List.mem_toFinset.1 hi)
              rw [dif_pos (hidx_bd r.1 r.2 i him).2, dif_pos him]
            dsimp only [rec]
            rw [hc_eq]
            refine ⟨?_, fun x hx => ?_⟩
            · rw [dif_pos hd'_lt]; exact htd_cast
            · rw [dif_pos (Nat.lt_trans hx hd'_lt)]; exact htn_cast x hx
        have hnext_chain : RecChain q m n B h' t_next d' (k + 1) (rec :: st.2.2) :=
          ⟨st.2.1, hdd'.symm, ih_le, Nat.lt_succ_self k, hrec_valid, by rw [← hdd']; exact ih_chain⟩
        have hok_next : okFwd (m + 1) q (d', t_next, rec :: st.2.2) = true :=
          okFwd_of_recChain hq hn hqm hB_pos hB_le hm_pos hd'_lt.le htn_len htn_lt
            (by rw [List.length_cons, ih_recs_len]; dsimp only [d] at hd1; omega) hnext_chain
        rw [if_pos hpass, if_pos hok_next, hrem_s]
        refine ⟨hd'_lt.le, rfl, htn_len, htn_lt, ?_, hnext_chain⟩
        rw [List.length_cons, ih_recs_len]; dsimp only [d', d] at *; omega
      · have hfail_pass : ((dp.length == q) && dp.all Prod.fst) = false := Bool.eq_false_iff.2 hpass
        have hfail_nt : ((dp.length == q) && dp.all Prod.fst) ≠ true := by
          rw [hfail_pass]; decide
        have hnsok : ¬ sliceOK q m n B d (xs ⟨k, hkT⟩) := fun hs => hpass (hok_iff.2 hs)
        have hrem_s : T10Prob.remAfter (fun _ => sliceOK q m n B) n xs (k + 1) = d := by
          dsimp only [T10Prob.remAfter]
          rw [dif_pos hkT, ← ih_rem, if_neg hst0, if_neg hnsok]
        rw [if_neg hfail_nt, if_pos hok_st, hrem_s]
        exact ⟨ih_le, rfl, ih_len, ih_lt, ih_recs_len, recChain_mono_k (Nat.le_succ k) ih_chain⟩

private theorem list_range_map_sum_eq_fin_sum {R : Type*} [AddCommMonoid R] (B : ℕ) (f : ℕ → R) :
    ((List.range B).map f).sum = ∑ r : Fin B, f r.1 := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

private theorem nodup_flatMap {α β : Type*} (l : List α) (g : α → List β)
    (hl : l.Nodup) (hg : ∀ a ∈ l, (g a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ z, z ∈ g a → z ∈ g b → False) :
    (l.flatMap g).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hg a List.mem_cons_self,
      ih hl.2 (fun x hx => hg x (List.mem_cons_of_mem _ hx))
        (fun x hx y hy => hdisj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)), ?_⟩
    intro z hza z' hzl heq
    subst heq
    obtain ⟨b, hb, hzb⟩ := List.mem_flatMap.1 hzl
    have hne : a ≠ b := fun h => hl.1 (h ▸ hb)
    exact hdisj a List.mem_cons_self b (List.mem_cons_of_mem _ hb) hne z hza hzb

def BwdInv (q n m B m_n1 pos0 : ℕ) (h' : Fin m → Fin n → ZMod q)
    (d_cur : ℕ) (t_cur : List ℕ) (k_bound : ℕ) (st : BwdState) : Prop :=
  st.1.Nodup ∧ pos0 ∈ st.1 ∧ (∀ idx ∈ st.1, idx < m) ∧
  (∀ idx ∈ st.1, idx = pos0 ∨
    ∃ j < 4 * n + 2, k_bound ≤ j ∧ 2 * n + j * (B * m_n1) ≤ idx ∧ idx < 2 * n + (j + 1) * (B * m_n1)) ∧
  st.2.length = n ∧ (∀ a ∈ st.2, a < q) ∧
  toFinV n st.2 = (∑ idx ∈ st.1.toFinset, if hidx : idx < m then h' ⟨idx, hidx⟩ else 0) ∧
  ∀ x : ℕ, x < d_cur → ((st.2.getD x 0 : ℕ) : ZMod q) = ((t_cur.getD x 0 : ℕ) : ZMod q)

theorem foldl_bwdStep_preserves {q n m : ℕ} [Fact q.Prime] (hq : 5 ≤ q) (hn : 1 ≤ n)
    (_hqm : q ≤ m) (hB_le : 2 * q.size + 2 ≤ m)
    (hm : 2 * n + 1 + (4 * n + 2) * (2 * q.size + 2) * T10Prob.mBlk q (n - 1) ≤ m)
    (h' : Fin m → Fin n → ZMod q)
    (V' : List (List ℕ)) (_hV'_len : V'.length = m - 2 * n)
    (hV'_spec : ∀ idx (_h2n : 2 * n ≤ idx) (hm' : idx < m),
      (V'.getD (idx - 2 * n) []).length = n ∧
      (∀ a ∈ V'.getD (idx - 2 * n) [], a < q) ∧
      toFinV n (V'.getD (idx - 2 * n) []) = h' ⟨idx, hm'⟩) :
    let B := 2 * q.size + 2
    let T := 4 * n + 2
    let m_n1 := T10Prob.mBlk q (n - 1)
    let pos0 := 2 * n + T * (B * m_n1)
    ∀ (recs : List FwdRec) (t_cur : List ℕ) (d_cur k_bound : ℕ) (st : BwdState),
      RecChain q m n B h' t_cur d_cur k_bound recs →
      BwdInv q n m B m_n1 pos0 h' d_cur t_cur k_bound st →
      ∃ t_end d_end k_end,
        RecChain q m n B h' t_end d_end k_end [] ∧
        BwdInv q n m B m_n1 pos0 h' d_end t_end k_end
          (recs.foldl (bwdStep (List.range m) q n B m_n1 V') st) := by
  have _ : NeZero q := ⟨by omega⟩
  have hq0 : q ≠ 0 := by omega
  have hqpos : 0 < q := by omega
  intro B T m_n1 pos0 recs
  have hm_pos : pos0 < m := by
    dsimp only [pos0, T, B, m_n1] at *; rw [← mul_assoc]; omega
  have hn_le : n ≤ m := by omega
  induction recs with
  | nil =>
    intro t_cur d_cur k_bound st hc hinv
    exact ⟨t_cur, d_cur, k_bound, hc, hinv⟩
  | cons rec rest ih =>
    intro t_cur d_cur k_bound st hc hinv
    rcases hc with ⟨t_prev, hd_eq, hdn, hj_lt, hrv, hrest⟩
    rcases hrv with ⟨hd1, _, hjT, hmb, _, hPNlen, hPN, hdp_len, hdp, htd_lt, _, _, _, _, hc_eqs⟩
    rcases hinv with ⟨hst_nd, hpos0_mem, hst_lt, hst_int, hst2_len, hst2_lt, hst2_sum, hst2_pref⟩
    dsimp only at hdp htd_lt hc_eqs
    set d' := rec.1 - 1
    have hd'_eq : d' = d_cur := by omega
    have hd'_lt : d' < n := by omega
    set j := rec.2.1
    set mb := rec.2.2.1
    set PNs := rec.2.2.2.1
    set dp := rec.2.2.2.2.1
    set target_d' := rec.2.2.2.2.2
    set a_d := subq q target_d' (st.2.getD d' 0)
    have ha_lt : a_d < q := subq_lt hqpos _ _
    have ha_cast : ((a_d : ℕ) : ZMod q) =
        ((target_d' : ℕ) : ZMod q) - ((st.2.getD d' 0 : ℕ) : ZMod q) := cast_subq hq0 _ _
    set T_a := (dp.getD a_d (false, [])).2
    have hTa_spec := hdp a_d ha_lt
    have hTa_sub : ∀ r ∈ T_a, r < B := fun r hr => by
      have := hTa_spec.2.1.subset hr; rwa [List.mem_range] at this
    set base := 2 * n + j * (B * m_n1)
    have hbRange : (List.range m).take B = List.range B := by
      rw [List.take_range, min_eq_left hB_le]
    have hnRange : (List.range m).take n = List.range n := by
      rw [List.take_range, min_eq_left hn_le]
    let g_sub : ℕ → List ℕ := fun r =>
      let pn := PNs.getD r ([], [])
      let sub := if T_a.any (· == r) then pn.1 else pn.2
      sub.map (fun i => base + r * mb + i)
    set R_a := (List.range B).flatMap g_sub
    have hRa_interval : ∀ r < B, ∀ idx ∈ g_sub r,
        base + r * mb ≤ idx ∧ idx < base + (r + 1) * mb := by
      intro r hr idx hidx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hidx
      have hr_sp := hPN r hr
      have hi_lt : i < mb := by
        split_ifs at hi
        · exact hr_sp.2.2.2.1 i hi
        · exact hr_sp.2.2.2.2.1 i hi
      refine ⟨by omega, ?_⟩
      calc base + r * mb + i < base + r * mb + mb := Nat.add_lt_add_left hi_lt _
        _ = base + (r + 1) * mb := by ring
    have hRa_slice : ∀ idx ∈ R_a,
        2 * n + j * (B * m_n1) ≤ idx ∧ idx < 2 * n + (j + 1) * (B * m_n1) := by
      intro idx hidx
      obtain ⟨r, hr, hidx_r⟩ := List.mem_flatMap.1 hidx
      rw [List.mem_range] at hr
      have hri := hRa_interval r hr idx hidx_r
      have hmb_le : mb ≤ m_n1 := by rw [hmb]; exact T10Prob.mBlk_mono (by omega)
      have hB_mb : (r + 1) * mb ≤ B * m_n1 :=
        (Nat.mul_le_mul_right mb hr).trans (Nat.mul_le_mul_left B hmb_le)
      have h_upper : base + (r + 1) * mb ≤ 2 * n + (j + 1) * (B * m_n1) := by
        calc base + (r + 1) * mb
            = 2 * n + j * (B * m_n1) + (r + 1) * mb := rfl
          _ ≤ 2 * n + j * (B * m_n1) + B * m_n1 := Nat.add_le_add_left hB_mb _
          _ = 2 * n + (j + 1) * (B * m_n1) := by ring
      exact ⟨by dsimp only [base] at hri; omega, hri.2.trans_le h_upper⟩
    have hRa_lt_m : ∀ idx ∈ R_a, 2 * n ≤ idx ∧ idx < m := by
      intro idx hidx
      have hsl := hRa_slice idx hidx
      have h1 : (j + 1) * (B * m_n1) ≤ T * (B * m_n1) := Nat.mul_le_mul_right _ hjT
      exact ⟨by omega, by dsimp only [pos0] at hm_pos; omega⟩
    have hRa_nodup : R_a.Nodup := by
      refine nodup_flatMap (List.range B) g_sub List.nodup_range (fun r hr => ?_) (fun r₁ hr₁ r₂ hr₂ hne z hz₁ hz₂ => ?_)
      · rw [List.mem_range] at hr
        have hr_sp := hPN r hr
        have hsub_nd : (if T_a.any (· == r) then (PNs.getD r ([], [])).1 else (PNs.getD r ([], [])).2).Nodup := by
          split_ifs <;> [exact hr_sp.1; exact hr_sp.2.1]
        exact hsub_nd.map (fun a b h => by omega)
      · rw [List.mem_range] at hr₁ hr₂
        have hi₁ := hRa_interval r₁ hr₁ z hz₁
        have hi₂ := hRa_interval r₂ hr₂ z hz₂
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hle : (r₁ + 1) * mb ≤ r₂ * mb := Nat.mul_le_mul_right mb hlt
          omega
        · have hle : (r₂ + 1) * mb ≤ r₁ * mb := Nat.mul_le_mul_right mb hlt
          omega
    have hdisj_st_Ra : ∀ idx ∈ st.1, idx ∉ R_a := by
      intro idx hidx_st hidx_Ra
      have hsl := hRa_slice idx hidx_Ra
      rcases hst_int idx hidx_st with rfl | ⟨j', _, hkj', hlo', hhi'⟩
      · have h1 : (j + 1) * (B * m_n1) ≤ T * (B * m_n1) := Nat.mul_le_mul_right _ hjT
        dsimp only [pos0] at hsl; omega
      · have hj_lt_j' : j + 1 ≤ j' := by omega
        have h1 : (j + 1) * (B * m_n1) ≤ j' * (B * m_n1) := Nat.mul_le_mul_right _ hj_lt_j'
        omega
    have hnd_append : (st.1 ++ R_a).Nodup := by
      rw [List.nodup_append]
      refine ⟨hst_nd, hRa_nodup, fun a ha b hb heq => ?_⟩
      subst heq; exact hdisj_st_Ra a ha hb
    set sum_R := vsum q (List.range n) (R_a.map (fun idx => V'.getD (idx - 2 * n) []))
    have hRvecs_spec : ∀ v ∈ R_a.map (fun idx => V'.getD (idx - 2 * n) []), v.length = n ∧ ∀ a ∈ v, a < q := by
      intro v hv
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.1 hv
      have hbd := hRa_lt_m idx hidx
      exact ⟨(hV'_spec idx hbd.1 hbd.2).1, (hV'_spec idx hbd.1 hbd.2).2.1⟩
    have hsumR_spec := vsum_range_spec hqpos _ hRvecs_spec
    have hsumR_toFinV : toFinV n sum_R =
        ∑ idx ∈ R_a.toFinset, if hidx : idx < m then h' ⟨idx, hidx⟩ else 0 := by
      funext x
      have htv : toFinV n sum_R x = toV q sum_R x.1 := rfl
      rw [htv, hsumR_spec.2.2]
      simp only [Finset.sum_apply, dite_apply, Pi.zero_apply]
      have htoV_sum : ∀ (vs : List (List ℕ)), ((vs.map (toV q)).sum) x.1 = (vs.map (fun v => toV q v x.1)).sum := by
        intro vs
        induction vs with
        | nil => simp
        | cons v vs ihs => simp [ihs]
      rw [htoV_sum]
      exact list_map_toV_sum_eq_toFinset R_a hRa_nodup hRa_lt_m h' V'
        (fun idx h2n hm' => ⟨(hV'_spec idx h2n hm').1, (hV'_spec idx h2n hm').2.2⟩) x
    have hri_lt : ∀ r < B, ∀ i < mb,
        2 * n ≤ base + r * mb + i ∧ base + r * mb + i < m := by
      intro r hr i hi
      have hmb_le : mb ≤ m_n1 := by rw [hmb]; exact T10Prob.mBlk_mono (by omega)
      have h1 : r * mb + i < B * m_n1 := by
        calc r * mb + i < r * mb + mb := Nat.add_lt_add_left hi _
          _ = (r + 1) * mb := by ring
          _ ≤ B * mb := Nat.mul_le_mul_right _ hr
          _ ≤ B * m_n1 := Nat.mul_le_mul_left _ hmb_le
      have h2 : (j + 1) * (B * m_n1) ≤ T * (B * m_n1) := Nat.mul_le_mul_right _ hjT
      rw [Nat.succ_mul] at h2
      dsimp only [base, pos0] at hm_pos ⊢
      omega
    have hsumR_by_r : ∀ (x : Fin n),
        toFinV n sum_R x =
          ∑ r : Fin B,
            (if T_a.any (· == r.1) then
              ∑ i ∈ (PNs.getD r.1 ([], [])).1.toFinset, if hi : i < mb then
                h' ⟨base + r.1 * mb + i, (hri_lt r.1 r.2 i hi).2⟩ x else 0
            else
              ∑ i ∈ (PNs.getD r.1 ([], [])).2.toFinset, if hi : i < mb then
                h' ⟨base + r.1 * mb + i, (hri_lt r.1 r.2 i hi).2⟩ x else 0) := by
      intro x
      have htv : toFinV n sum_R x = toV q sum_R x.1 := rfl
      rw [htv, hsumR_spec.2.2]
      have htoV_sum : ∀ (vs : List (List ℕ)), ((vs.map (toV q)).sum) x.1 = (vs.map (fun v => toV q v x.1)).sum := by
        intro vs
        induction vs with
        | nil => simp
        | cons v vs ihs => simp [ihs]
      rw [htoV_sum, show R_a = (List.range B).flatMap g_sub from rfl,
        List.map_flatMap, List.map_flatMap, list_sum_flatMap]
      have hmap_r : ((List.range B).map (fun r =>
          (((g_sub r).map (fun idx => V'.getD (idx - 2 * n) [])).map (fun v => toV q v x.1)).sum)) =
          (List.range B).map (fun r =>
            if hr : r < B then
              if T_a.any (· == r) then
                ∑ i ∈ (PNs.getD r ([], [])).1.toFinset, if hi : i < mb then
                  h' ⟨base + r * mb + i, (hri_lt r hr i hi).2⟩ x else 0
              else
                ∑ i ∈ (PNs.getD r ([], [])).2.toFinset, if hi : i < mb then
                  h' ⟨base + r * mb + i, (hri_lt r hr i hi).2⟩ x else 0
            else 0) := by
        refine List.map_congr_left fun r hr => ?_
        rw [List.mem_range] at hr
        rw [dif_pos hr]
        have hr_sp := hPN r hr
        dsimp only [g_sub]
        rw [List.map_map, List.map_map]
        have hfn : ∀ (l : List ℕ) (hnd : l.Nodup) (hlt : ∀ i ∈ l, i < mb),
            (l.map ((fun v => toV q v x.1) ∘ (fun idx => V'.getD (idx - 2 * n) []) ∘
              (fun i => base + r * mb + i))).sum =
            ∑ i ∈ l.toFinset, if hi : i < mb then
              h' ⟨base + r * mb + i, (hri_lt r hr i hi).2⟩ x else 0 := by
          intro l hnd hlt
          have h1 : l.map ((fun v => toV q v x.1) ∘ (fun idx => V'.getD (idx - 2 * n) []) ∘
              (fun i => base + r * mb + i)) =
              l.map (fun i => (((V'.getD (base + r * mb + i - 2 * n) []).getD x.1 0 : ℕ) : ZMod q)) := rfl
          rw [h1]
          refine list_map_sum_toZMod_eq_toFinset l hnd hlt
            (fun i => (V'.getD (base + r * mb + i - 2 * n) []).getD x.1 0)
            (fun i : Fin mb => h' ⟨base + r * mb + i.1, (hri_lt r hr i.1 i.2).2⟩ x)
            (fun i hi => ?_)
          have hbd := hri_lt r hr i hi
          have hsp := (hV'_spec (base + r * mb + i) hbd.1 hbd.2).2.2
          exact congrFun hsp x
        by_cases hTa_r : T_a.any (· == r) = true
        · rw [if_pos hTa_r, if_pos hTa_r]
          exact hfn _ hr_sp.1 hr_sp.2.2.2.1
        · rw [if_neg hTa_r, if_neg hTa_r]
          exact hfn _ hr_sp.2.1 hr_sp.2.2.2.2.1
      rw [hmap_r, list_range_map_sum_eq_fin_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [dif_pos r.2]
    set next : BwdState := (st.1 ++ R_a, vadd q st.2 sum_R)
    have hnext_len : next.2.length = n := by
      dsimp only [next]
      rw [length_vadd q st.2 sum_R (hst2_len.trans hsumR_spec.1.symm), hst2_len]
    have hnext_lt : ∀ a ∈ next.2, a < q := vadd_lt hqpos _ _
    have hnext_sum : toFinV n next.2 =
        ∑ idx ∈ next.1.toFinset, if hidx : idx < m then h' ⟨idx, hidx⟩ else 0 := by
      funext x
      have htv1 : toFinV n next.2 x = toV q (vadd q st.2 sum_R) x.1 := rfl
      rw [htv1, toV_vadd hq0 st.2 sum_R (hst2_len.trans hsumR_spec.1.symm)]
      have htv2 : (toV q st.2 + toV q sum_R) x.1 = toFinV n st.2 x + toFinV n sum_R x := rfl
      rw [htv2, hst2_sum, hsumR_toFinV]
      simp only [Finset.sum_apply]
      dsimp only [next]
      rw [List.toFinset_append, Finset.sum_union]
      rw [Finset.disjoint_left]
      intro idx h1 h2
      rw [List.mem_toFinset] at h1 h2
      exact hdisj_st_Ra idx h1 h2
    have hnext_pref : ∀ x : ℕ, x < d_cur + 1 →
        ((next.2.getD x 0 : ℕ) : ZMod q) = ((t_prev.getD x 0 : ℕ) : ZMod q) := by
      intro x hx
      have hx_n : x < n := by omega
      have htv_next : ((next.2.getD x 0 : ℕ) : ZMod q) = toFinV n next.2 ⟨x, hx_n⟩ := rfl
      have htv_st : ((st.2.getD x 0 : ℕ) : ZMod q) = toFinV n st.2 ⟨x, hx_n⟩ := rfl
      have hnext_at_x : ((next.2.getD x 0 : ℕ) : ZMod q) =
          ((st.2.getD x 0 : ℕ) : ZMod q) + toFinV n sum_R ⟨x, hx_n⟩ := by
        have h1 : toFinV n next.2 ⟨x, hx_n⟩ = toV q (vadd q st.2 sum_R) x := rfl
        rw [htv_next, h1, toV_vadd hq0 st.2 sum_R (hst2_len.trans hsumR_spec.1.symm)]
        rfl
      rw [hnext_at_x, hsumR_by_r ⟨x, hx_n⟩]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hxd | rfl
      · have hpn_eq : ∀ r : Fin B,
            (if T_a.any (· == r.1) then
              ∑ i ∈ (PNs.getD r.1 ([], [])).1.toFinset, if hi : i < mb then
                h' ⟨base + r.1 * mb + i, (hri_lt r.1 r.2 i hi).2⟩ ⟨x, hx_n⟩ else 0
            else
              ∑ i ∈ (PNs.getD r.1 ([], [])).2.toFinset, if hi : i < mb then
                h' ⟨base + r.1 * mb + i, (hri_lt r.1 r.2 i hi).2⟩ ⟨x, hx_n⟩ else 0) =
            ∑ i ∈ (PNs.getD r.1 ([], [])).2.toFinset, if hi : i < mb then
              h' ⟨base + r.1 * mb + i, (hri_lt r.1 r.2 i hi).2⟩ ⟨x, hx_n⟩ else 0 := by
          intro r
          split_ifs
          · have hr0 := (hPN r.1 r.2).2.2.2.2.2.2 ⟨x, by omega⟩
            have hc1 : (∑ i ∈ (PNs.getD r.1 ([], [])).1.toFinset, if hi : i < mb then
                h' ⟨base + r.1 * mb + i, (hri_lt r.1 r.2 i hi).2⟩ ⟨x, hx_n⟩ else 0) =
                (∑ i ∈ (PNs.getD r.1 ([], [])).1.toFinset,
                  if hidx : 2 * n + j * (B * m_n1) + r.1 * mb + i < m then
                    if hx : x < n then
                      h' ⟨2 * n + j * (B * m_n1) + r.1 * mb + i, hidx⟩ ⟨x, hx⟩
                    else 0 else 0) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have him := (hPN r.1 r.2).2.2.2.1 i (List.mem_toFinset.1 hi)
              have hidx : 2 * n + j * (B * m_n1) + r.1 * mb + i < m := by
                dsimp only [base] at hri_lt; exact (hri_lt r.1 r.2 i him).2
              rw [dif_pos him, dif_pos hidx, dif_pos hx_n]
            have hc2 : (∑ i ∈ (PNs.getD r.1 ([], [])).2.toFinset, if hi : i < mb then
                h' ⟨base + r.1 * mb + i, (hri_lt r.1 r.2 i hi).2⟩ ⟨x, hx_n⟩ else 0) =
                (∑ i ∈ (PNs.getD r.1 ([], [])).2.toFinset,
                  if hidx : 2 * n + j * (B * m_n1) + r.1 * mb + i < m then
                    if hx : x < n then
                      h' ⟨2 * n + j * (B * m_n1) + r.1 * mb + i, hidx⟩ ⟨x, hx⟩
                    else 0 else 0) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have him := (hPN r.1 r.2).2.2.2.2.1 i (List.mem_toFinset.1 hi)
              have hidx : 2 * n + j * (B * m_n1) + r.1 * mb + i < m := by
                dsimp only [base] at hri_lt; exact (hri_lt r.1 r.2 i him).2
              rw [dif_pos him, dif_pos hidx, dif_pos hx_n]
            rw [hc1, hc2]
            exact sub_eq_zero.1 hr0
          · rfl
        rw [Finset.sum_congr rfl fun r _ => hpn_eq r]
        have hst_x := hst2_pref x hxd
        have ht_x := hc_eqs.2 x (by omega)
        rw [dif_pos hx_n] at ht_x
        have hc_at_x : (∑ r : Fin B, ∑ i ∈ (PNs.getD r.1 ([], [])).2.toFinset, if hi : i < mb then
            h' ⟨base + r.1 * mb + i, (hri_lt r.1 r.2 i hi).2⟩ ⟨x, hx_n⟩ else 0) =
            (∑ r : Fin B, ∑ i ∈ (PNs.getD r.1 ([], [])).2.toFinset,
              if hidx : 2 * n + j * (B * m_n1) + r.1 * mb + i < m then
                h' ⟨2 * n + j * (B * m_n1) + r.1 * mb + i, hidx⟩
              else 0) ⟨x, hx_n⟩ := by
          simp only [Finset.sum_apply, dite_apply, Pi.zero_apply]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i hi => ?_
          have him := (hPN r.1 r.2).2.2.2.2.1 i (List.mem_toFinset.1 hi)
          have hidx : 2 * n + j * (B * m_n1) + r.1 * mb + i < m := by
            dsimp only [base] at hri_lt; exact (hri_lt r.1 r.2 i him).2
          rw [dif_pos him, dif_pos hidx]
        rw [hc_at_x, hst_x, ht_x]
        ring
      · let T_set : Finset (Fin B) := Finset.univ.filter (fun r : Fin B => T_a.any (· == r.1))
        have hsum_ite := sum_ite_sub T_set Finset.univ
          (fun r : Fin B => ∑ i ∈ (PNs.getD r.1 ([], [])).1.toFinset, if hi : i < mb then
            h' ⟨base + r.1 * mb + i, (hri_lt r.1 r.2 i hi).2⟩ ⟨x, hx_n⟩ else 0)
          (fun r : Fin B => ∑ i ∈ (PNs.getD r.1 ([], [])).2.toFinset, if hi : i < mb then
            h' ⟨base + r.1 * mb + i, (hri_lt r.1 r.2 i hi).2⟩ ⟨x, hx_n⟩ else 0)
        have hcongr_ite : (∑ r : Fin B,
            if T_a.any (· == r.1) then
              ∑ i ∈ (PNs.getD r.1 ([], [])).1.toFinset, if hi : i < mb then
                h' ⟨base + r.1 * mb + i, (hri_lt r.1 r.2 i hi).2⟩ ⟨x, hx_n⟩ else 0
            else
              ∑ i ∈ (PNs.getD r.1 ([], [])).2.toFinset, if hi : i < mb then
                h' ⟨base + r.1 * mb + i, (hri_lt r.1 r.2 i hi).2⟩ ⟨x, hx_n⟩ else 0) =
            ∑ r ∈ Finset.univ,
              if r ∈ T_set then
                ∑ i ∈ (PNs.getD r.1 ([], [])).1.toFinset, if hi : i < mb then
                  h' ⟨base + r.1 * mb + i, (hri_lt r.1 r.2 i hi).2⟩ ⟨x, hx_n⟩ else 0
              else
                ∑ i ∈ (PNs.getD r.1 ([], [])).2.toFinset, if hi : i < mb then
                  h' ⟨base + r.1 * mb + i, (hri_lt r.1 r.2 i hi).2⟩ ⟨x, hx_n⟩ else 0 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [T_set, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hcongr_ite, hsum_ite, Finset.univ_inter]
        have hT_eq_ad :
            (∑ r ∈ T_set,
              ((∑ i ∈ (PNs.getD r.1 ([], [])).1.toFinset, if hi : i < mb then
                  h' ⟨base + r.1 * mb + i, (hri_lt r.1 r.2 i hi).2⟩ ⟨x, hx_n⟩ else 0) -
                ∑ i ∈ (PNs.getD r.1 ([], [])).2.toFinset, if hi : i < mb then
                  h' ⟨base + r.1 * mb + i, (hri_lt r.1 r.2 i hi).2⟩ ⟨x, hx_n⟩ else 0)) =
            (a_d : ZMod q) := by
          have had_dp := hTa_spec.2.2
          rw [← had_dp]
          symm
          refine Finset.sum_bij (fun r hr => ⟨r, hTa_sub r (List.mem_toFinset.1 hr)⟩) ?_ ?_ ?_ ?_
          · intro r hr
            rw [List.mem_toFinset] at hr
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, List.any_eq_true.2 ⟨r, hr, beq_self_eq_true _⟩⟩
          · intro r₁ _ r₂ _ heq; exact congrArg Fin.val heq
          · intro r hr
            rw [Finset.mem_filter] at hr
            obtain ⟨y, hy, hyr⟩ := List.any_eq_true.1 hr.2
            rw [beq_iff_eq] at hyr
            exact ⟨y, List.mem_toFinset.2 hy, Fin.ext hyr⟩
          · intro r hr
            have hrB := hTa_sub r (List.mem_toFinset.1 hr)
            rw [dif_pos hrB]
            congr 1
            · refine Finset.sum_congr rfl fun i hi => ?_
              have him := (hPN r hrB).2.2.2.1 i (List.mem_toFinset.1 hi)
              have hidx : 2 * n + j * (B * m_n1) + r * mb + i < m := by
                dsimp only [base] at hri_lt; exact (hri_lt r hrB i him).2
              rw [dif_pos hidx, dif_pos hd'_lt, dif_pos him]
              dsimp only [base]; congr 1
              exact Fin.ext (by omega)
            · refine Finset.sum_congr rfl fun i hi => ?_
              have him := (hPN r hrB).2.2.2.2.1 i (List.mem_toFinset.1 hi)
              have hidx : 2 * n + j * (B * m_n1) + r * mb + i < m := by
                dsimp only [base] at hri_lt; exact (hri_lt r hrB i him).2
              rw [dif_pos hidx, dif_pos hd'_lt, dif_pos him]
              dsimp only [base]; congr 1
              exact Fin.ext (by omega)
        have hcd := hc_eqs.1
        rw [dif_pos hd'_lt] at hcd
        have hc_x_eq :
            (∑ r : Fin B, ∑ i ∈ (PNs.getD r.1 ([], [])).2.toFinset,
              if hidx : 2 * n + j * (B * m_n1) + r.1 * mb + i < m then
                h' ⟨2 * n + j * (B * m_n1) + r.1 * mb + i, hidx⟩
              else 0) ⟨d', hd'_lt⟩ =
            (∑ r : Fin B, ∑ i ∈ (PNs.getD r.1 ([], [])).2.toFinset,
              if hidx : 2 * n + j * (B * m_n1) + r.1 * mb + i < m then
                h' ⟨2 * n + j * (B * m_n1) + r.1 * mb + i, hidx⟩
              else 0) ⟨x, hx_n⟩ :=
          congrArg _ (Fin.ext hd'_eq)
        rw [hc_x_eq] at hcd
        have hc_at_d' : (∑ r : Fin B, ∑ i ∈ (PNs.getD r.1 ([], [])).2.toFinset, if hi : i < mb then
            h' ⟨base + r.1 * mb + i, (hri_lt r.1 r.2 i hi).2⟩ ⟨x, hx_n⟩ else 0) =
            (∑ r : Fin B, ∑ i ∈ (PNs.getD r.1 ([], [])).2.toFinset,
              if hidx : 2 * n + j * (B * m_n1) + r.1 * mb + i < m then
                h' ⟨2 * n + j * (B * m_n1) + r.1 * mb + i, hidx⟩
              else 0) ⟨x, hx_n⟩ := by
          simp only [Finset.sum_apply, dite_apply, Pi.zero_apply]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i hi => ?_
          have him := (hPN r.1 r.2).2.2.2.2.1 i (List.mem_toFinset.1 hi)
          have hidx : 2 * n + j * (B * m_n1) + r.1 * mb + i < m := by
            dsimp only [base] at hri_lt; exact (hri_lt r.1 r.2 i him).2
          rw [dif_pos him, dif_pos hidx]
        rw [hd'_eq] at ha_cast hcd
        rw [hT_eq_ad, hc_at_d', ha_cast, hcd]
        ring
    have hnext_lt_m : ∀ idx ∈ next.1, idx < m := by
      intro idx hidx
      rcases List.mem_append.1 hidx with h | h
      · exact hst_lt idx h
      · exact (hRa_lt_m idx h).2
    have hnext_int : ∀ idx ∈ next.1, idx = pos0 ∨
        ∃ j' < 4 * n + 2, j ≤ j' ∧ 2 * n + j' * (B * m_n1) ≤ idx ∧ idx < 2 * n + (j' + 1) * (B * m_n1) := by
      intro idx hidx
      rcases List.mem_append.1 hidx with h | h
      · rcases hst_int idx h with rfl | ⟨j', hj'T, hkj', hlo', hhi'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨j', hj'T, by omega, hlo', hhi'⟩
      · have hsl := hRa_slice idx h
        exact Or.inr ⟨j, hjT, le_rfl, hsl.1, hsl.2⟩
    have hok_next : okBwd ((List.range m).length + 1) q next = true := by
      unfold okBwd
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_range, and_assoc]
      have hlen_le_m : next.1.length ≤ m := by
        have hsub : next.1.toFinset ⊆ Finset.range m := fun idx hidx =>
          Finset.mem_range.2 (hnext_lt_m idx (List.mem_toFinset.1 hidx))
        have hc := Finset.card_le_card hsub
        rwa [List.toFinset_card_of_nodup hnd_append, Finset.card_range] at hc
      exact ⟨hlen_le_m.trans (Nat.le_succ m), fun idx hidx => (hnext_lt_m idx hidx).le.trans (Nat.le_succ m),
        hnext_len.le.trans (hn_le.trans (Nat.le_succ m)), fun a ha => (hnext_lt a ha).le⟩
    have hstep_eq : bwdStep (List.range m) q n B m_n1 V' st rec = next := by
      unfold bwdStep
      dsimp only
      rw [hbRange, hnRange]
      exact if_pos hok_next
    simp only [List.foldl_cons, hstep_eq]
    exact ih t_prev (d_cur + 1) j next hrest
      ⟨hnd_append, List.mem_append_left _ hpos0_mem, hnext_lt_m, hnext_int,
        hnext_len, hnext_lt, hnext_sum, hnext_pref⟩

theorem alg_q5_of_ok {q n m : ℕ} [Fact q.Prime] (hq : 5 ≤ q) (hn : 1 ≤ n)
    (hm : q ^ (q ^ 2) * n ^ (1 + (q + 3) / 4) ≤ m) (h : Fin m → Fin n → ZMod q) :
    let B := 2 * q.size + 2
    let T := 4 * n + 2
    let m_n1 := T10Prob.mBlk q (n - 1)
    (htop : Submodule.span (ZMod q) (Set.range (fun i : Fin (2 * n) => h ⟨i.1, by
      have htb := (T10Prob.threshold_bounds_q5 q n hq hn).trans hm
      omega⟩)) = ⊤) →
    (E_equiv : (Fin n → ZMod q) ≃ₗ[ZMod q] (Fin n → ZMod q)) →
    (hE_eq : ∀ v, E_equiv v = basEquiv (q := q) (n := n) (m := 2 * n) (L := m) (by omega)
      (by have htb := (T10Prob.threshold_bounds_q5 q n hq hn).trans hm; omega)
      (fun i : Fin (2 * n) => h ⟨i.1, by
        have htb := (T10Prob.threshold_bounds_q5 q n hq hn).trans hm; omega⟩) htop v) →
    let h' : Fin m → Fin n → ZMod q := fun i => E_equiv.symm (h i)
    let xs : Fin T → Fin (B * m_n1) → Fin n → ZMod q := fun j k =>
      h' ⟨2 * n + j.1 * (B * m_n1) + k.1, by
        have htb := (T10Prob.threshold_bounds_q5 q n hq hn).trans hm
        have h1 : (j.1 + 1) * (B * m_n1) ≤ T * (B * m_n1) := Nat.mul_le_mul_right _ j.2
        rw [Nat.succ_mul] at h1
        dsimp only [T, B, m_n1] at *; rw [mul_assoc] at htb; omega⟩
    (hrem0 : T10Prob.remAfter (fun _ => sliceOK q m n B) n xs T = 0) →
    IsZeroSubsetSumQ h (alg q n m h) := by
  have _ : NeZero q := ⟨by omega⟩
  have hq0 : q ≠ 0 := by omega
  have hqpos : 0 < q := by omega
  intro B T m_n1 htop E_equiv hE_eq h' xs hrem0
  have htb : 2 * n + 1 + T * (B * m_n1) ≤ m := by
    dsimp only [T, B, m_n1]
    rw [← mul_assoc]
    exact (T10Prob.threshold_bounds_q5 q n hq hn).trans hm
  have hm_n1_pos : 1 ≤ m_n1 := T10Prob.mBlk_pos q (n - 1) hq
  have hB_pos : 1 ≤ B := by dsimp only [B]; omega
  have hqm : q ≤ m := by
    have hpow1 : 1 ≤ n ^ (1 + (q + 3) / 4) := Nat.one_le_pow _ _ hn
    have hpowq : q ≤ q ^ (q ^ 2) := Nat.le_self_pow (by nlinarith) q
    calc q ≤ q ^ (q ^ 2) * 1 := by simpa using hpowq
      _ ≤ q ^ (q ^ 2) * n ^ (1 + (q + 3) / 4) := Nat.mul_le_mul_left _ hpow1
      _ ≤ m := hm
  have hB_le : B ≤ m := by
    have h1 : 1 ≤ T * m_n1 := Nat.mul_pos (by dsimp only [T]; omega) hm_n1_pos
    calc B ≤ T * (B * m_n1) := by
          calc B = 1 * B * 1 := by ring
            _ ≤ T * B * m_n1 := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by dsimp only [T]; omega)) hm_n1_pos
            _ = T * (B * m_n1) := by ring
      _ ≤ m := by omega
  have h2n_m : 2 * n ≤ m := by omega
  have hT_m : T ≤ m := by
    have h1 : 1 ≤ B * m_n1 := Nat.mul_pos hB_pos hm_n1_pos
    have h2 : T ≤ T * (B * m_n1) := Nat.le_mul_of_pos_right _ h1
    omega
  have hn_m : n ≤ m := by omega
  have hpos0_lt : 2 * n + T * (B * m_n1) < m := by omega
  set H := matOf h
  let H_pref : Fin (2 * n) → Fin n → ZMod q := fun i => h ⟨i.1, by omega⟩
  have hH_take : H.take (2 * n) = matOf H_pref := by
    apply List.ext_getElem (by simp [H, matOf, h2n_m])
    intro i hi1 hi2
    have hi : i < 2 * n := by simpa [matOf] using hi2
    simp only [H, matOf, H_pref, List.getElem_take, List.getElem_map, List.getElem_finRange]
    rfl
  have hbas_eq : extractBasisP (List.range m) (List.range q) (List.range n) q n (H.take (2 * n)) =
      extractBasis (List.range m) (List.range q) (List.range n) q n (matOf H_pref) := by
    rw [hH_take]
    exact extractBasisP_eq (by omega) h2n_m (matOf H_pref) (matOf_length H_pref)
      (matOf_spec hqpos H_pref)
  have hbas_ok : (extractBasis (List.range m) (List.range q) (List.range n) q n (matOf H_pref)).2.length = n :=
    (extractBasis_ok (q := q) (n := n) (m := 2 * n) (L := m) (by omega) h2n_m H_pref).2 htop
  set basRes := extractBasisP (List.range m) (List.range q) (List.range n) q n (H.take (2 * n))
  have hbas_len : basRes.2.length = n := by rw [hbas_eq, hbas_ok]
  set V' := (H.drop (2 * n)).map (applyInvBasis (List.range n) q basRes.1)
  have hV'_len : V'.length = m - 2 * n := by simp [V', H, matOf_length]
  have hV'_spec : ∀ idx (h2n : 2 * n ≤ idx) (hm' : idx < m),
      (V'.getD (idx - 2 * n) []).length = n ∧
      (∀ a ∈ V'.getD (idx - 2 * n) [], a < q) ∧
      toFinV n (V'.getD (idx - 2 * n) []) = h' ⟨idx, hm'⟩ := by
    intro idx h2n hm'
    rw [List.getD_eq_getElem V' [] (by rw [hV'_len]; omega)]
    simp only [V', List.getElem_map, List.getElem_drop]
    have hidx_sum : 2 * n + (idx - 2 * n) = idx := by omega
    rw [← List.getD_eq_getElem H [] (by rw [matOf_length]; omega)]
    simp only [hidx_sum, H, matOf_getD h idx hm']
    have hbas1 : basRes.1 = (extractBasis (List.range m) (List.range q) (List.range n) q n (matOf H_pref)).1 := by
      rw [hbas_eq]
    unfold matOf at hbas1
    rw [hbas1]
    have hinv := applyInvBasis_equiv (q := q) (n := n) (m := 2 * n) (L := m)
      (by omega) h2n_m H_pref htop ((List.finRange n).map (fun j => (h ⟨idx, hm'⟩ j).val)) (by simp)
    refine ⟨hinv.1, hinv.2.1, ?_⟩
    rw [hinv.2.2]
    have htoFin : toFinV n ((List.finRange n).map (fun j => (h ⟨idx, hm'⟩ j).val)) = h ⟨idx, hm'⟩ := by
      funext j
      unfold toFinV
      rw [List.getD_eq_getElem _ 0 (by simp [j.2]), List.getElem_map,
        List.getElem_finRange, ZMod.natCast_zmod_val]
      exact congrArg (h ⟨idx, hm'⟩) (Fin.ext rfl)
    rw [htoFin]
    have heqv_symm : basEquiv (q := q) (n := n) (m := 2 * n) (L := m) (by omega) h2n_m H_pref htop
        (E_equiv.symm (h ⟨idx, hm'⟩)) = h ⟨idx, hm'⟩ := by
      rw [← hE_eq]; exact E_equiv.apply_symm_apply _
    exact (basEquiv (q := q) (n := n) (m := 2 * n) (L := m) (by omega) h2n_m H_pref htop).injective
      (by rw [LinearEquiv.apply_symm_apply, heqv_symm])
  have hfwd := foldl_fwdStep_preserves hq hn hqm hB_le (by
    dsimp only [T, B, m_n1] at htb; rwa [← mul_assoc] at htb) h' V' hV'_len hV'_spec T le_rfl
  set initFwd : FwdState := ((List.range n).length, vzero (List.range n), [])
  have hinitFwd_eq : initFwd = (n, vzero (List.range n), []) := by simp [initFwd]
  set finalFwd := ((List.range m).take T).foldl
    (fwdStep (List.range m) (List.range q) (List.range n) q B m_n1 V') initFwd
  have hfinalFwd_eq : finalFwd = (List.range T).foldl
      (fwdStep (List.range m) (List.range q) (List.range n) q B m_n1 V')
      (n, vzero (List.range n), []) := by
    dsimp only [finalFwd]
    rw [List.take_range, min_eq_left hT_m, hinitFwd_eq]
  rw [← hfinalFwd_eq] at hfwd
  rcases hfwd with ⟨_, hrem_eq, hft_len, _, _, hf_chain⟩
  have hf0 : finalFwd.1 = 0 := by rw [hrem_eq]; exact hrem0
  set pos0 := 2 * n + T * (B * m_n1)
  have hbwd_init : BwdInv q n m B m_n1 pos0 h' finalFwd.1 finalFwd.2.1 T
      ([pos0], V'.getD (pos0 - 2 * n) []) := by
    have hsp := hV'_spec pos0 (by omega) hpos0_lt
    refine ⟨List.nodup_singleton _, List.mem_singleton.2 rfl, fun idx hidx => by
      simp only [List.mem_singleton] at hidx; subst hidx; exact hpos0_lt,
      fun idx hidx => by simp only [List.mem_singleton] at hidx; exact Or.inl hidx,
      hsp.1, hsp.2.1, ?_, fun x hx => by omega⟩
    rw [hsp.2.2]
    simp [hpos0_lt]
  have hbwd := foldl_bwdStep_preserves hq hn hqm hB_le (by
    dsimp only [T, B, m_n1] at htb; rwa [← mul_assoc] at htb) h' V' hV'_len hV'_spec
    finalFwd.2.2 finalFwd.2.1 finalFwd.1 T ([pos0], V'.getD (pos0 - 2 * n) []) hf_chain hbwd_init
  rcases hbwd with ⟨t_end, d_end, k_end, hchain_end, hbwd_end⟩
  rcases hchain_end with ⟨hd_end, ht_end_len, ht_end_zero⟩
  rcases hbwd_end with ⟨hsel_nd, hpos0_in, hsel_lt, _, hsum_len, hsum_lt, hsum_eq, hsum_pref⟩
  set sel := runQ5 (List.range m) (List.range q) (List.range n) q n B T m_n1 pos0 H
  have hsel_eq : sel = (finalFwd.2.2.foldl (bwdStep (List.range m) q n B m_n1 V')
      ([pos0], V'.getD (pos0 - 2 * n) [])).1 := by
    dsimp only [sel]
    unfold runQ5
    dsimp only
    rw [hfinalFwd_eq]
    simp only [List.take_range, min_eq_left hT_m, List.length_range]
    split_ifs with hcond1 hcond2
    · have h1 : (!(basRes.2.length == n)) = true := hcond1
      simp [hbas_len] at h1
    · have h2 : (!(finalFwd.1 == 0)) = true := by rw [hfinalFwd_eq]; exact hcond2
      simp [hf0] at h2
    · rfl
  rw [← hsel_eq] at hsel_nd hpos0_in hsel_lt hsum_eq
  have halg_eq : alg q n m h = Finset.univ.filter (fun i : Fin m => sel.any (· == i.1)) := by
    have hq3 : q ≠ 3 := by omega
    have hn0 : n ≠ 0 := by omega
    simp only [alg, hn0, ↓reduceIte, hq3, hq]
    have hpos_le : 2 * n + T * (B * m_n1) + 1 ≤ m := by omega
    dsimp only [B, T, m_n1, pos0] at hpos_le ⊢
    rw [if_pos hpos_le]
  rw [halg_eq]
  refine ⟨⟨⟨pos0, hpos0_lt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
    List.any_eq_true.2 ⟨pos0, hpos0_in, beq_self_eq_true _⟩⟩⟩, ?_⟩
  have hsum_h'_zero : ∑ i ∈ Finset.univ.filter (fun i : Fin m => sel.any (· == i.1)), h' i = 0 := by
    funext x
    have hx_pref := hsum_pref x.1 (by omega)
    rw [ht_end_zero x.1 x.2, Nat.cast_zero] at hx_pref
    have hsum_x : (∑ idx ∈ sel.toFinset, if hidx : idx < m then h' ⟨idx, hidx⟩ else 0) x = 0 := by
      rw [← hsum_eq]
      exact hx_pref
    simp only [Finset.sum_apply, Pi.zero_apply] at hsum_x ⊢
    rw [← hsum_x]
    refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi
      obtain ⟨y, hy, hyi⟩ := List.any_eq_true.1 hi.2
      rw [beq_iff_eq] at hyi
      rw [List.mem_toFinset, ← hyi]
      exact hy
    · intro i₁ _ i₂ _ heq; exact Fin.ext heq
    · intro idx hidx
      rw [List.mem_toFinset] at hidx
      refine ⟨⟨idx, hsel_lt idx hidx⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        List.any_eq_true.2 ⟨idx, hidx, beq_self_eq_true _⟩⟩, rfl⟩
    · intro i _
      rw [dif_pos i.2]
  have hE_apply := congrArg E_equiv hsum_h'_zero
  rw [map_sum, map_zero] at hE_apply
  have hE_term : ∀ i : Fin m, E_equiv (h' i) = h i := fun i => E_equiv.apply_symm_apply (h i)
  rwa [Finset.sum_congr rfl (fun i _ => hE_term i)] at hE_apply

end AlgoAndDeterministic

section ProbabilityBridge

open F3SubsetSum F3SubsetSum.Supplement
open Classical

private def splitSliceGen (q n B d' mb m_n1 : ℕ)
    (hd'_lt : d' < n) (hmb_le : mb ≤ m_n1) (_hB_pos : 0 < B) (hmb_pos : 0 < mb) :
    (Fin (B * m_n1) → Fin n → ZMod q) ≃
      (Fin B → Fin mb → (Fin d' → ZMod q) × ZMod q) ×
      ((Fin B → Fin mb → {j : Fin n // d' + 1 ≤ j.1} → ZMod q) ×
       ({k : Fin (B * m_n1) // B * mb ≤ k.1} → Fin n → ZMod q)) where
  toFun s :=
    (fun r i =>
      (fun j => s ⟨r.1 * mb + i.1, by
        calc r.1 * mb + i.1 < r.1 * mb + mb := Nat.add_lt_add_left i.2 _
          _ = (r.1 + 1) * mb := by ring
          _ ≤ B * mb := Nat.mul_le_mul_right _ r.2
          _ ≤ B * m_n1 := Nat.mul_le_mul_left _ hmb_le⟩ ⟨j.1, j.2.trans hd'_lt⟩,
       s ⟨r.1 * mb + i.1, by
        calc r.1 * mb + i.1 < r.1 * mb + mb := Nat.add_lt_add_left i.2 _
          _ = (r.1 + 1) * mb := by ring
          _ ≤ B * mb := Nat.mul_le_mul_right _ r.2
          _ ≤ B * m_n1 := Nat.mul_le_mul_left _ hmb_le⟩ ⟨d', hd'_lt⟩),
     (fun r i j => s ⟨r.1 * mb + i.1, by
        calc r.1 * mb + i.1 < r.1 * mb + mb := Nat.add_lt_add_left i.2 _
          _ = (r.1 + 1) * mb := by ring
          _ ≤ B * mb := Nat.mul_le_mul_right _ r.2
          _ ≤ B * m_n1 := Nat.mul_le_mul_left _ hmb_le⟩ j.1,
      fun k j => s k.1 j))
  invFun p k j :=
    if hk : k.1 < B * mb then
      let r : Fin B := ⟨k.1 / mb, Nat.div_lt_of_lt_mul (by rw [mul_comm B mb] at hk; exact hk)⟩
      let i : Fin mb := ⟨k.1 % mb, Nat.mod_lt _ hmb_pos⟩
      if hj1 : j.1 < d' then (p.1 r i).1 ⟨j.1, hj1⟩
      else if hj2 : j.1 = d' then (p.1 r i).2
      else p.2.1 r i ⟨j, by omega⟩
    else p.2.2 ⟨k, by omega⟩ j
  left_inv s := by
    funext k j
    dsimp only
    by_cases hk : k.1 < B * mb
    · rw [dif_pos hk]
      have hdiv_mod : (k.1 / mb) * mb + k.1 % mb = k.1 := by
        rw [mul_comm]; exact Nat.div_add_mod k.1 mb
      by_cases hj1 : j.1 < d'
      · rw [dif_pos hj1]; congr 1; exact Fin.ext (by simp [hdiv_mod])
      · rw [dif_neg hj1]
        by_cases hj2 : j.1 = d'
        · rw [dif_pos hj2]; congr 1 <;> exact Fin.ext (by simp [hdiv_mod, hj2])
        · rw [dif_neg hj2]; congr 1; exact Fin.ext (by simp [hdiv_mod])
    · rw [dif_neg hk]
  right_inv p := by
    rcases p with ⟨X, rest1, rest2⟩
    apply Prod.ext
    · funext r i
      have hri_lt : r.1 * mb + i.1 < B * mb := by
        calc r.1 * mb + i.1 < r.1 * mb + mb := Nat.add_lt_add_left i.2 _
          _ = (r.1 + 1) * mb := by ring
          _ ≤ B * mb := Nat.mul_le_mul_right _ r.2
      have hdiv : (r.1 * mb + i.1) / mb = r.1 := by
        rw [mul_comm, Nat.mul_add_div hmb_pos, Nat.div_eq_of_lt i.2, add_zero]
      have hmod : (r.1 * mb + i.1) % mb = i.1 := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
      have hr_eq : ∀ h, (⟨(r.1 * mb + i.1) / mb, h⟩ : Fin B) = r := fun _ => Fin.ext hdiv
      have hi_eq : ∀ h, (⟨(r.1 * mb + i.1) % mb, h⟩ : Fin mb) = i := fun _ => Fin.ext hmod
      apply Prod.ext
      · funext j
        dsimp only
        rw [dif_pos hri_lt, dif_pos j.2, hr_eq, hi_eq]
      · dsimp only
        rw [dif_pos hri_lt, dif_neg (Nat.lt_irrefl d'), dif_pos rfl, hr_eq, hi_eq]
    · apply Prod.ext
      · funext r i j
        have hri_lt : r.1 * mb + i.1 < B * mb := by
          calc r.1 * mb + i.1 < r.1 * mb + mb := Nat.add_lt_add_left i.2 _
            _ = (r.1 + 1) * mb := by ring
            _ ≤ B * mb := Nat.mul_le_mul_right _ r.2
        have hdiv : (r.1 * mb + i.1) / mb = r.1 := by
          rw [mul_comm, Nat.mul_add_div hmb_pos, Nat.div_eq_of_lt i.2, add_zero]
        have hmod : (r.1 * mb + i.1) % mb = i.1 := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
        have hr_eq : ∀ h, (⟨(r.1 * mb + i.1) / mb, h⟩ : Fin B) = r := fun _ => Fin.ext hdiv
        have hi_eq : ∀ h, (⟨(r.1 * mb + i.1) % mb, h⟩ : Fin mb) = i := fun _ => Fin.ext hmod
        have hj1 : ¬ j.1.1 < d' := by omega
        have hj2 : j.1.1 ≠ d' := by omega
        dsimp only
        rw [dif_pos hri_lt, dif_neg hj1, dif_neg hj2, hr_eq, hi_eq]
      · funext k j
        have hk_not : ¬ k.1.1 < B * mb := by have := k.2; omega
        dsimp only
        rw [dif_neg hk_not]

private theorem sliceOK_card_eq_gen (q n B d' mb m_n1 : ℕ) [Fact q.Prime]
    (hd'_lt : d' < n) (hmb_le : mb ≤ m_n1) (hB_pos : 0 < B) (hmb_pos : 0 < mb)
    (α_fn : (Fin mb → Fin d' → ZMod q) → Fin mb → ZMod q) :
    ((Finset.univ.filter fun s : Fin (B * m_n1) → Fin n → ZMod q =>
        ¬ ∀ a : ZMod q, ∃ T : Finset (Fin B),
          (∑ r ∈ T, ∑ i : Fin mb,
            α_fn (fun idx j => s ⟨r.1 * mb + idx.1, by
                calc r.1 * mb + idx.1 < r.1 * mb + mb := Nat.add_lt_add_left idx.2 _
                  _ = (r.1 + 1) * mb := by ring
                  _ ≤ B * mb := Nat.mul_le_mul_right _ r.2
                  _ ≤ B * m_n1 := Nat.mul_le_mul_left _ hmb_le⟩
              ⟨j.1, j.2.trans hd'_lt⟩) i *
            s ⟨r.1 * mb + i.1, by
                calc r.1 * mb + i.1 < r.1 * mb + mb := Nat.add_lt_add_left i.2 _
                  _ = (r.1 + 1) * mb := by ring
                  _ ≤ B * mb := Nat.mul_le_mul_right _ r.2
                  _ ≤ B * m_n1 := Nat.mul_le_mul_left _ hmb_le⟩ ⟨d', hd'_lt⟩) = a).card : ℝ) /
      (Fintype.card (Fin (B * m_n1) → Fin n → ZMod q) : ℝ) =
    ((Finset.univ.filter fun X : Fin B → Fin mb → (Fin d' → ZMod q) × ZMod q =>
        ¬ ∀ a : ZMod q, ∃ T : Finset (Fin B),
          (∑ j ∈ T, ∑ i : Fin mb, α_fn (fun r => (X j r).1) i * (X j i).2) = a).card : ℝ) /
      ((q : ℝ) ^ (d' + 1)) ^ (B * mb) := by
  have : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
  let e := splitSliceGen q n B d' mb m_n1 hd'_lt hmb_le hB_pos hmb_pos
  let X_type := Fin B → Fin mb → (Fin d' → ZMod q) × ZMod q
  let Rest := (Fin B → Fin mb → {j : Fin n // d' + 1 ≤ j.1} → ZMod q) ×
    ({k : Fin (B * m_n1) // B * mb ≤ k.1} → Fin n → ZMod q)
  let BadX : Finset X_type := Finset.univ.filter fun X =>
    ¬ ∀ a : ZMod q, ∃ T : Finset (Fin B),
      (∑ j ∈ T, ∑ i : Fin mb, α_fn (fun r => (X j r).1) i * (X j i).2) = a
  have he_pred : ∀ s : Fin (B * m_n1) → Fin n → ZMod q,
      (¬ ∀ a : ZMod q, ∃ T : Finset (Fin B),
        (∑ r ∈ T, ∑ i : Fin mb,
          α_fn (fun idx j => s ⟨r.1 * mb + idx.1, by
              calc r.1 * mb + idx.1 < r.1 * mb + mb := Nat.add_lt_add_left idx.2 _
                _ = (r.1 + 1) * mb := by ring
                _ ≤ B * mb := Nat.mul_le_mul_right _ r.2
                _ ≤ B * m_n1 := Nat.mul_le_mul_left _ hmb_le⟩
            ⟨j.1, j.2.trans hd'_lt⟩) i *
          s ⟨r.1 * mb + i.1, by
              calc r.1 * mb + i.1 < r.1 * mb + mb := Nat.add_lt_add_left i.2 _
                _ = (r.1 + 1) * mb := by ring
                _ ≤ B * mb := Nat.mul_le_mul_right _ r.2
                _ ≤ B * m_n1 := Nat.mul_le_mul_left _ hmb_le⟩ ⟨d', hd'_lt⟩) = a) ↔
      (e s).1 ∈ BadX := by
    intro s
    dsimp only [BadX, e, splitSliceGen]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hcard1 :
      (Finset.univ.filter fun s : Fin (B * m_n1) → Fin n → ZMod q =>
        ¬ ∀ a : ZMod q, ∃ T : Finset (Fin B),
          (∑ r ∈ T, ∑ i : Fin mb,
            α_fn (fun idx j => s ⟨r.1 * mb + idx.1, by
                calc r.1 * mb + idx.1 < r.1 * mb + mb := Nat.add_lt_add_left idx.2 _
                  _ = (r.1 + 1) * mb := by ring
                  _ ≤ B * mb := Nat.mul_le_mul_right _ r.2
                  _ ≤ B * m_n1 := Nat.mul_le_mul_left _ hmb_le⟩
              ⟨j.1, j.2.trans hd'_lt⟩) i *
            s ⟨r.1 * mb + i.1, by
                calc r.1 * mb + i.1 < r.1 * mb + mb := Nat.add_lt_add_left i.2 _
                  _ = (r.1 + 1) * mb := by ring
                  _ ≤ B * mb := Nat.mul_le_mul_right _ r.2
                  _ ≤ B * m_n1 := Nat.mul_le_mul_left _ hmb_le⟩ ⟨d', hd'_lt⟩) = a).card =
      (Finset.univ.filter fun p : X_type × Rest => p.1 ∈ BadX).card :=
    Finset.card_equiv e (fun s => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact he_pred s)
  have hprod : (Finset.univ.filter fun p : X_type × Rest => p.1 ∈ BadX) =
      BadX ×ˢ (Finset.univ : Finset Rest) := by
    ext p; simp
  have hcard_num : (Finset.univ.filter fun p : X_type × Rest => p.1 ∈ BadX).card =
      BadX.card * Fintype.card Rest := by
    rw [hprod, Finset.card_product, Finset.card_univ]
  have hcard_den : Fintype.card (Fin (B * m_n1) → Fin n → ZMod q) =
      Fintype.card X_type * Fintype.card Rest := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hcard_X : Fintype.card X_type = (q ^ (d' + 1)) ^ (B * mb) := by
    dsimp only [X_type]
    simp only [Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    rw [← pow_mul (q ^ d' * q) mb B, mul_comm mb B, ← pow_succ q d']
  have hne_Rest : Nonempty Rest := ⟨⟨fun _ _ _ => 0, fun _ _ => 0⟩⟩
  have hpos_Rest : (0 : ℝ) < (Fintype.card Rest : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [hcard1, hcard_num, hcard_den, hcard_X]
  push_cast
  exact mul_div_mul_right _ _ hpos_Rest.ne'

private theorem sliceOK_fail_le_quarter {q n m : ℕ} [Fact q.Prime] (hq : 5 ≤ q) (hn : 1 ≤ n)
    (hm : q ^ (q ^ 2) * n ^ (1 + (q + 3) / 4) ≤ m) :
    let B := 2 * q.size + 2
    Fin (4 * n + 2) → ∀ (d : ℕ), 1 ≤ d → d ≤ n →
      ((Finset.univ.filter fun s : Fin (B * T10Prob.mBlk q (n - 1)) → Fin n → ZMod q =>
          ¬ sliceOK q m n B d s).card : ℝ) /
        (Fintype.card (Fin (B * T10Prob.mBlk q (n - 1)) → Fin n → ZMod q) : ℝ) ≤ 1 / 4 := by
  intro B _j d hd1 hdn
  set d' := d - 1
  set mb := T10Prob.mBlk q d'
  set m_n1 := T10Prob.mBlk q (n - 1)
  have hd'_lt : d' < n := by omega
  have hmb_le : mb ≤ m_n1 := T10Prob.mBlk_mono (by omega)
  have hB_pos : 0 < B := by dsimp only [B]; omega
  have hmb_pos : 0 < mb := T10Prob.mBlk_pos q d' hq
  have hqm : q ≤ m := by
    have hpow1 : 1 ≤ n ^ (1 + (q + 3) / 4) := Nat.one_le_pow _ _ hn
    have hpowq : q ≤ q ^ (q ^ 2) := Nat.le_self_pow (by nlinarith) q
    calc q ≤ q ^ (q ^ 2) * 1 := by simpa using hpowq
      _ ≤ q ^ (q ^ 2) * n ^ (1 + (q + 3) / 4) := Nat.mul_le_mul_left _ hpow1
      _ ≤ m := hm
  have hmb_m : mb ≤ m := by
    have htb := (T10Prob.threshold_bounds_q5 q n hq hn).trans hm
    change 2 * n + 1 + (4 * n + 2) * (2 * q.size + 2) * m_n1 ≤ m at htb
    have h1 : 1 ≤ (4 * n + 2) * (2 * q.size + 2) := Nat.mul_pos (by omega) hB_pos
    have h2 : m_n1 ≤ (4 * n + 2) * (2 * q.size + 2) * m_n1 := Nat.le_mul_of_pos_left _ h1
    omega
  have heq_filter :
      (Finset.univ.filter fun s : Fin (B * m_n1) → Fin n → ZMod q => ¬ sliceOK q m n B d s) =
      Finset.univ.filter fun s : Fin (B * m_n1) → Fin n → ZMod q =>
        ¬ ∀ a : ZMod q, ∃ T : Finset (Fin B),
          (∑ r ∈ T, ∑ i : Fin mb,
            alphaOfW q m d' (fun idx j => s ⟨r.1 * mb + idx.1, by
                calc r.1 * mb + idx.1 < r.1 * mb + mb := Nat.add_lt_add_left idx.2 _
                  _ = (r.1 + 1) * mb := by ring
                  _ ≤ B * mb := Nat.mul_le_mul_right _ r.2
                  _ ≤ B * m_n1 := Nat.mul_le_mul_left _ hmb_le⟩
              ⟨j.1, j.2.trans hd'_lt⟩) i *
            s ⟨r.1 * mb + i.1, by
                calc r.1 * mb + i.1 < r.1 * mb + mb := Nat.add_lt_add_left i.2 _
                  _ = (r.1 + 1) * mb := by ring
                  _ ≤ B * mb := Nat.mul_le_mul_right _ r.2
                  _ ≤ B * m_n1 := Nat.mul_le_mul_left _ hmb_le⟩ ⟨d', hd'_lt⟩) = a := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hiff : sliceOK q m n B d s ↔ ∀ a : ZMod q, ∃ T : Finset (Fin B),
        (∑ r ∈ T, ∑ i : Fin mb,
          alphaOfW q m d' (fun idx j => s ⟨r.1 * mb + idx.1, by
              calc r.1 * mb + idx.1 < r.1 * mb + mb := Nat.add_lt_add_left idx.2 _
                _ = (r.1 + 1) * mb := by ring
                _ ≤ B * mb := Nat.mul_le_mul_right _ r.2
                _ ≤ B * m_n1 := Nat.mul_le_mul_left _ hmb_le⟩ ⟨j.1, j.2.trans hd'_lt⟩) i *
          s ⟨r.1 * mb + i.1, by
              calc r.1 * mb + i.1 < r.1 * mb + mb := Nat.add_lt_add_left i.2 _
                _ = (r.1 + 1) * mb := by ring
                _ ≤ B * mb := Nat.mul_le_mul_right _ r.2
                _ ≤ B * m_n1 := Nat.mul_le_mul_left _ hmb_le⟩ ⟨d', hd'_lt⟩) = a := by
      constructor
      · intro h; exact h hd1 hdn
      · intro h _ _; exact h
    exact not_congr hiff
  rw [heq_filter, sliceOK_card_eq_gen q n B d' mb m_n1 hd'_lt hmb_le hB_pos hmb_pos (alphaOfW q m d')]
  exact T10Prob.prop53_fail_bound q hq d' mb (alphaOfW q m d') (alphaOfW_ne hq hqm hmb_m)

private def splitH (q n m B T m_n1 : ℕ) (hB_pos : 0 < B) (hm_pos : 0 < m_n1)
    (hm_lt : 2 * n + T * (B * m_n1) < m) :
    (Fin m → Fin n → ZMod q) ≃
      (Fin (2 * n) → Fin n → ZMod q) ×
      (Fin T → Fin (B * m_n1) → Fin n → ZMod q) ×
      ({i : Fin m // 2 * n + T * (B * m_n1) ≤ i.1} → Fin n → ZMod q) where
  toFun h :=
    (fun i => h ⟨i.1, by omega⟩,
     fun j k => h ⟨2 * n + j.1 * (B * m_n1) + k.1, by
        have h1 : (j.1 + 1) * (B * m_n1) ≤ T * (B * m_n1) := Nat.mul_le_mul_right _ j.2
        rw [Nat.succ_mul] at h1; omega⟩,
     fun r => h r.1)
  invFun p i j :=
    if h1 : i.1 < 2 * n then p.1 ⟨i.1, h1⟩ j
    else if h2 : i.1 < 2 * n + T * (B * m_n1) then
      let off := i.1 - 2 * n
      let S := B * m_n1
      have hoff_lt : off < T * S := by dsimp only [off, S]; omega
      p.2.1 ⟨off / S, Nat.div_lt_of_lt_mul (by rw [mul_comm S T]; exact hoff_lt)⟩
        ⟨off % S, Nat.mod_lt _ (Nat.mul_pos hB_pos hm_pos)⟩ j
    else p.2.2 ⟨i, by omega⟩ j
  left_inv h := by
    funext i j
    dsimp only
    by_cases h1 : i.1 < 2 * n
    · rw [dif_pos h1]
    · rw [dif_neg h1]
      by_cases h2 : i.1 < 2 * n + T * (B * m_n1)
      · rw [dif_pos h2]
        have hS : 0 < B * m_n1 := Nat.mul_pos hB_pos hm_pos
        have hdm : ((i.1 - 2 * n) / (B * m_n1)) * (B * m_n1) + (i.1 - 2 * n) % (B * m_n1) = i.1 - 2 * n := by
          rw [mul_comm]; exact Nat.div_add_mod _ _
        congr 1; exact Fin.ext (by dsimp only; rw [add_assoc, hdm]; omega)
      · rw [dif_neg h2]
  right_inv p := by
    rcases p with ⟨Hp, xs, rest⟩
    apply Prod.ext
    · funext i j
      dsimp only
      rw [dif_pos i.2]
    · apply Prod.ext
      · funext j k x
        have hS : 0 < B * m_n1 := Nat.mul_pos hB_pos hm_pos
        have hi_ge : ¬ (2 * n + j.1 * (B * m_n1) + k.1 < 2 * n) := by omega
        have hi_lt : 2 * n + j.1 * (B * m_n1) + k.1 < 2 * n + T * (B * m_n1) := by
          have h1 : (j.1 + 1) * (B * m_n1) ≤ T * (B * m_n1) := Nat.mul_le_mul_right _ j.2
          rw [Nat.succ_mul] at h1; omega
        have hoff : 2 * n + j.1 * (B * m_n1) + k.1 - 2 * n = k.1 + (B * m_n1) * j.1 := by
          rw [add_assoc, Nat.add_sub_cancel_left]; ring
        have hdiv : (2 * n + j.1 * (B * m_n1) + k.1 - 2 * n) / (B * m_n1) = j.1 := by
          rw [hoff, add_comm, Nat.mul_add_div hS, Nat.div_eq_of_lt k.2, add_zero]
        have hmod : (2 * n + j.1 * (B * m_n1) + k.1 - 2 * n) % (B * m_n1) = k.1 := by
          rw [hoff, add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.2]
        have hj_eq : ∀ h, (⟨(2 * n + j.1 * (B * m_n1) + k.1 - 2 * n) / (B * m_n1), h⟩ : Fin T) = j :=
          fun _ => Fin.ext hdiv
        have hk_eq : ∀ h, (⟨(2 * n + j.1 * (B * m_n1) + k.1 - 2 * n) % (B * m_n1), h⟩ : Fin (B * m_n1)) = k :=
          fun _ => Fin.ext hmod
        dsimp only
        rw [dif_neg hi_ge, dif_pos hi_lt, hj_eq, hk_eq]
      · funext r j
        have hr1 : ¬ r.1.1 < 2 * n := by have := r.2; omega
        have hr2 : ¬ r.1.1 < 2 * n + T * (B * m_n1) := by have := r.2; omega
        dsimp only
        rw [dif_neg hr1, dif_neg hr2]

private def coordEquiv (q n B T m m_n1 : ℕ) (E : (Fin n → ZMod q) ≃ₗ[ZMod q] (Fin n → ZMod q)) :
    ((Fin T → Fin (B * m_n1) → Fin n → ZMod q) × ({i : Fin m // 2 * n + T * (B * m_n1) ≤ i.1} → Fin n → ZMod q)) ≃
    ((Fin T → Fin (B * m_n1) → Fin n → ZMod q) × ({i : Fin m // 2 * n + T * (B * m_n1) ≤ i.1} → Fin n → ZMod q)) where
  toFun p := (fun j k => E (p.1 j k), fun r => E (p.2 r))
  invFun p := (fun j k => E.symm (p.1 j k), fun r => E.symm (p.2 r))
  left_inv p := by apply Prod.ext <;> funext _ <;> simp
  right_inv p := by apply Prod.ext <;> funext _ <;> simp

theorem alg_q3_avgSuccessProb {n m : ℕ} (hn : 1 ≤ n)
    (hm : 3 ^ (3 ^ 2) * n ^ (1 + (3 + 3) / 4) ≤ m) :
    1 - (2 : ℝ) ^ (-(n : ℝ)) ≤ avgSuccessProb (alg 3) n m := by
  unfold avgSuccessProb
  have hflt : (Finset.univ.filter fun h : Fin m → Fin n → ZMod 3 => IsZeroSubsetSumQ h (alg 3 n m h)) =
      Finset.univ := by
    ext h
    simp [alg_q3_correct hn hm h]
  have hcard : Fintype.card (Fin m → Fin n → ZMod 3) = 3 ^ (n * m) := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin,
      ← pow_mul]
  rw [hflt, Finset.card_univ, hcard]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [div_self (by positivity)]
  have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ)) := by positivity
  linarith

theorem alg_q5_avgSuccessProb {q n m : ℕ} [Fact q.Prime] (hq : 5 ≤ q) (hn : 1 ≤ n)
    (hm : q ^ (q ^ 2) * n ^ (1 + (q + 3) / 4) ≤ m) :
    1 - (2 : ℝ) ^ (-(n : ℝ)) ≤ avgSuccessProb (alg q) n m := by
  have _ : NeZero q := ⟨by omega⟩
  let B := 2 * q.size + 2
  let T := 4 * n + 2
  let m_n1 := T10Prob.mBlk q (n - 1)
  have hB_pos : 0 < B := by dsimp only [B]; omega
  have hm_pos : 0 < m_n1 := T10Prob.mBlk_pos q (n - 1) hq
  have htb : 2 * n + 1 + T * (B * m_n1) ≤ m := by
    dsimp only [T, B, m_n1]
    rw [← mul_assoc]
    exact (T10Prob.threshold_bounds_q5 q n hq hn).trans hm
  have hm_lt : 2 * n + T * (B * m_n1) < m := by omega
  let S_slice := Fin (B * m_n1) → Fin n → ZMod q
  let HPref := Fin (2 * n) → Fin n → ZMod q
  let RestH := {i : Fin m // 2 * n + T * (B * m_n1) ≤ i.1} → Fin n → ZMod q
  let eSplit := splitH q n m B T m_n1 hB_pos hm_pos hm_lt
  let BadAll : Finset (Fin m → Fin n → ZMod q) :=
    Finset.univ.filter fun h => ¬ IsZeroSubsetSumQ h (alg q n m h)
  let BadH : Finset HPref :=
    Finset.univ.filter fun H_p => Submodule.span (ZMod q) (Set.range H_p) ≠ ⊤
  let BadX : Finset (Fin T → S_slice) :=
    Finset.univ.filter fun xs => T10Prob.remAfter (fun _ => sliceOK q m n B) n xs T ≠ 0
  have hcomp :
      (Finset.univ.filter fun h : Fin m → Fin n → ZMod q => IsZeroSubsetSumQ h (alg q n m h)).card +
        BadAll.card = q ^ (n * m) := by
    have hcard : Fintype.card (Fin m → Fin n → ZMod q) = q ^ (n * m) := by
      rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin,
        ← pow_mul]
    simpa only [BadAll, hcard, Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m → Fin n → ZMod q)))
        (p := fun h => IsZeroSubsetSumQ h (alg q n m h))
  have hBadAll_sum :
      BadAll.card =
        ∑ H_p : HPref,
          (Finset.univ.filter fun yr : (Fin T → S_slice) × RestH =>
            ¬ IsZeroSubsetSumQ (eSplit.symm (H_p, yr)) (alg q n m (eSplit.symm (H_p, yr)))).card := by
    have h1 : BadAll.card =
        (Finset.univ.filter fun p : HPref × ((Fin T → S_slice) × RestH) =>
          ¬ IsZeroSubsetSumQ (eSplit.symm p) (alg q n m (eSplit.symm p))).card :=
      Finset.card_equiv eSplit (fun h => by simp [BadAll])
    rw [h1, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun H_p _ => ?_
    rw [Finset.card_filter]
  have hfiber_good : ∀ H_p : HPref, H_p ∉ BadH →
      (Finset.univ.filter fun yr : (Fin T → S_slice) × RestH =>
        ¬ IsZeroSubsetSumQ (eSplit.symm (H_p, yr)) (alg q n m (eSplit.symm (H_p, yr)))).card ≤
      BadX.card * Fintype.card RestH := by
    intro H_p hgood
    simp only [BadH, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not] at hgood
    let E_eq := basEquiv (q := q) (n := n) (m := 2 * n) (L := m) (by omega) (by omega) H_p hgood
    let eC := coordEquiv q n B T m m_n1 E_eq
    have hcard_eq :
        (Finset.univ.filter fun yr : (Fin T → S_slice) × RestH =>
          ¬ IsZeroSubsetSumQ (eSplit.symm (H_p, yr)) (alg q n m (eSplit.symm (H_p, yr)))).card =
        (Finset.univ.filter fun yr' : (Fin T → S_slice) × RestH =>
          ¬ IsZeroSubsetSumQ (eSplit.symm (H_p, eC yr')) (alg q n m (eSplit.symm (H_p, eC yr')))).card :=
      Finset.card_equiv eC.symm (fun yr => by simp)
    rw [hcard_eq]
    have hsub :
        (Finset.univ.filter fun yr' : (Fin T → S_slice) × RestH =>
          ¬ IsZeroSubsetSumQ (eSplit.symm (H_p, eC yr')) (alg q n m (eSplit.symm (H_p, eC yr')))) ⊆
        BadX ×ˢ (Finset.univ : Finset RestH) := by
      intro yr' hyr'
      rw [Finset.mem_filter] at hyr'
      rw [Finset.mem_product]
      refine ⟨?_, Finset.mem_univ _⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hrem0
      apply hyr'.2
      set h := eSplit.symm (H_p, eC yr')
      have hHpref_eq : (fun i : Fin (2 * n) => h ⟨i.1, by omega⟩) = H_p := by
        funext i
        have := congrArg Prod.fst (eSplit.right_inv (H_p, eC yr'))
        exact congrFun this i
      have hE_fn : ∀ (f₁ f₂ : Fin (2 * n) → Fin n → ZMod q) (_hf : f₁ = f₂)
          (ht₁ : Submodule.span (ZMod q) (Set.range f₁) = ⊤)
          (ht₂ : Submodule.span (ZMod q) (Set.range f₂) = ⊤) v,
          basEquiv (q := q) (n := n) (m := 2 * n) (L := m) (by omega) (by omega) f₁ ht₁ v =
            basEquiv (q := q) (n := n) (m := 2 * n) (L := m) (by omega) (by omega) f₂ ht₂ v := by
        intro f₁ f₂ hf ht₁ ht₂ v; subst hf; rfl
      have hxs_eq : (fun (j : Fin T) (k : Fin (B * m_n1)) =>
          E_eq.symm (h ⟨2 * n + j.1 * (B * m_n1) + k.1, by
            have h1 : (j.1 + 1) * (B * m_n1) ≤ T * (B * m_n1) := Nat.mul_le_mul_right _ j.2
            rw [Nat.succ_mul] at h1; omega⟩)) = yr'.1 := by
        funext j k
        have hright := congrArg (fun p => p.2.1 j k) (eSplit.right_inv (H_p, eC yr'))
        change h ⟨2 * n + j.1 * (B * m_n1) + k.1, _⟩ = E_eq (yr'.1 j k) at hright
        rw [hright, E_eq.symm_apply_apply]
      exact alg_q5_of_ok hq hn hm h (by rw [hHpref_eq]; exact hgood) E_eq (fun v => by
        dsimp only [E_eq]
        exact hE_fn H_p _ hHpref_eq.symm hgood _ v) (by rwa [hxs_eq])
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_product, Finset.card_univ])
  have hfiber_bad : ∀ H_p : HPref,
      (Finset.univ.filter fun yr : (Fin T → S_slice) × RestH =>
        ¬ IsZeroSubsetSumQ (eSplit.symm (H_p, yr)) (alg q n m (eSplit.symm (H_p, yr)))).card ≤
      (Fintype.card S_slice) ^ T * Fintype.card RestH := by
    intro H_p
    calc (Finset.univ.filter fun yr : (Fin T → S_slice) × RestH =>
          ¬ IsZeroSubsetSumQ (eSplit.symm (H_p, yr)) (alg q n m (eSplit.symm (H_p, yr)))).card
        ≤ Fintype.card ((Fin T → S_slice) × RestH) := Finset.card_filter_le _ _
      _ = (Fintype.card S_slice) ^ T * Fintype.card RestH := by
          rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hBadAll_le :
      BadAll.card ≤
        BadH.card * ((Fintype.card S_slice) ^ T * Fintype.card RestH) +
        Fintype.card HPref * (BadX.card * Fintype.card RestH) := by
    rw [hBadAll_sum]
    let fBadCount : HPref → ℕ := fun H_p =>
      (Finset.univ.filter fun yr : (Fin T → S_slice) × RestH =>
        ¬ IsZeroSubsetSumQ (eSplit.symm (H_p, yr)) (alg q n m (eSplit.symm (H_p, yr)))).card
    have hsplit_sum :
        (∑ H_p : HPref, fBadCount H_p) =
        (∑ H_p ∈ BadH, fBadCount H_p) +
          (∑ H_p ∈ Finset.univ.filter (fun H_p : HPref => H_p ∉ BadH), fBadCount H_p) := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := (· ∈ BadH))]
      congr 1
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsplit_sum]
    refine Nat.add_le_add ?_ ?_
    · calc (∑ H_p ∈ BadH, _)
          ≤ ∑ _H_p ∈ BadH, ((Fintype.card S_slice) ^ T * Fintype.card RestH) :=
              Finset.sum_le_sum fun H_p _ => hfiber_bad H_p
        _ = BadH.card * ((Fintype.card S_slice) ^ T * Fintype.card RestH) := by
            rw [Finset.sum_const, smul_eq_mul]
    · calc (∑ H_p ∈ Finset.univ.filter (fun H_p : HPref => H_p ∉ BadH), _)
          ≤ ∑ _H_p ∈ Finset.univ.filter (fun H_p : HPref => H_p ∉ BadH), (BadX.card * Fintype.card RestH) :=
              Finset.sum_le_sum fun H_p hHp => hfiber_good H_p (Finset.mem_filter.1 hHp).2
        _ = (Finset.univ.filter (fun H_p : HPref => H_p ∉ BadH)).card * (BadX.card * Fintype.card RestH) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ Fintype.card HPref * (BadX.card * Fintype.card RestH) :=
            Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
  have hqnm_eq : Fintype.card (Fin m → Fin n → ZMod q) =
      Fintype.card HPref * ((Fintype.card S_slice) ^ T * Fintype.card RestH) := by
    rw [Fintype.card_congr eSplit, Fintype.card_prod, Fintype.card_prod]
    refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) ?_ rfl)
    rw [Fintype.card_fun, Fintype.card_fin]
  have hH_card : Fintype.card HPref = q ^ (2 * n * n) := by
    dsimp only [HPref]
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
    congr 1; ring
  have hqnm_val : q ^ (n * m) = Fintype.card (Fin m → Fin n → ZMod q) := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin,
      ← pow_mul]
  have hne_Rest : Nonempty RestH := ⟨fun _ _ => 0⟩
  have hne_S : Nonempty S_slice := ⟨fun _ _ => 0⟩
  have hpos_H : (0 : ℝ) < (Fintype.card HPref : ℝ) := by exact_mod_cast Fintype.card_pos
  have hpos_S : (0 : ℝ) < ((Fintype.card S_slice : ℝ) ^ T) := by
    have : 0 < Fintype.card S_slice := Fintype.card_pos
    positivity
  have hpos_R : (0 : ℝ) < (Fintype.card RestH : ℝ) := by exact_mod_cast Fintype.card_pos
  have hbasis_bd : (BadH.card : ℝ) / (Fintype.card HPref : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) - 1) := by
    rw [hH_card, Nat.cast_pow]
    exact T10Prob.basis_fail_bound q hq n hn
  have hmart_bd : (BadX.card : ℝ) / (Fintype.card S_slice : ℝ) ^ T ≤ (2 : ℝ) ^ (-(n : ℝ) - 1) := by
    have hS_ne : Nonempty S_slice := hne_S
    exact T10Prob.martingale_fail_bound n hn (fun _ => sliceOK q m n B) (sliceOK_fail_le_quarter hq hn hm)
  have hBad_frac : (BadAll.card : ℝ) / (q : ℝ) ^ (n * m) ≤ (2 : ℝ) ^ (-(n : ℝ)) := by
    have hleR : (BadAll.card : ℝ) ≤
        (BadH.card : ℝ) * ((Fintype.card S_slice : ℝ) ^ T * (Fintype.card RestH : ℝ)) +
        (Fintype.card HPref : ℝ) * ((BadX.card : ℝ) * (Fintype.card RestH : ℝ)) := by
      exact_mod_cast hBadAll_le
    have hden_eq : ((q : ℝ) ^ (n * m)) =
        (Fintype.card HPref : ℝ) * ((Fintype.card S_slice : ℝ) ^ T * (Fintype.card RestH : ℝ)) := by
      rw [← Nat.cast_pow, hqnm_val, hqnm_eq]
      push_cast; rfl
    calc (BadAll.card : ℝ) / (q : ℝ) ^ (n * m)
        ≤ ((BadH.card : ℝ) * ((Fintype.card S_slice : ℝ) ^ T * (Fintype.card RestH : ℝ)) +
            (Fintype.card HPref : ℝ) * ((BadX.card : ℝ) * (Fintype.card RestH : ℝ))) /
            ((Fintype.card HPref : ℝ) * ((Fintype.card S_slice : ℝ) ^ T * (Fintype.card RestH : ℝ))) := by
          rw [hden_eq]
          exact div_le_div_of_nonneg_right hleR (by positivity)
      _ = (BadH.card : ℝ) / (Fintype.card HPref : ℝ) +
          (BadX.card : ℝ) / (Fintype.card S_slice : ℝ) ^ T := by
          field_simp [hpos_H.ne', hpos_S.ne', hpos_R.ne']
      _ ≤ (2 : ℝ) ^ (-(n : ℝ) - 1) + (2 : ℝ) ^ (-(n : ℝ) - 1) := add_le_add hbasis_bd hmart_bd
      _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) - 1) := by norm_num; ring
      _ = (2 : ℝ) ^ ((1 : ℝ) + (-(n : ℝ) - 1)) :=
        (Real.rpow_add (by norm_num) (1 : ℝ) (-(n : ℝ) - 1)).symm
      _ = (2 : ℝ) ^ (-(n : ℝ)) := by congr 1; ring
  unfold avgSuccessProb
  have hgood_real :
      ((Finset.univ.filter fun h : Fin m → Fin n → ZMod q => IsZeroSubsetSumQ h (alg q n m h)).card : ℝ) =
        (q : ℝ) ^ (n * m) - (BadAll.card : ℝ) := by
    have h1 : ((Finset.univ.filter fun h : Fin m → Fin n → ZMod q =>
        IsZeroSubsetSumQ h (alg q n m h)).card + BadAll.card : ℝ) = (q : ℝ) ^ (n * m) := by
      exact_mod_cast hcomp
    linarith
  rw [hgood_real, sub_div, div_self (by positivity)]
  linarith

end ProbabilityBridge

end T10Algo

theorem solution :
    ∃ (C c : ℝ) (k : ℕ), 0 < C ∧ 0 < c ∧
      ∀ (q : ℕ) [Fact q.Prime], 3 ≤ q →
        ∃ (M : Turing.TM2ComputableAux Bool Bool) (Alg : F3SubsetSum.Supplement.SubsetSumAlg q),
          ∀ n m : ℕ, q ^ (q ^ 2) * n ^ (1 + (q + 3) / 4) ≤ m →
            F3SubsetSum.Supplement.SubsetSumComputesWithin M Alg n m ⌊C * ((m : ℝ) + 1) ^ k⌋₊ ∧
            1 - (2 : ℝ) ^ (-(c * n)) ≤ F3SubsetSum.Supplement.avgSuccessProb Alg n m := by
  obtain ⟨C, k, hC, hcomp⟩ := T10Algo.poly_compose_bound_1_10 T10Algo.Poly.evalUniv_p
  refine ⟨C, 1, k, hC, one_pos, fun q _ hq => ?_⟩
  obtain ⟨M, hM⟩ := hcomp q hq
  refine ⟨M, T10Algo.alg q, fun n m hm => ⟨?_, ?_⟩⟩
  · intro h
    rw [← T10Algo.evalUniv_encodeSubset hq hm h]
    exact hM n m hm h
  · by_cases hn0 : n = 0
    · subst hn0
      simp only [Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero, sub_self]
      unfold F3SubsetSum.Supplement.avgSuccessProb
      positivity
    · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
      simp only [one_mul]
      by_cases hq3 : q = 3
      · subst hq3
        exact T10Algo.alg_q3_avgSuccessProb hn hm
      · have hq5 : 5 ≤ q := by
          have hne4 : q ≠ 4 := by
            intro h4; subst h4
            exact absurd (Fact.out : Nat.Prime 4) (by norm_num)
          omega
        exact T10Algo.alg_q5_avgSuccessProb hq5 hn hm
