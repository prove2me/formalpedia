-- Prove2me | solution 1 for NUS.common_cut
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:29:06.318127+00:00
-- url     : https://prove2.me/submissions/55cf58dc-94a2-4408-bb7e-09c44a7fcfd5

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
import Theorems.hex_82.hex_f1.Thm_NUS_Bernoulli_expect_mono
import Theorems.hex_99.hex_1b.Thm_NUS_Bernoulli_expect_add
import Theorems.hex_34.hex_53.Thm_NUS_Bernoulli_expect_const_mul
import Theorems.hex_48.hex_20.Thm_NUS_Bernoulli_expect_sum
import Theorems.hex_be.hex_13.Thm_NUS_Bernoulli_exists_le_expect
import Theorems.hex_aa.hex_4d.Thm_NUS_Bernoulli_expect_cylinder
import Theorems.hex_2b.hex_43.Thm_NUS_exp_neg_eight_le
import Theorems.hex_9c.hex_fb.Thm_NUS_mem_retained
import Theorems.hex_64.hex_68.Thm_NUS_exists_large_retained
import Theorems.hex_57.hex_49.Thm_NUS_miss_bound
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply

set_option autoImplicit false
open NUS
universe u
namespace NUS
theorem _root_.solution (α : ℝ) (hα : 0 < α) :
    ∃ (D : ℝ) (m₀ : ℕ), 0 < D ∧
      ∀ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (q : ℕ)
        (𝓕 : Fin q → Finset (Configuration V)),
        m₀ ≤ Fintype.card V →
        q ≤ Fintype.card V →
        (∀ k, α * Fintype.card V ≤ ((𝓕 k).card : ℝ)) →
        (∀ k, Set.InjOn Configuration.j (𝓕 k : Set (Configuration V))) →
        (∀ k, Set.InjOn Configuration.τ (𝓕 k : Set (Configuration V))) →
        ∃ T : Finset V, (T.card : ℝ) ≤ D * Real.sqrt (Fintype.card V) ∧
          ∃ Bad : Finset (Fin q), 8 * Bad.card ≤ Fintype.card V ∧
            ∀ k, k ∉ Bad → ∃ c ∈ 𝓕 k, Hits T c := by
  classical
  let C : ℝ := 256 * (1 / α + 1 / Real.sqrt α)
  have hsα : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  have hC : 0 < C := by
    dsimp only [C]
    positivity
  let c₀ : ℝ := min (Real.sqrt α / 8) (C * α / 32)
  have hc₀ : 0 < c₀ := by
    dsimp only [c₀]
    exact lt_min (by positivity) (by positivity)
  let R₀ : ℝ := max (C + 1) (1024 / c₀)
  have hR₀ : 0 < R₀ := lt_of_lt_of_le (by positivity : 0 < C + 1) (le_max_left _ _)
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, R₀ ^ 2 ≤ m₀ := exists_nat_ge (R₀ ^ 2)
  refine ⟨4 * C, m₀, by positivity, ?_⟩
  intro V _ _ q families hm hq hcard hj hτ
  let m : ℕ := Fintype.card V
  have hmR : R₀ ^ 2 ≤ (m : ℝ) := by
    exact le_trans hm₀ (by exact_mod_cast hm)
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have hRroot : R₀ ≤ Real.sqrt m := by
    have h := Real.sqrt_le_sqrt hmR
    rwa [Real.sqrt_sq hR₀.le] at h
  have hsqrtm : 0 < Real.sqrt m := lt_of_lt_of_le hR₀ hRroot
  have hmpos : 0 < m := by
    by_contra hz
    have : m = 0 := Nat.eq_zero_of_not_pos hz
    rw [this] at hsqrtm
    norm_num at hsqrtm
  let θ : ℝ := C / Real.sqrt m
  have hθ0 : 0 < θ := div_pos hC hsqrtm
  have hθ1 : θ < 1 := by
    have hCR : C + 1 ≤ R₀ := le_max_left _ _
    have hCsqrt : C < Real.sqrt m := lt_of_lt_of_le (by linarith) hRroot
    exact (div_lt_one hsqrtm).2 hCsqrt
  have hm_sqrt : (m : ℝ) / Real.sqrt m = Real.sqrt m := by
    apply (div_eq_iff (ne_of_gt hsqrtm)).2
    rw [Real.mul_self_sqrt hm0]
  have hCsa : (256 : ℝ) ≤ C * Real.sqrt α := by
    have hpart : 256 * (1 / Real.sqrt α) ≤ C := by
      dsimp only [C]
      have ha0 : 0 ≤ 1 / α := by positivity
      nlinarith
    have h := mul_le_mul_of_nonneg_right hpart hsα.le
    calc (256 : ℝ) = 256 * ((1 / Real.sqrt α) * Real.sqrt α) := by
          rw [one_div_mul_cancel (ne_of_gt hsα), mul_one]
      _ = (256 * (1 / Real.sqrt α)) * Real.sqrt α := by ring
      _ ≤ C * Real.sqrt α := h
  choose σ hσ using fun k => exists_large_retained (families k)
  let R : Fin q → Finset (Configuration V) := fun k => retained (families k) (σ k)
  have hRcard : ∀ k, α * m / 8 ≤ ((R k).card : ℝ) := by
    intro k
    have hk := hσ k
    have hk' : ((families k).card : ℝ) ≤ 8 * ((R k).card : ℝ) := by
      dsimp only [R]
      exact_mod_cast hk
    have hc := hcard k
    dsimp only [m]
    linarith
  have hRret : ∀ k, ∀ c ∈ R k,
      σ k c.j = true ∧ ∀ v ∈ c.τ, σ k v = false := by
    intro k c hc
    exact (mem_retained.mp hc).2
  have hRj : ∀ k, Set.InjOn Configuration.j (R k : Set (Configuration V)) := by
    intro k
    exact (hj k).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have hRτ : ∀ k, Set.InjOn Configuration.τ (R k : Set (Configuration V)) := by
    intro k
    exact (hτ k).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have hmu : (1024 : ℝ) ≤
      min (Real.sqrt ((α * m / 8) / 2) / 2) (θ * (α * m / 8) / 4) := by
    have hA : c₀ * Real.sqrt m ≤ Real.sqrt ((α * m / 8) / 2) / 2 := by
      have hcA : c₀ ≤ Real.sqrt α / 8 := min_le_left _ _
      have hsqrtprod : Real.sqrt ((α * (m : ℝ) / 8) / 2) / 2 =
          (Real.sqrt α / 8) * Real.sqrt m := by
        rw [show (α * (m : ℝ) / 8) / 2 = α * ((m : ℝ) / 16) by ring,
          Real.sqrt_mul hα.le, Real.sqrt_div (by positivity : (0 : ℝ) ≤ m)]
        norm_num
        ring
      rw [hsqrtprod]
      exact mul_le_mul_of_nonneg_right hcA (Real.sqrt_nonneg _)
    have hB : c₀ * Real.sqrt m ≤ θ * (α * m / 8) / 4 := by
      have hcB : c₀ ≤ C * α / 32 := min_le_right _ _
      have hform : θ * (α * (m : ℝ) / 8) / 4 =
          (C * α / 32) * Real.sqrt m := by
        dsimp only [θ]
        field_simp
        nlinarith [Real.sq_sqrt hm0]
      rw [hform]
      exact mul_le_mul_of_nonneg_right hcB (Real.sqrt_nonneg _)
    have hbase : (1024 : ℝ) ≤ c₀ * Real.sqrt m := by
      have hquot : 1024 / c₀ ≤ R₀ := le_max_right _ _
      have h := le_trans hquot hRroot
      simpa [mul_comm] using (div_le_iff₀ hc₀).mp h
    exact le_min (le_trans hbase hA) (le_trans hbase hB)
  let μ₀ : ℝ := min (Real.sqrt ((α * m / 8) / 2) / 2) (θ * (α * m / 8) / 4)
  have hμ₀ : (1024 : ℝ) ≤ μ₀ := hmu
  have hμ₀pos : 0 < μ₀ := lt_of_lt_of_le (by norm_num) hμ₀
  have hAform : θ * (Real.sqrt ((α * m / 8) / 2) / 2) / 2 =
      C * Real.sqrt α / 16 := by
    have hsqrtprod : Real.sqrt ((α * (m : ℝ) / 8) / 2) / 2 =
        (Real.sqrt α / 8) * Real.sqrt m := by
      rw [show (α * (m : ℝ) / 8) / 2 = α * ((m : ℝ) / 16) by ring,
        Real.sqrt_mul hα.le, Real.sqrt_div (by positivity : (0 : ℝ) ≤ m)]
      norm_num
      ring
    rw [hsqrtprod]
    dsimp only [θ]
    field_simp
    ring
  have hBform : θ * (θ * (α * m / 8) / 4) / 2 = C ^ 2 * α / 64 := by
    dsimp only [θ]
    field_simp
    nlinarith [Real.sq_sqrt hm0]
  have hAe : (8 : ℝ) ≤ θ * (Real.sqrt ((α * m / 8) / 2) / 2) / 2 := by
    rw [hAform]
    linarith
  have hBe : (8 : ℝ) ≤ θ * (θ * (α * m / 8) / 4) / 2 := by
    rw [hBform]
    have hsquare : (256 : ℝ) ^ 2 ≤ (C * Real.sqrt α) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hCsa 2
    rw [mul_pow, Real.sq_sqrt hα.le] at hsquare
    nlinarith
  have harg : (8 : ℝ) ≤ θ * μ₀ / 2 := by
    dsimp only [μ₀]
    by_cases hab : Real.sqrt ((α * m / 8) / 2) / 2 ≤ θ * (α * m / 8) / 4
    · rw [min_eq_left hab]
      exact hAe
    · rw [min_eq_right (le_of_not_ge hab)]
      exact hBe
  have hsmall : 8 / μ₀ + Real.exp (- (θ * μ₀ / 2)) ≤ (1 / 64 : ℝ) := by
    have hfirst : 8 / μ₀ ≤ (1 / 128 : ℝ) := by
      rw [div_le_iff₀ hμ₀pos]
      nlinarith
    have hsecond : Real.exp (- (θ * μ₀ / 2)) ≤ (1 / 256 : ℝ) := by
      calc Real.exp (- (θ * μ₀ / 2)) ≤ Real.exp (-8) := by
              rw [Real.exp_le_exp]
              linarith
        _ ≤ (1 / 256 : ℝ) := exp_neg_eight_le
    linarith
  let Tset : (V → Bool) → Finset V := fun w => Finset.univ.filter (fun v => w v = true)
  have hHits : ∀ (w : V → Bool) (c : Configuration V),
      Hits (Tset w) c ↔ w c.j = true ∧ ∃ v ∈ c.τ, w v = true := by
    intro w c
    simp only [Hits, Tset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hjw, v, hvw, hvτ⟩
      exact ⟨hjw, v, hvτ, hvw⟩
    · rintro ⟨hjw, v, hvτ, hvw⟩
      exact ⟨hjw, v, hvw, hvτ⟩
  have hmissR : ∀ k, Bernoulli.expect θ (fun w : V → Bool =>
      if ∃ c ∈ R k, Hits (Tset w) c then (0 : ℝ) else 1) ≤ 1 / 64 := by
    intro k
    have hraw := miss_bound θ hθ0 hθ1.le (R k) (σ k) (hRret k) (hRj k) (hRτ k)
      (show 0 < α * m / 8 by positivity) (hRcard k)
    rw [show (fun w : V → Bool =>
        if ∃ c ∈ R k, Hits (Tset w) c then (0 : ℝ) else 1) =
      (fun w => if ∃ c ∈ R k, w c.j = true ∧ ∃ v ∈ c.τ, w v = true
        then (0 : ℝ) else 1) by
          funext w
          apply if_congr
          · simp only [hHits]
          · rfl
          · rfl]
    exact hraw.trans hsmall
  have hmissF : ∀ k, Bernoulli.expect θ (fun w : V → Bool =>
      if ∃ c ∈ families k, Hits (Tset w) c then (0 : ℝ) else 1) ≤ 1 / 64 := by
    intro k
    refine le_trans (Bernoulli.expect_mono hθ0.le hθ1.le ?_) (hmissR k)
    intro w
    by_cases hf : ∃ c ∈ families k, Hits (Tset w) c
    · rw [if_pos hf]
      positivity
    · have hr : ¬ ∃ c ∈ R k, Hits (Tset w) c := by
        rintro ⟨c, hcR, hhit⟩
        exact hf ⟨c, (mem_retained.mp hcR).1, hhit⟩
      simp [hf, hr]
  let Bad : (V → Bool) → Finset (Fin q) := fun w =>
    Finset.univ.filter (fun k => ¬ ∃ c ∈ families k, Hits (Tset w) c)
  have hBadcard : ∀ w : V → Bool, ((Bad w).card : ℝ) = ∑ k : Fin q,
      if ∃ c ∈ families k, Hits (Tset w) c then (0 : ℝ) else 1 := by
    intro w
    dsimp only [Bad]
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hhit : ∃ c ∈ families k, Hits (Tset w) c <;> simp [hhit]
  have hEBad : Bernoulli.expect θ (fun w : V → Bool => ((Bad w).card : ℝ)) ≤ m / 64 := by
    rw [show (fun w : V → Bool => ((Bad w).card : ℝ)) =
      (fun w => ∑ k : Fin q, if ∃ c ∈ families k, Hits (Tset w) c then (0 : ℝ) else 1) from
        funext hBadcard]
    rw [show (fun w : V → Bool => ∑ k : Fin q,
        if ∃ c ∈ families k, Hits (Tset w) c then (0 : ℝ) else 1) =
      (fun w => ∑ k ∈ (Finset.univ : Finset (Fin q)),
        (fun k w => if ∃ c ∈ families k, Hits (Tset w) c then (0 : ℝ) else 1) k w) by
          funext w; simp]
    rw [Bernoulli.expect_sum]
    calc ∑ k ∈ (Finset.univ : Finset (Fin q)), Bernoulli.expect θ
          (fun w : V → Bool => if ∃ c ∈ families k, Hits (Tset w) c then (0 : ℝ) else 1)
        ≤ ∑ k ∈ (Finset.univ : Finset (Fin q)), (1 / 64 : ℝ) :=
          Finset.sum_le_sum fun k _ => hmissF k
      _ = q / 64 := by simp [div_eq_mul_inv]
      _ ≤ m / 64 := by
        have hqm : (q : ℝ) ≤ m := by exact_mod_cast hq
        exact div_le_div_of_nonneg_right hqm (by norm_num)
  have hTcard : ∀ w : V → Bool, ((Tset w).card : ℝ) = ∑ v : V,
      if w v = true then (1 : ℝ) else 0 := by
    intro w
    dsimp only [Tset]
    rw [Finset.card_filter]
    push_cast
    rfl
  have hsingle : ∀ v : V, Bernoulli.expect θ (fun w : V → Bool =>
      if w v = true then (1 : ℝ) else 0) = θ := by
    intro v
    rw [show (fun w : V → Bool => if w v = true then (1 : ℝ) else 0) =
      (fun w => if (∀ i ∈ ({v} : Finset V), w i = true) ∧
        (∀ i ∈ (∅ : Finset V), w i = false) then (1 : ℝ) else 0) by
          funext w; simp]
    rw [Bernoulli.expect_cylinder θ {v} ∅ (Finset.disjoint_empty_right _)]
    simp
  have hET : Bernoulli.expect θ (fun w : V → Bool => ((Tset w).card : ℝ)) =
      θ * m := by
    rw [show (fun w : V → Bool => ((Tset w).card : ℝ)) =
      (fun w => ∑ v : V, if w v = true then (1 : ℝ) else 0) from funext hTcard]
    rw [show (fun w : V → Bool => ∑ v : V, if w v = true then (1 : ℝ) else 0) =
      (fun w => ∑ v ∈ (Finset.univ : Finset V),
        (fun v w => if w v = true then (1 : ℝ) else 0) v w) by funext w; simp]
    rw [Bernoulli.expect_sum]
    simp only [hsingle, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_comm]
  let Obj : (V → Bool) → ℝ := fun w =>
    (1 / (4 * C * Real.sqrt m)) * ((Tset w).card : ℝ)
      + (8 / m) * ((Bad w).card : ℝ)
  have hEObj : Bernoulli.expect θ Obj ≤ 3 / 8 := by
    have hdenT : 0 < 4 * C * Real.sqrt m := by positivity
    have hdenm : (0 : ℝ) < m := by exact_mod_cast hmpos
    rw [show Obj = (fun w => (1 / (4 * C * Real.sqrt m)) * ((Tset w).card : ℝ)
      + (8 / m) * ((Bad w).card : ℝ)) from rfl]
    rw [Bernoulli.expect_add, Bernoulli.expect_const_mul, Bernoulli.expect_const_mul, hET]
    have hfirst : (1 / (4 * C * Real.sqrt m)) * (θ * m) = (1 / 4 : ℝ) := by
      have ht : θ * (m : ℝ) = C * Real.sqrt m := by
        dsimp only [θ]
        calc C / Real.sqrt m * (m : ℝ) = C * ((m : ℝ) / Real.sqrt m) := by ring
          _ = C * Real.sqrt m := by rw [hm_sqrt]
      rw [ht]
      field_simp
    rw [hfirst]
    have hsecond : (8 / (m : ℝ)) * Bernoulli.expect θ
        (fun w : V → Bool => ((Bad w).card : ℝ)) ≤ 1 / 8 := by
      calc (8 / (m : ℝ)) * Bernoulli.expect θ
            (fun w : V → Bool => ((Bad w).card : ℝ))
          ≤ (8 / (m : ℝ)) * ((m : ℝ) / 64) :=
            mul_le_mul_of_nonneg_left hEBad (by positivity)
        _ = (1 / 8 : ℝ) := by
          field_simp [ne_of_gt hdenm]
          norm_num
    linarith
  obtain ⟨w, hw⟩ := Bernoulli.exists_le_expect hθ0 hθ1 Obj
  have hw' : Obj w ≤ 3 / 8 := le_trans hw hEObj
  refine ⟨Tset w, ?_, Bad w, ?_, ?_⟩
  · have hbadnonneg : 0 ≤ (8 / (m : ℝ)) * ((Bad w).card : ℝ) := by positivity
    have hpart : (1 / (4 * C * Real.sqrt m)) * ((Tset w).card : ℝ) ≤ 3 / 8 := by
      dsimp only [Obj] at hw'
      linarith
    have hden : 0 < 4 * C * Real.sqrt m := by positivity
    rw [one_div_mul_eq_div, div_le_iff₀ hden] at hpart
    change ((Tset w).card : ℝ) ≤ 4 * C * Real.sqrt m
    linarith
  · have hTnonneg : 0 ≤ (1 / (4 * C * Real.sqrt m)) * ((Tset w).card : ℝ) := by
      positivity
    have hpart : (8 / (m : ℝ)) * ((Bad w).card : ℝ) ≤ 3 / 8 := by
      dsimp only [Obj] at hw'
      linarith
    have hmreal : (0 : ℝ) < m := by exact_mod_cast hmpos
    have hreal : (8 * (Bad w).card : ℕ) < m := by
      have : (8 * ((Bad w).card : ℝ)) < m := by
        rw [div_mul_eq_mul_div] at hpart
        have hle := (div_le_iff₀ hmreal).mp hpart
        have hlt : (3 / 8 : ℝ) * m < m := by
          exact mul_lt_of_lt_one_left hmreal (by norm_num)
        exact lt_of_le_of_lt hle hlt
      have hcast : (((8 * (Bad w).card : ℕ) : ℝ)) < (m : ℝ) := by
        norm_num only [Nat.cast_mul, Nat.cast_ofNat]
        exact this
      exact Nat.cast_lt.mp hcast
    exact Nat.le_of_lt hreal
  · intro k hk
    by_contra hno
    apply hk
    dsimp only [Bad]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hno⟩
end NUS
