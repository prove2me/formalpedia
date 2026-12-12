-- Prove2me | solution 1 for NonstatNV.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-12T16:17:01.710082+00:00
-- url     : https://prove2.me/submissions/81564ae8-b961-4d12-97a0-e56a691d824e

import Definitions.hex_55.hex_24.Def_NonstatNV_Model_Standing
import Definitions.hex_6c.hex_e6.Def_NonstatNV_Model_LipschitzCost
import Definitions.hex_2c.hex_97.Def_NonstatNV_Model_NoiseMGFBound
import Definitions.hex_10.hex_90.Def_NonstatNV_Model_IsArgminSelection
import Definitions.hex_ba.hex_b1.Def_NonstatNV_Model_IsInstance
import Definitions.hex_fe.hex_a9.Def_NonstatNV_demandVariation
import Definitions.hex_69.hex_ee.Def_NonstatNV_Model_intervalRegret
import Definitions.hex_b8.hex_29.Def_NonstatNV_Model_perpPolicy
import Theorems.hex_74.hex_e8.Thm_NonstatNV_lemma_1
import Theorems.hex_99.hex_8e.Thm_NonstatNV_lemma_3

open MeasureTheory ProbabilityTheory NonstatNV

namespace SolNonstatNVTheorem2

/-! ### Part 1: Sharp drift bound `≤ √(κ + 1) · T^{(3+v)/4}` -/

private def prog (r j : ℕ) : ℕ → List ℕ
  | 0 => [r]
  | c + 1 => r :: prog (r + j) j c

private lemma mem_prog_iff (r j c x : ℕ) :
    x ∈ prog r j c ↔ ∃ i ≤ c, x = r + j * i := by
  induction c generalizing r with
  | zero =>
    simp [prog]
  | succ c ih =>
    simp only [prog, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, Nat.zero_le _, by omega⟩
      · exact ⟨i + 1, Nat.succ_le_succ hi, by ring⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => left; ring
      | succ i =>
        right
        exact ⟨i, Nat.le_of_succ_le_succ hi, by ring⟩

private lemma pairwise_lt_prog (r j c : ℕ) (hj : 1 ≤ j) :
    (prog r j c).Pairwise (· < ·) := by
  induction c generalizing r with
  | zero => simp [prog]
  | succ c ih =>
    simp only [prog, List.pairwise_cons]
    refine ⟨?_, ih (r + j)⟩
    intro x hx
    rw [mem_prog_iff] at hx
    rcases hx with ⟨i, _, rfl⟩
    omega

private lemma zip_tail_sum_prog (μ : ℕ → ℝ) (r j c : ℕ) :
    (((prog r j c).zip (prog r j c).tail).map fun p => (μ p.2 - μ p.1) ^ 2).sum =
      ∑ i ∈ Finset.range c, (μ (r + j * (i + 1)) - μ (r + j * i)) ^ 2 := by
  induction c generalizing r with
  | zero => simp [prog]
  | succ c ih =>
    cases c with
    | zero =>
      simp [prog]
    | succ c =>
      have hcons : ((prog r j (c + 2)).zip (prog r j (c + 2)).tail) =
          (r, r + j) :: (prog (r + j) j (c + 1)).zip (prog (r + j) j (c + 1)).tail := rfl
      rw [hcons, List.map_cons, List.sum_cons, ih (r + j)]
      conv_rhs => rw [Finset.sum_range_succ']
      have h0 : (μ (r, r + j).2 - μ (r, r + j).1) ^ 2 = (μ (r + j * (0 + 1)) - μ (r + j * 0)) ^ 2 := by simp
      have hsum : ∑ i ∈ Finset.range (c + 1),
            (μ (r + j + j * (i + 1)) - μ (r + j + j * i)) ^ 2 =
          ∑ i ∈ Finset.range (c + 1),
            (μ (r + j * (i + 1 + 1)) - μ (r + j * (i + 1))) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : r + j + j * (i + 1) = r + j * (i + 1 + 1) := by ring
        have h2 : r + j + j * i = r + j * (i + 1) := by ring
        rw [h1, h2]
      linarith

private lemma sort_toFinset_eq_of_pairwise_lt (L : List ℕ) (hL : L.Pairwise (· < ·)) :
    L.toFinset.sort (· ≤ ·) = L := by
  have hnodup : L.Nodup := hL.imp (fun {a b} h => ne_of_lt h)
  have hle : L.Pairwise (· ≤ ·) := hL.imp (fun {a b} h => le_of_lt h)
  have hperm : (L.toFinset.sort (· ≤ ·)).Perm L := by
    rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnodup]
    intro x
    simp
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (Finset.pairwise_sort _ _) hle

private lemma demandVariation_nonneg (μ : ℕ → ℝ) (T : ℕ) :
    0 ≤ demandVariation μ T := by
  unfold demandVariation
  have h := Finset.le_sup'
    (f := fun S : Finset ℕ => (((S.sort).zip (S.sort).tail).map fun p => (μ p.2 - μ p.1) ^ 2).sum)
    (Finset.empty_mem_powerset (Finset.Icc 1 T))
  simpa using h

private lemma prog_sq_sum_le (μ : ℕ → ℝ) (T r j c : ℕ)
    (hr : 1 ≤ r) (hj : 1 ≤ j) (hrc : r + j * c ≤ T) :
    ∑ i ∈ Finset.range c, (μ (r + j * (i + 1)) - μ (r + j * i)) ^ 2 ≤ demandVariation μ T := by
  let S : Finset ℕ := (prog r j c).toFinset
  have hS_sub : S ⊆ Finset.Icc 1 T := by
    intro x hx
    simp only [S, List.mem_toFinset, mem_prog_iff] at hx
    rcases hx with ⟨i, hi, rfl⟩
    simp only [Finset.mem_Icc]
    have hmul : j * i ≤ j * c := Nat.mul_le_mul_left j hi
    omega
  have hsort : S.sort = prog r j c := sort_toFinset_eq_of_pairwise_lt _ (pairwise_lt_prog r j c hj)
  have hsup := Finset.le_sup'
    (f := fun A : Finset ℕ => (((A.sort).zip (A.sort).tail).map fun p => (μ p.2 - μ p.1) ^ 2).sum)
    (Finset.mem_powerset.mpr hS_sub)
  rw [hsort, zip_tail_sum_prog] at hsup
  exact hsup

private lemma lag_sq_sum_le (μ : ℕ → ℝ) (T j : ℕ) (hj : 1 ≤ j) :
    ∑ t ∈ Finset.Icc (j + 1) T, (μ t - μ (t - j)) ^ 2 ≤ (j : ℝ) * demandVariation μ T := by
  have heq : ∑ t ∈ Finset.Icc (j + 1) T, (μ t - μ (t - j)) ^ 2 =
      ∑ r ∈ Finset.Icc 1 j,
        ∑ i ∈ Finset.range ((T - r) / j), (μ (r + j * (i + 1)) - μ (r + j * i)) ^ 2 := by
    have hsig : ∑ r ∈ Finset.Icc 1 j,
          ∑ i ∈ Finset.range ((T - r) / j), (μ (r + j * (i + 1)) - μ (r + j * i)) ^ 2 =
        ∑ p ∈ (Finset.Icc 1 j).sigma (fun r => Finset.range ((T - r) / j)),
          (μ (p.1 + j * (p.2 + 1)) - μ (p.1 + j * p.2)) ^ 2 :=
      Finset.sum_sigma' (Finset.Icc 1 j) (fun r => Finset.range ((T - r) / j))
        (fun r i => (μ (r + j * (i + 1)) - μ (r + j * i)) ^ 2)
    rw [hsig]
    symm
    refine Finset.sum_bij (fun p _ => p.1 + j * (p.2 + 1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp
      rcases hp with ⟨⟨hr1, hrj⟩, hi⟩
      simp only [Finset.mem_Icc]
      have hmul : j * (p.2 + 1) ≤ T - p.1 := by
        have h1 : p.2 + 1 ≤ (T - p.1) / j := hi
        exact le_trans (Nat.mul_le_mul_left j h1) (Nat.mul_div_le (T - p.1) j)
      have hrT : p.1 ≤ T := by
        by_contra h
        push Not at h
        have h0 : T - p.1 = 0 := Nat.sub_eq_zero_of_le (le_of_lt h)
        rw [h0, Nat.zero_div] at hi
        omega
      constructor
      · have : j ≤ j * (p.2 + 1) := Nat.le_mul_of_pos_right j (Nat.succ_pos _)
        omega
      · omega
    · intro p₁ hp₁ p₂ hp₂ heq'
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp₁ hp₂
      have hmod1 : (p₁.1 + j * (p₁.2 + 1) - 1) % j = p₁.1 - 1 := by
        have : p₁.1 + j * (p₁.2 + 1) - 1 = (p₁.1 - 1) + j * (p₁.2 + 1) := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hmod2 : (p₂.1 + j * (p₂.2 + 1) - 1) % j = p₂.1 - 1 := by
        have : p₂.1 + j * (p₂.2 + 1) - 1 = (p₂.1 - 1) + j * (p₂.2 + 1) := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hfst : p₁.1 = p₂.1 := by
        have : p₁.1 - 1 = p₂.1 - 1 := by rw [← hmod1, heq', hmod2]
        omega
      have hsnd : p₁.2 = p₂.2 := by
        have : j * (p₁.2 + 1) = j * (p₂.2 + 1) := by omega
        have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < j) this
        omega
      exact Sigma.ext hfst (by simp [hsnd])
    · intro t ht
      simp only [Finset.mem_Icc] at ht
      let r := (t - 1) % j + 1
      let q := (t - 1) / j
      have hq_pos : 1 ≤ q := by
        have : j ≤ t - 1 := by omega
        exact Nat.div_pos this (by omega)
      have hdiv_mod : j * q + (t - 1) % j = t - 1 := Nat.div_add_mod (t - 1) j
      have hr_le_j : r ≤ j := by
        have := Nat.mod_lt (t - 1) (by omega : 0 < j)
        omega
      have ht_eq : r + j * q = t := by omega
      have hmem : (⟨r, q - 1⟩ : Σ _ : ℕ, ℕ) ∈
          (Finset.Icc 1 j).sigma (fun r => Finset.range ((T - r) / j)) := by
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]
        refine ⟨⟨by omega, hr_le_j⟩, ?_⟩
        have hq_le : q ≤ (T - r) / j := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < j)]
          have : q * j = j * q := mul_comm q j
          omega
        omega
      exact ⟨⟨r, q - 1⟩, hmem, by dsimp; rw [show q - 1 + 1 = q by omega]; exact ht_eq⟩
    · intro p _
      have : p.1 + j * (p.2 + 1) - j = p.1 + j * p.2 := by
        have : j * (p.2 + 1) = j * p.2 + j := by ring
        omega
      rw [this]
  rw [heq]
  have hinner : ∀ r ∈ Finset.Icc 1 j,
      ∑ i ∈ Finset.range ((T - r) / j), (μ (r + j * (i + 1)) - μ (r + j * i)) ^ 2 ≤
        demandVariation μ T := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    by_cases hrT : r ≤ T
    · exact prog_sq_sum_le μ T r j ((T - r) / j) hr.1 hj
        (by have := Nat.mul_div_le (T - r) j; omega)
    · push Not at hrT
      have h0 : (T - r) / j = 0 := by rw [Nat.sub_eq_zero_of_le (le_of_lt hrT), Nat.zero_div]
      rw [h0, Finset.range_zero, Finset.sum_empty]
      exact demandVariation_nonneg μ T
  calc
    ∑ r ∈ Finset.Icc 1 j,
        ∑ i ∈ Finset.range ((T - r) / j), (μ (r + j * (i + 1)) - μ (r + j * i)) ^ 2
        ≤ ∑ _r ∈ Finset.Icc 1 j, demandVariation μ T := Finset.sum_le_sum hinner
    _ = (j : ℝ) * demandVariation μ T := by
          simp [Nat.card_Icc]

private lemma drift_le_sqrt_add_one (κ : ℝ) (hκ : 0 < κ) (T : ℕ) (hT : 1 ≤ T)
    (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) (μ : ℕ → ℝ) (hV : demandVariation μ T ≤ (T : ℝ) ^ v) :
    ∑ t ∈ Finset.Icc (windowSize T v κ + 1) T,
      |(1 / (windowSize T v κ : ℝ)) *
        ∑ s ∈ Finset.Ico (t - windowSize T v κ) t, (μ s - μ t)| ≤
      Real.sqrt (κ + 1) * (T : ℝ) ^ ((3 + v) / 4) := by
  set n := windowSize T v κ
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hn_pos_nat : 1 ≤ n := by
    have : 0 < n := Nat.ceil_pos.mpr (by positivity)
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep1 : ∑ t ∈ Finset.Icc (n + 1) T,
      |(1 / (n : ℝ)) * ∑ s ∈ Finset.Ico (t - n) t, (μ s - μ t)| ≤
      (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc 1 n,
        ∑ t ∈ Finset.Icc (n + 1) T, |μ t - μ (t - j)| := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    rw [Finset.mem_Icc] at ht
    have hreindex : ∑ s ∈ Finset.Ico (t - n) t, (μ s - μ t) =
        ∑ j ∈ Finset.Icc 1 n, (μ (t - j) - μ t) := by
      refine Finset.sum_bij (fun s _ => t - s) ?_ ?_ ?_ ?_
      · intro s hs; simp only [Finset.mem_Ico, Finset.mem_Icc] at hs ⊢; omega
      · intro s₁ hs₁ s₂ hs₂ h; simp only [Finset.mem_Ico] at hs₁ hs₂; omega
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        exact ⟨t - j, by simp only [Finset.mem_Ico]; omega, by omega⟩
      · intro s hs
        simp only [Finset.mem_Ico] at hs
        have : t - (t - s) = s := by omega
        rw [this]
    rw [hreindex, abs_mul, abs_of_pos (one_div_pos.mpr hn_pos)]
    gcongr
    calc
      |∑ j ∈ Finset.Icc 1 n, (μ (t - j) - μ t)|
          ≤ ∑ j ∈ Finset.Icc 1 n, |μ (t - j) - μ t| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.Icc 1 n, |μ t - μ (t - j)| := by
            refine Finset.sum_congr rfl fun j _ => abs_sub_comm _ _
  have hinner : ∀ j ∈ Finset.Icc 1 n,
      ∑ t ∈ Finset.Icc (n + 1) T, |μ t - μ (t - j)| ≤
        Real.sqrt ((T : ℝ) * (n : ℝ) * (T : ℝ) ^ v) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc (n + 1) T)
      (fun _ => (1 : ℝ)) (fun t => |μ t - μ (t - j)|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
    have hcard : ((Finset.Icc (n + 1) T).card : ℝ) ≤ (T : ℝ) := by
      have : (Finset.Icc (n + 1) T).card ≤ T := by rw [Nat.card_Icc]; omega
      exact_mod_cast this
    have hsub : Finset.Icc (n + 1) T ⊆ Finset.Icc (j + 1) T := by
      intro t ht
      simp only [Finset.mem_Icc] at ht ⊢
      omega
    have hsq_le : ∑ t ∈ Finset.Icc (n + 1) T, (μ t - μ (t - j)) ^ 2 ≤
        (n : ℝ) * (T : ℝ) ^ v := by
      calc
        ∑ t ∈ Finset.Icc (n + 1) T, (μ t - μ (t - j)) ^ 2
            ≤ ∑ t ∈ Finset.Icc (j + 1) T, (μ t - μ (t - j)) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
        _ ≤ (j : ℝ) * demandVariation μ T := lag_sq_sum_le μ T j hj.1
        _ ≤ (n : ℝ) * (T : ℝ) ^ v := by
              have hjn : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj.2
              have hVn : 0 ≤ demandVariation μ T := demandVariation_nonneg μ T
              exact mul_le_mul hjn hV hVn (le_of_lt hn_pos)
    have hsq_bound : (∑ t ∈ Finset.Icc (n + 1) T, |μ t - μ (t - j)|) ^ 2 ≤
        (T : ℝ) * (n : ℝ) * (T : ℝ) ^ v := by
      calc
        (∑ t ∈ Finset.Icc (n + 1) T, |μ t - μ (t - j)|) ^ 2
            ≤ ((Finset.Icc (n + 1) T).card : ℝ) *
                ∑ t ∈ Finset.Icc (n + 1) T, (μ t - μ (t - j)) ^ 2 := hcs
        _ ≤ (T : ℝ) * ((n : ℝ) * (T : ℝ) ^ v) :=
              mul_le_mul hcard hsq_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt hTpos)
        _ = (T : ℝ) * (n : ℝ) * (T : ℝ) ^ v := by ring
    have hnn : 0 ≤ ∑ t ∈ Finset.Icc (n + 1) T, |μ t - μ (t - j)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hsq_bound
  have hn_ub : (n : ℝ) ≤ (κ + 1) * (T : ℝ) ^ ((1 - v) / 2) := by
    have hlt : (n : ℝ) < κ * (T : ℝ) ^ ((1 - v) / 2) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hpow : (1 : ℝ) ≤ (T : ℝ) ^ ((1 - v) / 2) :=
      Real.one_le_rpow hT1 (by linarith [hv.2])
    linarith
  have hprod_le : (T : ℝ) * (n : ℝ) * (T : ℝ) ^ v ≤
      (κ + 1) * ((T : ℝ) ^ ((3 + v) / 4)) ^ 2 := by
    have hpow_eq : (T : ℝ) * (T : ℝ) ^ ((1 - v) / 2) * (T : ℝ) ^ v =
        ((T : ℝ) ^ ((3 + v) / 4)) ^ 2 := by
      rw [← Real.rpow_natCast ((T : ℝ) ^ ((3 + v) / 4)) 2,
        ← Real.rpow_mul (le_of_lt hTpos)]
      conv_lhs => arg 1; arg 1; rw [← Real.rpow_one (T : ℝ)]
      rw [← Real.rpow_add hTpos, ← Real.rpow_add hTpos]
      congr 1
      norm_num
      ring
    calc
      (T : ℝ) * (n : ℝ) * (T : ℝ) ^ v
          ≤ (T : ℝ) * ((κ + 1) * (T : ℝ) ^ ((1 - v) / 2)) * (T : ℝ) ^ v := by gcongr
      _ = (κ + 1) * ((T : ℝ) * (T : ℝ) ^ ((1 - v) / 2) * (T : ℝ) ^ v) := by ring
      _ = (κ + 1) * ((T : ℝ) ^ ((3 + v) / 4)) ^ 2 := by rw [hpow_eq]
  calc
    ∑ t ∈ Finset.Icc (n + 1) T,
        |(1 / (n : ℝ)) * ∑ s ∈ Finset.Ico (t - n) t, (μ s - μ t)|
        ≤ (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc 1 n,
            ∑ t ∈ Finset.Icc (n + 1) T, |μ t - μ (t - j)| := hstep1
    _ ≤ (1 / (n : ℝ)) * ∑ _j ∈ Finset.Icc 1 n, Real.sqrt ((T : ℝ) * (n : ℝ) * (T : ℝ) ^ v) := by
          gcongr with j hj
          exact hinner j hj
    _ = Real.sqrt ((T : ℝ) * (n : ℝ) * (T : ℝ) ^ v) := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          field_simp
    _ ≤ Real.sqrt ((κ + 1) * ((T : ℝ) ^ ((3 + v) / 4)) ^ 2) := Real.sqrt_le_sqrt hprod_le
    _ = Real.sqrt (κ + 1) * (T : ℝ) ^ ((3 + v) / 4) := by
          rw [Real.sqrt_mul (by linarith), Real.sqrt_sq (by positivity)]

/-! ### Part 2: Pointwise cost and regret bounds -/

private lemma clamp_mem_Icc {M : Model} (hM : M.Standing) (x : ℝ) :
    M.clamp x ∈ Set.Icc M.μmin M.μmax := by
  have hle : M.μmin ≤ M.μmax := hM.1
  simp only [Model.clamp, Set.mem_Icc]
  exact ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩

private lemma abs_clamp_sub_le {M : Model} {μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Icc M.μmin M.μmax) (x : ℝ) :
    |M.clamp x - μ₀| ≤ |x - μ₀| := by
  simp only [Model.clamp]
  rcases hμ₀ with ⟨hlo, hhi⟩
  rcases le_total x M.μmax with hxmax | hmaxx
  · rw [min_eq_right hxmax]
    rcases le_total M.μmin x with hminx | hxmin
    · rw [max_eq_right hminx]
    · rw [max_eq_left hxmin, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  · rw [min_eq_left hmaxx, max_eq_right (le_trans hlo hhi),
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

private lemma cost_nonneg (M : Model) (μ₀ b h q : ℝ) (hb : 0 ≤ b) (hh : 0 ≤ h) :
    0 ≤ M.cost μ₀ b h q := by
  unfold Model.cost
  exact integral_nonneg fun d => by positivity

private lemma opt_nonneg (M : Model) (μ₀ b h : ℝ) (hb : 0 ≤ b) (hh : 0 ≤ h) :
    0 ≤ M.opt μ₀ b h := by
  unfold Model.opt
  exact Real.iInf_nonneg fun q => cost_nonneg M μ₀ b h q.1 hb hh

private lemma opt_eq_cost_sel {M : Model} {sel : ℝ → ℝ → ℝ → ℝ} (hsel : M.IsArgminSelection sel)
    {μ₀ b h : ℝ} (hμ₀ : μ₀ ∈ Set.Icc M.μmin M.μmax) (hb : b ∈ Set.Icc 0 M.bmax)
    (hh : h ∈ Set.Icc 0 M.hmax) :
    M.opt μ₀ b h = M.cost μ₀ b h (sel μ₀ b h) := by
  have ⟨hmem, hmin⟩ := hsel.1 μ₀ hμ₀ b hb h hh
  have : Nonempty M.Q := ⟨⟨sel μ₀ b h, hmem⟩⟩
  have hbdd : BddBelow (Set.range fun q : M.Q => M.cost μ₀ b h q.1) :=
    ⟨0, by rintro _ ⟨q, rfl⟩; exact cost_nonneg M μ₀ b h q.1 hb.1 hh.1⟩
  apply le_antisymm
  · exact ciInf_le hbdd ⟨sel μ₀ b h, hmem⟩
  · exact le_ciInf fun q => hmin q.1 q.2

private lemma per_period_regret_nonneg {M : Model} {sel : ℝ → ℝ → ℝ → ℝ}
    (hsel : M.IsArgminSelection sel) {μ₀ b h q : ℝ} (hμ₀ : μ₀ ∈ Set.Icc M.μmin M.μmax)
    (hb : b ∈ Set.Icc 0 M.bmax) (hh : h ∈ Set.Icc 0 M.hmax) (hq : q ∈ M.Q) :
    0 ≤ M.cost μ₀ b h q - M.opt μ₀ b h := by
  rw [opt_eq_cost_sel hsel hμ₀ hb hh]
  linarith [(hsel.1 μ₀ hμ₀ b hb h hh).2 q hq]

private lemma per_period_regret_le_two_ell {M : Model} {ℓ : ℝ} (hM : M.Standing)
    (hℓ : M.LipschitzCost ℓ) {sel : ℝ → ℝ → ℝ → ℝ} (hsel : M.IsArgminSelection sel)
    {μ₀ b h : ℝ} (hμ₀ : μ₀ ∈ Set.Icc M.μmin M.μmax) (hb : b ∈ Set.Icc 0 M.bmax)
    (hh : h ∈ Set.Icc 0 M.hmax) (x : ℝ) :
    M.cost μ₀ b h (sel (M.clamp x) b h) - M.opt μ₀ b h ≤ 2 * ℓ * |x - μ₀| := by
  rw [opt_eq_cost_sel hsel hμ₀ hb hh]
  have hcx := clamp_mem_Icc hM x
  have ⟨hq1, hq1min⟩ := hsel.1 μ₀ hμ₀ b hb h hh
  have ⟨hq2, hq2min⟩ := hsel.1 (M.clamp x) hcx b hb h hh
  have hlem := NonstatNV.lemma_1 M ℓ hM hℓ b h hb hh μ₀ (M.clamp x) hμ₀ hcx
    (sel μ₀ b h) (sel (M.clamp x) b h) hq1 hq1min hq2 hq2min
  have hcl : |μ₀ - M.clamp x| ≤ |x - μ₀| := by
    rw [abs_sub_comm]
    exact abs_clamp_sub_le hμ₀ x
  have h2l : 0 ≤ 2 * ℓ := by linarith [hℓ.1]
  exact le_trans hlem (mul_le_mul_of_nonneg_left hcl h2l)

private noncomputable def costBound (M : Model) (ℓ : ℝ) : ℝ :=
  M.bmax * (∫ d, |d| ∂(M.D M.μmin : Measure ℝ)) +
    M.hmax * (M.Qmax + ∫ d, |d| ∂(M.D M.μmin : Measure ℝ)) +
    ℓ * (M.μmax - M.μmin) + 1

private lemma costBound_pos {M : Model} {ℓ : ℝ} (hM : M.Standing) (hℓ : M.LipschitzCost ℓ) :
    0 < costBound M ℓ := by
  unfold costBound
  have hQmax : 0 ≤ M.Qmax := by
    rcases hM.2.2.2.1 with ⟨q, hq⟩
    have := hM.2.2.2.2.1 hq
    exact le_trans this.1 this.2
  have hint_nn : 0 ≤ ∫ d, |d| ∂(M.D M.μmin : Measure ℝ) :=
    integral_nonneg fun d => abs_nonneg d
  have h1 : 0 ≤ M.bmax * ∫ d, |d| ∂(M.D M.μmin : Measure ℝ) :=
    mul_nonneg hM.2.1 hint_nn
  have h2 : 0 ≤ M.hmax * (M.Qmax + ∫ d, |d| ∂(M.D M.μmin : Measure ℝ)) :=
    mul_nonneg hM.2.2.1 (add_nonneg hQmax hint_nn)
  have h3 : 0 ≤ ℓ * (M.μmax - M.μmin) :=
    mul_nonneg hℓ.1 (sub_nonneg.mpr hM.1)
  linarith

private lemma per_period_regret_le_costBound {M : Model} {ℓ : ℝ} (hM : M.Standing)
    (hℓ : M.LipschitzCost ℓ) {μ₀ b h q : ℝ} (hμ₀ : μ₀ ∈ Set.Icc M.μmin M.μmax)
    (hb : b ∈ Set.Icc 0 M.bmax) (hh : h ∈ Set.Icc 0 M.hmax) (hq : q ∈ M.Q) :
    M.cost μ₀ b h q - M.opt μ₀ b h ≤ costBound M ℓ := by
  have hopt_nn : 0 ≤ M.opt μ₀ b h := opt_nonneg M μ₀ b h hb.1 hh.1
  have hμmin_mem : M.μmin ∈ Set.Icc M.μmin M.μmax := ⟨le_rfl, hM.1⟩
  have hlip := hℓ.2 b hb h hh q hq μ₀ hμ₀ M.μmin hμmin_mem
  have hcost_diff : M.cost μ₀ b h q ≤ M.cost M.μmin b h q + ℓ * (M.μmax - M.μmin) := by
    have h1 : M.cost μ₀ b h q - M.cost M.μmin b h q ≤ ℓ * |μ₀ - M.μmin| :=
      le_trans (le_abs_self _) hlip
    have h2 : |μ₀ - M.μmin| ≤ M.μmax - M.μmin := by
      rw [abs_of_nonneg (sub_nonneg.mpr hμ₀.1)]
      linarith [hμ₀.2]
    have h3 : ℓ * |μ₀ - M.μmin| ≤ ℓ * (M.μmax - M.μmin) :=
      mul_le_mul_of_nonneg_left h2 hℓ.1
    linarith
  have hqIcc : q ∈ Set.Icc 0 M.Qmax := hM.2.2.2.2.1 hq
  have hint_id : Integrable (fun d : ℝ => d) (M.D M.μmin : Measure ℝ) :=
    (hM.2.2.2.2.2 M.μmin hμmin_mem).1
  have hint_abs : Integrable (fun d : ℝ => |d|) (M.D M.μmin : Measure ℝ) := hint_id.abs
  have hpt : ∀ d : ℝ, b * max (d - q) 0 + h * max (q - d) 0 ≤
      M.bmax * |d| + M.hmax * (M.Qmax + |d|) := by
    intro d
    have h1 : max (d - q) 0 ≤ |d| := by
      apply max_le _ (abs_nonneg d)
      linarith [le_abs_self d, hqIcc.1]
    have h2 : max (q - d) 0 ≤ M.Qmax + |d| := by
      apply max_le _ (by linarith [hqIcc.1, hqIcc.2, abs_nonneg d])
      linarith [neg_le_abs d, hqIcc.2]
    have hm1 : b * max (d - q) 0 ≤ M.bmax * |d| :=
      mul_le_mul hb.2 h1 (le_max_right _ _) hM.2.1
    have hm2 : h * max (q - d) 0 ≤ M.hmax * (M.Qmax + |d|) :=
      mul_le_mul hh.2 h2 (le_max_right _ _) hM.2.2.1
    linarith
  have hint_t1 : Integrable (fun d : ℝ => M.bmax * |d|) (M.D M.μmin : Measure ℝ) :=
    hint_abs.const_mul M.bmax
  have hint_t2 : Integrable (fun d : ℝ => M.hmax * (M.Qmax + |d|)) (M.D M.μmin : Measure ℝ) :=
    ((integrable_const M.Qmax).add hint_abs).const_mul M.hmax
  have hint_rhs : Integrable (fun d : ℝ => M.bmax * |d| + M.hmax * (M.Qmax + |d|))
      (M.D M.μmin : Measure ℝ) := hint_t1.add hint_t2
  have hint_lhs : Integrable (fun d : ℝ => b * max (d - q) 0 + h * max (q - d) 0)
      (M.D M.μmin : Measure ℝ) := by
    refine hint_rhs.mono' (by fun_prop) (ae_of_all _ fun d => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := hb.1; have := hh.1; positivity)]
    exact hpt d
  have hcost_min : M.cost M.μmin b h q ≤
      M.bmax * (∫ d, |d| ∂(M.D M.μmin : Measure ℝ)) +
        M.hmax * (M.Qmax + ∫ d, |d| ∂(M.D M.μmin : Measure ℝ)) := by
    unfold Model.cost
    have hmono := integral_mono hint_lhs hint_rhs hpt
    rw [integral_add hint_t1 hint_t2, integral_const_mul, integral_const_mul,
        integral_add (integrable_const M.Qmax) hint_abs,
        integral_const, probReal_univ, one_smul] at hmono
    exact hmono
  unfold costBound
  linarith

/-! ### Part 3: Bad-event probability bound via Lemma 3 -/

private lemma isTailSubGaussian_noise {M : Model} {δ : ℝ} (_hδ : 0 < δ)
    (hnoise : M.NoiseMGFBound δ) {μ : ℕ → ℝ} {s : ℕ} (hμ : μ s ∈ Set.Icc M.μmin M.μmax) :
    IsTailSubGaussian ((M.demandLaw μ).map (fun ω => ω s - μ s)) δ := by
  intro x hx
  have hmp : MeasurePreserving (Function.eval s) (M.demandLaw μ) (M.D (μ s) : Measure ℝ) :=
    measurePreserving_eval_infinitePi (fun t => (M.D (μ t) : Measure ℝ)) s
  have hmap_eq : (M.demandLaw μ).map (fun ω => ω s - μ s) =
      ((M.D (μ s) : Measure ℝ)).map (fun d : ℝ => d - μ s) := by
    rw [← hmp.map_eq]
    change (M.demandLaw μ).map ((fun d : ℝ => d - μ s) ∘ (Function.eval s)) =
      ((M.demandLaw μ).map (Function.eval s)).map (fun d : ℝ => d - μ s)
    exact (Measure.map_map (by fun_prop : Measurable fun d : ℝ => d - μ s) (measurable_pi_apply s)).symm
  rw [hmap_eq, Measure.map_apply (by fun_prop : Measurable fun d : ℝ => d - μ s)
    (measurableSet_lt measurable_const continuous_abs.measurable)]
  have ⟨hint, hle2⟩ := hnoise (μ s) hμ
  have hsub : (fun d : ℝ => d - μ s) ⁻¹' {y : ℝ | x < |y|} ⊆
      {d : ℝ | Real.exp (x ^ 2 / δ ^ 2) ≤ Real.exp ((d - μ s) ^ 2 / δ ^ 2)} := by
    intro d hd
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hd ⊢
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (sq_nonneg δ)
    have hsq : x ^ 2 < |d - μ s| ^ 2 := sq_lt_sq' (by linarith [abs_nonneg (d - μ s)]) hd
    rw [sq_abs] at hsq
    exact le_of_lt hsq
  have hmarkov := mul_meas_ge_le_lintegral₀
    (by fun_prop : AEMeasurable (fun d : ℝ => ENNReal.ofReal (Real.exp ((d - μ s) ^ 2 / δ ^ 2)))
      (M.D (μ s) : Measure ℝ))
    (ENNReal.ofReal (Real.exp (x ^ 2 / δ ^ 2)))
  have hlint : ∫⁻ d, ENNReal.ofReal (Real.exp ((d - μ s) ^ 2 / δ ^ 2)) ∂(M.D (μ s) : Measure ℝ) ≤ 2 := by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun d => le_of_lt (Real.exp_pos _))]
    calc
      ENNReal.ofReal (∫ d, Real.exp ((d - μ s) ^ 2 / δ ^ 2) ∂(M.D (μ s) : Measure ℝ))
          ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal hle2
      _ = 2 := by norm_num
  have hmeas_le : (M.D (μ s) : Measure ℝ)
      {d : ℝ | ENNReal.ofReal (Real.exp (x ^ 2 / δ ^ 2)) ≤
        ENNReal.ofReal (Real.exp ((d - μ s) ^ 2 / δ ^ 2))} ≤
      ENNReal.ofReal (2 * Real.exp (-x ^ 2 / δ ^ 2)) := by
    have h1 : ENNReal.ofReal (Real.exp (x ^ 2 / δ ^ 2)) *
        (M.D (μ s) : Measure ℝ)
          {d : ℝ | ENNReal.ofReal (Real.exp (x ^ 2 / δ ^ 2)) ≤
            ENNReal.ofReal (Real.exp ((d - μ s) ^ 2 / δ ^ 2))} ≤ 2 :=
      le_trans hmarkov hlint
    have hne0 : ENNReal.ofReal (Real.exp (x ^ 2 / δ ^ 2)) ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
    have hneTop : ENNReal.ofReal (Real.exp (x ^ 2 / δ ^ 2)) ≠ ⊤ := ENNReal.ofReal_ne_top
    have h2 : (M.D (μ s) : Measure ℝ)
          {d : ℝ | ENNReal.ofReal (Real.exp (x ^ 2 / δ ^ 2)) ≤
            ENNReal.ofReal (Real.exp ((d - μ s) ^ 2 / δ ^ 2))} ≤
        2 / ENNReal.ofReal (Real.exp (x ^ 2 / δ ^ 2)) :=
      (ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hneTop)).mpr (by rwa [mul_comm])
    refine le_trans h2 ?_
    rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_eq_mul_inv, ← Real.exp_neg, neg_div]
  have hset_eq : {d : ℝ | Real.exp (x ^ 2 / δ ^ 2) ≤ Real.exp ((d - μ s) ^ 2 / δ ^ 2)} =
      {d : ℝ | ENNReal.ofReal (Real.exp (x ^ 2 / δ ^ 2)) ≤
        ENNReal.ofReal (Real.exp ((d - μ s) ^ 2 / δ ^ 2))} := by
    ext d
    simp only [Set.mem_ofPred_eq]
    exact (ENNReal.ofReal_le_ofReal_iff (le_of_lt (Real.exp_pos _))).symm
  exact le_trans (measure_mono (by rw [← hset_eq]; exact hsub)) hmeas_le

private lemma window_noise_tail_le {M : Model} {δ κ γ : ℝ} (hM : M.Standing)
    (hδ : 0 < δ) (hnoise : M.NoiseMGFBound δ) (hκ : 0 < κ) (hγ : 0 < γ)
    (hG1 : 288 * Real.exp 1 * δ ^ 2 ≤ κ * γ ^ 2)
    {T : ℕ} (hT : 2 ≤ T) {v : ℝ} {μ : ℕ → ℝ}
    (hμ : ∀ s ∈ Finset.Icc 1 T, μ s ∈ Set.Icc M.μmin M.μmax)
    {r : ℕ} (hr1 : windowSize T v κ + 1 ≤ r) (hr2 : r ≤ T) :
    (M.demandLaw μ)
      {ω | γ * Real.sqrt (Real.log T) * (T : ℝ) ^ ((v - 1) / 4) <
        |(1 / (windowSize T v κ : ℝ)) * ∑ s ∈ Finset.Ico (r - windowSize T v κ) r, (ω s - μ s)|} ≤
      ENNReal.ofReal (2 / (T : ℝ) ^ 2) := by
  set n := windowSize T v κ
  let P : Measure (ℕ → ℝ) := M.demandLaw μ
  have : IsProbabilityMeasure P := by dsimp only [P, Model.demandLaw]; infer_instance
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT1 : (1 : ℝ) < (T : ℝ) := by exact_mod_cast (show 1 < T by omega)
  have hlogT : 0 < Real.log (T : ℝ) := Real.log_pos hT1
  have hn_ge : κ * (T : ℝ) ^ ((1 - v) / 2) ≤ (n : ℝ) := Nat.le_ceil _
  have hn_pos_nat : 1 ≤ n := by
    have : 0 < n := Nat.ceil_pos.mpr (by positivity)
    omega
  let idx : Fin n → ℕ := fun i => r - n + i.1
  have hidx_inj : Function.Injective idx := by
    intro i j hij; ext; dsimp [idx] at hij; omega
  have hidx_mem : ∀ i : Fin n, idx i ∈ Finset.Icc 1 T := by
    intro i; simp only [Finset.mem_Icc, idx]; omega
  let ε : Fin n → (ℕ → ℝ) → ℝ := fun i ω => ω (idx i) - μ (idx i)
  have hmeas : ∀ i, Measurable (ε i) := fun i => (measurable_pi_apply (idx i)).sub_const _
  have hind : iIndepFun ε P := by
    have hpi : iIndepFun (fun s (ω : ℕ → ℝ) => ω s) P :=
      ProbabilityTheory.iIndepFun_infinitePi
        (P := fun s => (M.D (μ s) : Measure ℝ)) (X := fun _ x => x) (by fun_prop)
    exact (hpi.precomp hidx_inj).comp (fun i x => x - μ (idx i)) (fun i => measurable_id.sub_const _)
  have hmean : ∀ i, ∫ ω, ε i ω ∂P = 0 := by
    intro i
    have hmp : MeasurePreserving (Function.eval (idx i)) P (M.D (μ (idx i)) : Measure ℝ) :=
      measurePreserving_eval_infinitePi (fun s => (M.D (μ s) : Measure ℝ)) (idx i)
    have ⟨hint_d, hmean_d, _⟩ := hM.2.2.2.2.2 (μ (idx i)) (hμ (idx i) (hidx_mem i))
    have hcomp : ∫ ω, (ω (idx i) - μ (idx i)) ∂P =
        ∫ d, (d - μ (idx i)) ∂(M.D (μ (idx i)) : Measure ℝ) := by
      have h := MeasureTheory.integral_map (μ := P) (φ := Function.eval (idx i))
        (f := fun d : ℝ => d - μ (idx i))
        (measurable_pi_apply (idx i)).aemeasurable (by fun_prop)
      rw [hmp.map_eq] at h
      exact h.symm
    rw [show ∫ ω, ε i ω ∂P = ∫ ω, (ω (idx i) - μ (idx i)) ∂P from rfl, hcomp,
      integral_sub hint_d (integrable_const _), hmean_d, integral_const, probReal_univ, one_smul,
      sub_self]
  have htail : ∀ i, IsTailSubGaussian (P.map (ε i)) δ :=
    fun i => isTailSubGaussian_noise hδ hnoise (hμ (idx i) (hidx_mem i))
  have hsum_eq : ∀ ω : ℕ → ℝ,
      ∑ s ∈ Finset.Ico (r - n) r, (ω s - μ s) = ∑ i : Fin n, ε i ω := by
    intro ω
    have hsub : r - (r - n) = n := by omega
    rw [Finset.sum_Ico_eq_sum_range, hsub, ← Fin.sum_univ_eq_sum_range]
  let x : ℝ := γ * Real.sqrt (Real.log T) * (T : ℝ) ^ ((v - 1) / 4)
  have hx_nn : 0 ≤ x := by positivity
  have hlem3 := NonstatNV.lemma_3 P n hn_pos_nat δ hδ ε hmeas hind hmean htail x hx_nn
  have hset : {ω | x < |(1 / (n : ℝ)) * ∑ s ∈ Finset.Ico (r - n) r, (ω s - μ s)|} =
      {ω | x < |(1 / (n : ℝ)) * ∑ i : Fin n, ε i ω|} := by
    ext ω; simp [hsum_eq]
  rw [show {ω | γ * Real.sqrt (Real.log T) * (T : ℝ) ^ ((v - 1) / 4) <
      |(1 / (n : ℝ)) * ∑ s ∈ Finset.Ico (r - n) r, (ω s - μ s)|} =
      {ω | x < |(1 / (n : ℝ)) * ∑ i : Fin n, ε i ω|} from hset]
  refine le_trans hlem3 (ENNReal.ofReal_le_ofReal ?_)
  have hx2 : x ^ 2 = γ ^ 2 * Real.log (T : ℝ) * (T : ℝ) ^ ((v - 1) / 2) := by
    dsimp only [x]
    rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hlogT),
      ← Real.rpow_natCast ((T : ℝ) ^ ((v - 1) / 4)) 2, ← Real.rpow_mul (le_of_lt hTpos)]
    congr 2
    norm_num
    ring
  have hnx2 : κ * γ ^ 2 * Real.log (T : ℝ) ≤ (n : ℝ) * x ^ 2 := by
    rw [hx2]
    have hpow1 : (T : ℝ) ^ ((1 - v) / 2) * (T : ℝ) ^ ((v - 1) / 2) = 1 := by
      rw [← Real.rpow_add hTpos]
      have : (1 - v) / 2 + (v - 1) / 2 = 0 := by ring
      rw [this, Real.rpow_zero]
    calc
      κ * γ ^ 2 * Real.log (T : ℝ)
          = κ * (T : ℝ) ^ ((1 - v) / 2) * (γ ^ 2 * Real.log (T : ℝ) * (T : ℝ) ^ ((v - 1) / 2)) := by
            calc
              κ * γ ^ 2 * Real.log (T : ℝ)
                  = κ * γ ^ 2 * Real.log (T : ℝ) * 1 := by ring
              _ = κ * γ ^ 2 * Real.log (T : ℝ) *
                    ((T : ℝ) ^ ((1 - v) / 2) * (T : ℝ) ^ ((v - 1) / 2)) := by rw [hpow1]
              _ = κ * (T : ℝ) ^ ((1 - v) / 2) *
                    (γ ^ 2 * Real.log (T : ℝ) * (T : ℝ) ^ ((v - 1) / 2)) := by ring
      _ ≤ (n : ℝ) * (γ ^ 2 * Real.log (T : ℝ) * (T : ℝ) ^ ((v - 1) / 2)) :=
            mul_le_mul_of_nonneg_right hn_ge (by positivity)
  have hdenom : 0 < 144 * Real.exp 1 * δ ^ 2 := by positivity
  have hexp_arg : -((n : ℝ) * x ^ 2) / (144 * Real.exp 1 * δ ^ 2) ≤ -(2 * Real.log (T : ℝ)) := by
    rw [div_le_iff₀ hdenom]
    have h1 : 2 * Real.log (T : ℝ) * (144 * Real.exp 1 * δ ^ 2) ≤
        κ * γ ^ 2 * Real.log (T : ℝ) := by
      have : 2 * (144 * Real.exp 1 * δ ^ 2) ≤ κ * γ ^ 2 := by linarith
      nlinarith
    linarith
  have hexp_le : Real.exp (-((n : ℝ) * x ^ 2) / (144 * Real.exp 1 * δ ^ 2)) ≤
      1 / (T : ℝ) ^ 2 := by
    calc
      Real.exp (-((n : ℝ) * x ^ 2) / (144 * Real.exp 1 * δ ^ 2))
          ≤ Real.exp (-(2 * Real.log (T : ℝ))) := Real.exp_le_exp.mpr hexp_arg
      _ = (Real.exp (Real.log (T : ℝ)))⁻¹ ^ 2 := by
            rw [Real.exp_neg, show 2 * Real.log (T : ℝ) = (2 : ℕ) * Real.log (T : ℝ) by norm_num,
              Real.exp_nat_mul, inv_pow]
      _ = 1 / (T : ℝ) ^ 2 := by
            rw [Real.exp_log hTpos, inv_pow, one_div]
  have : 2 * (1 / (T : ℝ) ^ 2) = 2 / (T : ℝ) ^ 2 := by ring
  linarith

private lemma bad_event_measure_le {M : Model} {δ κ γ : ℝ} (hM : M.Standing)
    (hδ : 0 < δ) (hnoise : M.NoiseMGFBound δ) (hκ : 0 < κ) (hγ : 0 < γ)
    (hG1 : 288 * Real.exp 1 * δ ^ 2 ≤ κ * γ ^ 2)
    {T : ℕ} (hT : 2 ≤ T) {v : ℝ} {μ : ℕ → ℝ}
    (hμ : ∀ s ∈ Finset.Icc 1 T, μ s ∈ Set.Icc M.μmin M.μmax) :
    (M.demandLaw μ)
      {ω | γ * Real.sqrt (Real.log T) * (T : ℝ) ^ ((3 + v) / 4) <
        ∑ r ∈ Finset.Icc (windowSize T v κ + 1) T,
          |(1 / (windowSize T v κ : ℝ)) * ∑ s ∈ Finset.Ico (r - windowSize T v κ) r, (ω s - μ s)|} ≤
      ENNReal.ofReal (2 / (T : ℝ)) := by
  set n := windowSize T v κ
  let x : ℝ := γ * Real.sqrt (Real.log T) * (T : ℝ) ^ ((v - 1) / 4)
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hTx : (T : ℝ) * x = γ * Real.sqrt (Real.log T) * (T : ℝ) ^ ((3 + v) / 4) := by
    dsimp only [x]
    have hpow : (T : ℝ) * (T : ℝ) ^ ((v - 1) / 4) = (T : ℝ) ^ ((3 + v) / 4) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (T : ℝ)]
      rw [← Real.rpow_add hTpos]
      congr 1
      ring
    calc
      (T : ℝ) * (γ * Real.sqrt (Real.log T) * (T : ℝ) ^ ((v - 1) / 4))
          = γ * Real.sqrt (Real.log T) * ((T : ℝ) * (T : ℝ) ^ ((v - 1) / 4)) := by ring
      _ = γ * Real.sqrt (Real.log T) * (T : ℝ) ^ ((3 + v) / 4) := by rw [hpow]
  have hsub : {ω : ℕ → ℝ | γ * Real.sqrt (Real.log T) * (T : ℝ) ^ ((3 + v) / 4) <
        ∑ r ∈ Finset.Icc (n + 1) T, |(1 / (n : ℝ)) * ∑ s ∈ Finset.Ico (r - n) r, (ω s - μ s)|} ⊆
      ⋃ r ∈ Finset.Icc (n + 1) T,
        {ω : ℕ → ℝ | x < |(1 / (n : ℝ)) * ∑ s ∈ Finset.Ico (r - n) r, (ω s - μ s)|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] at hω ⊢
    by_contra hall
    push Not at hall
    have hsum_le : ∑ r ∈ Finset.Icc (n + 1) T,
        |(1 / (n : ℝ)) * ∑ s ∈ Finset.Ico (r - n) r, (ω s - μ s)| ≤
        ((Finset.Icc (n + 1) T).card : ℝ) * x := by
      calc
        ∑ r ∈ Finset.Icc (n + 1) T, |(1 / (n : ℝ)) * ∑ s ∈ Finset.Ico (r - n) r, (ω s - μ s)|
            ≤ ∑ _r ∈ Finset.Icc (n + 1) T, x := Finset.sum_le_sum hall
        _ = ((Finset.Icc (n + 1) T).card : ℝ) * x := by simp [nsmul_eq_mul]
    have hcard : ((Finset.Icc (n + 1) T).card : ℝ) ≤ (T : ℝ) := by
      have : (Finset.Icc (n + 1) T).card ≤ T := by rw [Nat.card_Icc]; omega
      exact_mod_cast this
    have hx_nn : 0 ≤ x := by positivity
    have hle : ((Finset.Icc (n + 1) T).card : ℝ) * x ≤ (T : ℝ) * x :=
      mul_le_mul_of_nonneg_right hcard hx_nn
    linarith
  calc
    (M.demandLaw μ)
        {ω : ℕ → ℝ | γ * Real.sqrt (Real.log T) * (T : ℝ) ^ ((3 + v) / 4) <
          ∑ r ∈ Finset.Icc (n + 1) T, |(1 / (n : ℝ)) * ∑ s ∈ Finset.Ico (r - n) r, (ω s - μ s)|}
        ≤ (M.demandLaw μ) (⋃ r ∈ Finset.Icc (n + 1) T,
            {ω : ℕ → ℝ | x < |(1 / (n : ℝ)) * ∑ s ∈ Finset.Ico (r - n) r, (ω s - μ s)|}) :=
          measure_mono hsub
    _ ≤ ∑ r ∈ Finset.Icc (n + 1) T,
          (M.demandLaw μ)
            {ω : ℕ → ℝ | x < |(1 / (n : ℝ)) * ∑ s ∈ Finset.Ico (r - n) r, (ω s - μ s)|} :=
          measure_biUnion_finset_le _ _
    _ ≤ ∑ _r ∈ Finset.Icc (n + 1) T, ENNReal.ofReal (2 / (T : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [Finset.mem_Icc] at hr
          exact window_noise_tail_le hM hδ hnoise hκ hγ hG1 hT hμ hr.1 hr.2
    _ = ((Finset.Icc (n + 1) T).card : ENNReal) * ENNReal.ofReal (2 / (T : ℝ) ^ 2) := by
          simp [nsmul_eq_mul]
    _ ≤ (T : ENNReal) * ENNReal.ofReal (2 / (T : ℝ) ^ 2) := by
          gcongr
          have : (Finset.Icc (n + 1) T).card ≤ T := by rw [Nat.card_Icc]; omega
          exact_mod_cast this
    _ = ENNReal.ofReal (2 / (T : ℝ)) := by
          rw [show (T : ENNReal) = ENNReal.ofReal (T : ℝ) by simp,
            ← ENNReal.ofReal_mul (le_of_lt hTpos)]
          congr 1
          have hTne : (T : ℝ) ≠ 0 := ne_of_gt hTpos
          field_simp

/-! ### Part 4: Helper algebraic identity for window mean decomposition -/

private lemma windowMean_sub_mean_le {n r : ℕ} (hn : 1 ≤ n) (hr : n + 1 ≤ r)
    (ω μ : ℕ → ℝ) :
    |windowMean n r ω - μ r| ≤
      |(1 / (n : ℝ)) * ∑ s ∈ Finset.Ico (r - n) r, (μ s - μ r)| +
        |(1 / (n : ℝ)) * ∑ s ∈ Finset.Ico (r - n) r, (ω s - μ s)| := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard : ((Finset.Ico (r - n) r).card : ℝ) = (n : ℝ) := by
    rw [Nat.card_Ico]
    have : r - (r - n) = n := by omega
    rw [this]
  have hsplit : windowMean n r ω - μ r =
      (1 / (n : ℝ)) * ∑ s ∈ Finset.Ico (r - n) r, (μ s - μ r) +
        (1 / (n : ℝ)) * ∑ s ∈ Finset.Ico (r - n) r, (ω s - μ s) := by
    unfold windowMean
    rw [← mul_add, ← Finset.sum_add_distrib]
    have hsum : ∑ s ∈ Finset.Ico (r - n) r, (μ s - μ r + (ω s - μ s)) =
        (∑ s ∈ Finset.Ico (r - n) r, ω s) - (n : ℝ) * μ r := by
      have : ∑ s ∈ Finset.Ico (r - n) r, (μ s - μ r + (ω s - μ s)) =
          ∑ s ∈ Finset.Ico (r - n) r, (ω s - μ r) :=
        Finset.sum_congr rfl fun s _ => by ring
      rw [this, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    rw [hsum]
    field_simp
  rw [hsplit]
  exact abs_add_le _ _

private lemma regret_le_on_G {M : Model} {ℓ κ γ : ℝ} (hM : M.Standing) (hℓ : M.LipschitzCost ℓ)
    (hκ : 0 < κ) (hγ : 0 < γ) {T : ℕ} (hT : 2 ≤ T) {v α : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (_hα : α ∈ Set.Icc (0 : ℝ) 1)
    {sel : ℝ → ℝ → ℝ → ℝ} (hsel : M.IsArgminSelection sel)
    {μ b h a : ℕ → ℝ} (hinst : M.IsInstance T μ b h) (hV : demandVariation μ T ≤ (T : ℝ) ^ v)
    (hpred : ∑ t ∈ Finset.Icc 1 T, |a t - μ t| ≤ (T : ℝ) ^ α)
    (ω : ℕ → ℝ)
    (hω : ∑ r ∈ Finset.Icc (windowSize T v κ + 1) T,
      |(1 / (windowSize T v κ : ℝ)) * ∑ s ∈ Finset.Ico (r - windowSize T v κ) r, (ω s - μ s)| ≤
      γ * Real.sqrt (Real.log T) * (T : ℝ) ^ ((3 + v) / 4)) :
    ∑ t ∈ Finset.Icc 1 T,
        (M.cost (μ t) (b t) (h t) (M.perpPolicy sel b h a T v κ γ t ω) -
          M.opt (μ t) (b t) (h t)) ≤
      max (2 * ℓ / Real.sqrt (Real.log 2))
        ((costBound M ℓ * (κ + 1) / Real.sqrt (Real.log 2) +
          2 * ℓ * (3 * γ + (Real.sqrt κ + 1 + 2 * Real.sqrt (κ + 1)) / Real.sqrt (Real.log 2))) /
          (Real.sqrt κ + 1 - Real.sqrt (κ + 1))) *
        Real.sqrt (Real.log T) * (T : ℝ) ^ min ((3 + v) / 4) α := by
  set n := windowSize T v κ
  let C0 : ℝ := costBound M ℓ
  have hC0 : 0 < C0 := costBound_pos hM hℓ
  let cκ : ℝ := Real.sqrt κ + 1 - Real.sqrt (κ + 1)
  have hcκ_pos : 0 < cκ := by
    have h1 : Real.sqrt (κ + 1) ^ 2 = κ + 1 := Real.sq_sqrt (by linarith)
    have h2 : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt (le_of_lt hκ)
    have h3 : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
    have h4 : 0 ≤ Real.sqrt (κ + 1) := Real.sqrt_nonneg _
    dsimp only [cκ]
    nlinarith
  have hcκ_le1 : cκ ≤ 1 := by
    have : Real.sqrt κ ≤ Real.sqrt (κ + 1) := Real.sqrt_le_sqrt (by linarith)
    linarith
  let L2 : ℝ := Real.sqrt (Real.log 2)
  have hL2_pos : 0 < L2 := Real.sqrt_pos.mpr (Real.log_pos (by norm_num))
  let A : ℝ := C0 * (κ + 1) / L2 +
    2 * ℓ * (3 * γ + (Real.sqrt κ + 1 + 2 * Real.sqrt (κ + 1)) / L2)
  have hA_nn : 0 ≤ A := by have hℓ0 := hℓ.1; positivity
  let B_good_coef : ℝ := max (2 * ℓ / L2) (A / cκ)
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
  have hT2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hsqrt_logT_ge : L2 ≤ Real.sqrt (Real.log (T : ℝ)) :=
    Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) hT2)
  have hsqrt_logT_pos : 0 < Real.sqrt (Real.log (T : ℝ)) := lt_of_lt_of_le hL2_pos hsqrt_logT_ge
  have hn_pos_nat : 1 ≤ n := by
    have : 0 < n := Nat.ceil_pos.mpr (by positivity)
    omega
  have hn_ub : (n : ℝ) ≤ (κ + 1) * (T : ℝ) ^ ((3 + v) / 4) := by
    have h1 : (n : ℝ) < κ * (T : ℝ) ^ ((1 - v) / 2) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ (T : ℝ) ^ ((1 - v) / 2) := Real.one_le_rpow hT1 (by linarith [hv.2])
    have h3 : (T : ℝ) ^ ((1 - v) / 2) ≤ (T : ℝ) ^ ((3 + v) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hT1 (by linarith [hv.1])
    nlinarith
  let q : ℕ → (ℕ → ℝ) → ℝ := M.perpPolicy sel b h a T v κ γ
  have hq_mem : ∀ t ∈ Finset.Icc 1 T, q t ω ∈ M.Q := by
    intro t ht
    have ⟨_, hb, hh⟩ := hinst t ht
    dsimp only [q, Model.perpPolicy]
    split_ifs
    · exact (hsel.1 _ (clamp_mem_Icc hM _) _ hb _ hh).1
    · exact (hsel.1 _ (clamp_mem_Icc hM _) _ hb _ hh).1
  have hdrift : ∑ r ∈ Finset.Icc (n + 1) T,
      |(1 / (n : ℝ)) * ∑ s ∈ Finset.Ico (r - n) r, (μ s - μ r)| ≤
      Real.sqrt (κ + 1) * (T : ℝ) ^ ((3 + v) / 4) :=
    drift_le_sqrt_add_one κ hκ T (by omega) v hv μ hV
  have hwin_err : ∑ r ∈ Finset.Icc (n + 1) T, |windowMean n r ω - μ r| ≤
      (γ * Real.sqrt (Real.log T) + Real.sqrt (κ + 1)) * (T : ℝ) ^ ((3 + v) / 4) := by
    have hsum_le : ∑ r ∈ Finset.Icc (n + 1) T, |windowMean n r ω - μ r| ≤
        (∑ r ∈ Finset.Icc (n + 1) T, |(1 / (n : ℝ)) * ∑ s ∈ Finset.Ico (r - n) r, (μ s - μ r)|) +
          ∑ r ∈ Finset.Icc (n + 1) T,
            |(1 / (n : ℝ)) * ∑ s ∈ Finset.Ico (r - n) r, (ω s - μ s)| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun r hr => ?_
      rw [Finset.mem_Icc] at hr
      exact windowMean_sub_mean_le hn_pos_nat hr.1 ω μ
    linarith
  have hA_bound : C0 * (κ + 1) * (T : ℝ) ^ ((3 + v) / 4) +
      2 * ℓ * ((3 * γ * Real.sqrt (Real.log T) + Real.sqrt κ + 1 + 2 * Real.sqrt (κ + 1)) *
        (T : ℝ) ^ ((3 + v) / 4)) ≤
      A * Real.sqrt (Real.log T) * (T : ℝ) ^ ((3 + v) / 4) := by
    have h1_le : (1 : ℝ) ≤ Real.sqrt (Real.log T) / L2 := (one_le_div hL2_pos).mpr hsqrt_logT_ge
    have hterm1 : C0 * (κ + 1) ≤ C0 * (κ + 1) / L2 * Real.sqrt (Real.log T) := by
      have hnn : 0 ≤ C0 * (κ + 1) := by positivity
      calc
        C0 * (κ + 1) = C0 * (κ + 1) * 1 := by ring
        _ ≤ C0 * (κ + 1) * (Real.sqrt (Real.log T) / L2) := mul_le_mul_of_nonneg_left h1_le hnn
        _ = C0 * (κ + 1) / L2 * Real.sqrt (Real.log T) := by ring
    have hterm2 : Real.sqrt κ + 1 + 2 * Real.sqrt (κ + 1) ≤
        (Real.sqrt κ + 1 + 2 * Real.sqrt (κ + 1)) / L2 * Real.sqrt (Real.log T) := by
      have hnn : 0 ≤ Real.sqrt κ + 1 + 2 * Real.sqrt (κ + 1) := by positivity
      calc
        Real.sqrt κ + 1 + 2 * Real.sqrt (κ + 1)
            = (Real.sqrt κ + 1 + 2 * Real.sqrt (κ + 1)) * 1 := by ring
        _ ≤ (Real.sqrt κ + 1 + 2 * Real.sqrt (κ + 1)) * (Real.sqrt (Real.log T) / L2) :=
              mul_le_mul_of_nonneg_left h1_le hnn
        _ = (Real.sqrt κ + 1 + 2 * Real.sqrt (κ + 1)) / L2 * Real.sqrt (Real.log T) := by ring
    have hcoef : C0 * (κ + 1) +
        2 * ℓ * (3 * γ * Real.sqrt (Real.log T) + Real.sqrt κ + 1 + 2 * Real.sqrt (κ + 1)) ≤
        A * Real.sqrt (Real.log T) := by
      have h2l : 0 ≤ 2 * ℓ := by linarith [hℓ.1]
      dsimp only [A]
      nlinarith
    have hT3v : 0 ≤ (T : ℝ) ^ ((3 + v) / 4) := by positivity
    calc
      C0 * (κ + 1) * (T : ℝ) ^ ((3 + v) / 4) +
          2 * ℓ * ((3 * γ * Real.sqrt (Real.log T) + Real.sqrt κ + 1 + 2 * Real.sqrt (κ + 1)) *
            (T : ℝ) ^ ((3 + v) / 4))
          = (C0 * (κ + 1) +
              2 * ℓ * (3 * γ * Real.sqrt (Real.log T) + Real.sqrt κ + 1 + 2 * Real.sqrt (κ + 1))) *
              (T : ℝ) ^ ((3 + v) / 4) := by ring
      _ ≤ A * Real.sqrt (Real.log T) * (T : ℝ) ^ ((3 + v) / 4) :=
            mul_le_mul_of_nonneg_right hcoef hT3v
  let FirePred : ℕ → Prop := fun s =>
    n + 1 ≤ s ∧ s ≤ T ∧
      (γ * Real.sqrt (Real.log T) + Real.sqrt κ + 1) * (T : ℝ) ^ ((3 + v) / 4) ≤
        ∑ r ∈ Finset.Icc (n + 1) s, |a r - windowMean n r ω|
  change ∑ t ∈ Finset.Icc 1 T, (M.cost (μ t) (b t) (h t) (q t ω) - M.opt (μ t) (b t) (h t)) ≤
    B_good_coef * Real.sqrt (Real.log T) * (T : ℝ) ^ min ((3 + v) / 4) α
  by_cases hfire : ∃ s, FirePred s
  · classical
    let τ : ℕ := Nat.find hfire
    have hτ : FirePred τ := Nat.find_spec hfire
    have hτ_min : ∀ s < τ, ¬ FirePred s := fun s hs => Nat.find_min hfire hs
    have hTa_ge : cκ * (T : ℝ) ^ ((3 + v) / 4) ≤ (T : ℝ) ^ α := by
      have hsub1 : Finset.Icc (n + 1) τ ⊆ Finset.Icc 1 T := by
        intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
      have hsub2 : Finset.Icc (n + 1) τ ⊆ Finset.Icc (n + 1) T := by
        intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
      have htri : ∑ r ∈ Finset.Icc (n + 1) τ, |a r - windowMean n r ω| ≤
          ∑ r ∈ Finset.Icc (n + 1) τ, |a r - μ r| +
            ∑ r ∈ Finset.Icc (n + 1) τ, |windowMean n r ω - μ r| := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun r _ => ?_
        have := abs_sub_le (a r) (μ r) (windowMean n r ω)
        rw [abs_sub_comm (μ r) (windowMean n r ω)] at this
        exact this
      have hsum_a : ∑ r ∈ Finset.Icc (n + 1) τ, |a r - μ r| ≤ (T : ℝ) ^ α :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ => abs_nonneg _)) hpred
      have hsum_w : ∑ r ∈ Finset.Icc (n + 1) τ, |windowMean n r ω - μ r| ≤
          (γ * Real.sqrt (Real.log T) + Real.sqrt (κ + 1)) * (T : ℝ) ^ ((3 + v) / 4) :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => abs_nonneg _)) hwin_err
      have hfire_τ := hτ.2.2
      dsimp only [cκ]
      linarith
    have hT3v_le_min : (T : ℝ) ^ ((3 + v) / 4) ≤ (1 / cκ) * (T : ℝ) ^ min ((3 + v) / 4) α := by
      rcases le_total ((3 + v) / 4) α with hle | hle
      · rw [min_eq_left hle]
        have h1 : (1 : ℝ) ≤ 1 / cκ := (one_le_div hcκ_pos).mpr hcκ_le1
        calc
          (T : ℝ) ^ ((3 + v) / 4) = 1 * (T : ℝ) ^ ((3 + v) / 4) := by ring
          _ ≤ (1 / cκ) * (T : ℝ) ^ ((3 + v) / 4) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
      · rw [min_eq_right hle, one_div, inv_mul_eq_div, le_div_iff₀ hcκ_pos, mul_comm]
        exact hTa_ge
    have hsplit : ∑ t ∈ Finset.Icc 1 T, (M.cost (μ t) (b t) (h t) (q t ω) - M.opt (μ t) (b t) (h t)) =
        (∑ t ∈ Finset.Icc 1 n, (M.cost (μ t) (b t) (h t) (q t ω) - M.opt (μ t) (b t) (h t))) +
        (∑ t ∈ Finset.Icc (n + 1) (τ - 1), (M.cost (μ t) (b t) (h t) (q t ω) - M.opt (μ t) (b t) (h t))) +
        (∑ t ∈ Finset.Icc τ T, (M.cost (μ t) (b t) (h t) (q t ω) - M.opt (μ t) (b t) (h t))) := by
      have hpart1 : Finset.Icc 1 T = Finset.Icc 1 (τ - 1) ∪ Finset.Icc τ T := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj1 : Disjoint (Finset.Icc 1 (τ - 1)) (Finset.Icc τ T) := by
        rw [Finset.disjoint_left]; intro t h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      have hpart2 : Finset.Icc 1 (τ - 1) = Finset.Icc 1 n ∪ Finset.Icc (n + 1) (τ - 1) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj2 : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) (τ - 1)) := by
        rw [Finset.disjoint_left]; intro t h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hpart1, Finset.sum_union hdisj1, hpart2, Finset.sum_union hdisj2]
    have hpiece1 : ∑ t ∈ Finset.Icc 1 n,
        (M.cost (μ t) (b t) (h t) (q t ω) - M.opt (μ t) (b t) (h t)) ≤
        C0 * (κ + 1) * (T : ℝ) ^ ((3 + v) / 4) := by
      calc
        ∑ t ∈ Finset.Icc 1 n, (M.cost (μ t) (b t) (h t) (q t ω) - M.opt (μ t) (b t) (h t))
            ≤ ∑ _t ∈ Finset.Icc 1 n, C0 := by
              refine Finset.sum_le_sum fun t ht => ?_
              have htT : t ∈ Finset.Icc 1 T := by simp only [Finset.mem_Icc] at ht ⊢; omega
              have ⟨hμt, hb, hh⟩ := hinst t htT
              exact per_period_regret_le_costBound hM hℓ hμt hb hh (hq_mem t htT)
        _ = C0 * (n : ℝ) := by
              simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
        _ ≤ C0 * ((κ + 1) * (T : ℝ) ^ ((3 + v) / 4)) := mul_le_mul_of_nonneg_left hn_ub (le_of_lt hC0)
        _ = C0 * (κ + 1) * (T : ℝ) ^ ((3 + v) / 4) := by ring
    have hpiece2 : ∑ t ∈ Finset.Icc (n + 1) (τ - 1),
        (M.cost (μ t) (b t) (h t) (q t ω) - M.opt (μ t) (b t) (h t)) ≤
        2 * ℓ * ((2 * γ * Real.sqrt (Real.log T) + Real.sqrt κ + 1 + Real.sqrt (κ + 1)) *
          (T : ℝ) ^ ((3 + v) / 4)) := by
      have hstep : ∑ t ∈ Finset.Icc (n + 1) (τ - 1),
          (M.cost (μ t) (b t) (h t) (q t ω) - M.opt (μ t) (b t) (h t)) ≤
          2 * ℓ * ∑ t ∈ Finset.Icc (n + 1) (τ - 1), |a t - μ t| := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun t ht => ?_
        have ht' := Finset.mem_Icc.mp ht
        have htT : t ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have ⟨hμt, hb, hh⟩ := hinst t htT
        have hno : ¬ ∃ s, n + 1 ≤ s ∧ s ≤ t ∧ s ≤ T ∧
            (γ * Real.sqrt (Real.log T) + Real.sqrt κ + 1) * (T : ℝ) ^ ((3 + v) / 4) ≤
              ∑ r ∈ Finset.Icc (n + 1) s, |a r - windowMean n r ω| := by
          rintro ⟨s, hs1, hst, hsT, hsum⟩
          exact hτ_min s (by omega) ⟨hs1, hsT, hsum⟩
        have hq_eq : q t ω = sel (M.clamp (a t)) (b t) (h t) := by
          dsimp only [q, Model.perpPolicy]
          exact if_neg hno
        rw [hq_eq]
        exact per_period_regret_le_two_ell hM hℓ hsel hμt hb hh (a t)
      have hdiff_le : ∑ t ∈ Finset.Icc (n + 1) (τ - 1), |a t - windowMean n t ω| ≤
          (γ * Real.sqrt (Real.log T) + Real.sqrt κ + 1) * (T : ℝ) ^ ((3 + v) / 4) := by
        by_cases hne : n + 1 ≤ τ - 1
        · have hnf := hτ_min (τ - 1) (by omega)
          dsimp only [FirePred] at hnf
          push Not at hnf
          exact le_of_lt (hnf hne (by omega))
        · have hempty : Finset.Icc (n + 1) (τ - 1) = ∅ := by
            ext r; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
          rw [hempty, Finset.sum_empty]
          positivity
      have hwin_sub : ∑ t ∈ Finset.Icc (n + 1) (τ - 1), |windowMean n t ω - μ t| ≤
          (γ * Real.sqrt (Real.log T) + Real.sqrt (κ + 1)) * (T : ℝ) ^ ((3 + v) / 4) := by
        have hsub : Finset.Icc (n + 1) (τ - 1) ⊆ Finset.Icc (n + 1) T := by
          intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)) hwin_err
      have htri : ∑ t ∈ Finset.Icc (n + 1) (τ - 1), |a t - μ t| ≤
          ∑ t ∈ Finset.Icc (n + 1) (τ - 1), |a t - windowMean n t ω| +
            ∑ t ∈ Finset.Icc (n + 1) (τ - 1), |windowMean n t ω - μ t| := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun t _ => abs_sub_le (a t) (windowMean n t ω) (μ t)
      have h2l : 0 ≤ 2 * ℓ := by linarith [hℓ.1]
      refine le_trans hstep (mul_le_mul_of_nonneg_left ?_ h2l)
      linarith
    have hpiece3 : ∑ t ∈ Finset.Icc τ T,
        (M.cost (μ t) (b t) (h t) (q t ω) - M.opt (μ t) (b t) (h t)) ≤
        2 * ℓ * ((γ * Real.sqrt (Real.log T) + Real.sqrt (κ + 1)) * (T : ℝ) ^ ((3 + v) / 4)) := by
      have hstep : ∑ t ∈ Finset.Icc τ T,
          (M.cost (μ t) (b t) (h t) (q t ω) - M.opt (μ t) (b t) (h t)) ≤
          2 * ℓ * ∑ t ∈ Finset.Icc τ T, |windowMean n t ω - μ t| := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun t ht => ?_
        have ht' := Finset.mem_Icc.mp ht
        have htT : t ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, ht'.2⟩
        have ⟨hμt, hb, hh⟩ := hinst t htT
        have hyes : ∃ s, n + 1 ≤ s ∧ s ≤ t ∧ s ≤ T ∧
            (γ * Real.sqrt (Real.log T) + Real.sqrt κ + 1) * (T : ℝ) ^ ((3 + v) / 4) ≤
              ∑ r ∈ Finset.Icc (n + 1) s, |a r - windowMean n r ω| :=
          ⟨τ, hτ.1, ht'.1, hτ.2.1, hτ.2.2⟩
        have hq_eq : q t ω = sel (M.clamp (windowMean n t ω)) (b t) (h t) := by
          dsimp only [q, Model.perpPolicy]
          exact if_pos hyes
        rw [hq_eq]
        exact per_period_regret_le_two_ell hM hℓ hsel hμt hb hh (windowMean n t ω)
      have hsub : Finset.Icc τ T ⊆ Finset.Icc (n + 1) T := by
        intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
      have h2l : 0 ≤ 2 * ℓ := by linarith [hℓ.1]
      refine le_trans hstep (mul_le_mul_of_nonneg_left ?_ h2l)
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)) hwin_err
    have hreg_A : ∑ t ∈ Finset.Icc 1 T,
        (M.cost (μ t) (b t) (h t) (q t ω) - M.opt (μ t) (b t) (h t)) ≤
        A * Real.sqrt (Real.log T) * (T : ℝ) ^ ((3 + v) / 4) := by
      rw [hsplit]; linarith
    calc
      ∑ t ∈ Finset.Icc 1 T, (M.cost (μ t) (b t) (h t) (q t ω) - M.opt (μ t) (b t) (h t))
          ≤ A * Real.sqrt (Real.log T) * (T : ℝ) ^ ((3 + v) / 4) := hreg_A
      _ ≤ A * Real.sqrt (Real.log T) * ((1 / cκ) * (T : ℝ) ^ min ((3 + v) / 4) α) :=
            mul_le_mul_of_nonneg_left hT3v_le_min (by positivity)
      _ = (A / cκ) * Real.sqrt (Real.log T) * (T : ℝ) ^ min ((3 + v) / 4) α := by ring
      _ ≤ B_good_coef * Real.sqrt (Real.log T) * (T : ℝ) ^ min ((3 + v) / 4) α := by
            have hle : A / cκ ≤ B_good_coef := le_max_right _ _
            gcongr
  · have hq_pred : ∀ t ∈ Finset.Icc 1 T, q t ω = sel (M.clamp (a t)) (b t) (h t) := by
      intro t ht
      have hno : ¬ ∃ s, n + 1 ≤ s ∧ s ≤ t ∧ s ≤ T ∧
          (γ * Real.sqrt (Real.log T) + Real.sqrt κ + 1) * (T : ℝ) ^ ((3 + v) / 4) ≤
            ∑ r ∈ Finset.Icc (n + 1) s, |a r - windowMean n r ω| := by
        rintro ⟨s, hs1, _, hsT, hsum⟩
        exact hfire ⟨s, hs1, hsT, hsum⟩
      dsimp only [q, Model.perpPolicy]
      exact if_neg hno
    rcases le_total α ((3 + v) / 4) with hle | hle
    · have hreg_alpha : ∑ t ∈ Finset.Icc 1 T,
          (M.cost (μ t) (b t) (h t) (q t ω) - M.opt (μ t) (b t) (h t)) ≤ 2 * ℓ * (T : ℝ) ^ α := by
        calc
          ∑ t ∈ Finset.Icc 1 T, (M.cost (μ t) (b t) (h t) (q t ω) - M.opt (μ t) (b t) (h t))
              ≤ ∑ t ∈ Finset.Icc 1 T, 2 * ℓ * |a t - μ t| := by
                refine Finset.sum_le_sum fun t ht => ?_
                have ⟨hμt, hb, hh⟩ := hinst t ht
                rw [hq_pred t ht]
                exact per_period_regret_le_two_ell hM hℓ hsel hμt hb hh (a t)
          _ = 2 * ℓ * ∑ t ∈ Finset.Icc 1 T, |a t - μ t| := by rw [← Finset.mul_sum]
          _ ≤ 2 * ℓ * (T : ℝ) ^ α := mul_le_mul_of_nonneg_left hpred (by linarith [hℓ.1])
      have h1_le : (1 : ℝ) ≤ Real.sqrt (Real.log T) / L2 := (one_le_div hL2_pos).mpr hsqrt_logT_ge
      calc
        ∑ t ∈ Finset.Icc 1 T, (M.cost (μ t) (b t) (h t) (q t ω) - M.opt (μ t) (b t) (h t))
            ≤ 2 * ℓ * (T : ℝ) ^ α := hreg_alpha
        _ = 2 * ℓ * 1 * (T : ℝ) ^ min ((3 + v) / 4) α := by rw [min_eq_right hle]; ring
        _ ≤ 2 * ℓ * (Real.sqrt (Real.log T) / L2) * (T : ℝ) ^ min ((3 + v) / 4) α := by
              have h2l : 0 ≤ 2 * ℓ := by linarith [hℓ.1]
              gcongr
        _ = (2 * ℓ / L2) * Real.sqrt (Real.log T) * (T : ℝ) ^ min ((3 + v) / 4) α := by ring
        _ ≤ B_good_coef * Real.sqrt (Real.log T) * (T : ℝ) ^ min ((3 + v) / 4) α := by
              have hle' : 2 * ℓ / L2 ≤ B_good_coef := le_max_left _ _
              gcongr
    · have hsplit : ∑ t ∈ Finset.Icc 1 T,
          (M.cost (μ t) (b t) (h t) (q t ω) - M.opt (μ t) (b t) (h t)) =
          (∑ t ∈ Finset.Icc 1 (min n T),
            (M.cost (μ t) (b t) (h t) (q t ω) - M.opt (μ t) (b t) (h t))) +
          (∑ t ∈ Finset.Icc (n + 1) T,
            (M.cost (μ t) (b t) (h t) (q t ω) - M.opt (μ t) (b t) (h t))) := by
        have hpart : Finset.Icc 1 T = Finset.Icc 1 (min n T) ∪ Finset.Icc (n + 1) T := by
          ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 1 (min n T)) (Finset.Icc (n + 1) T) := by
          rw [Finset.disjoint_left]; intro t h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        rw [hpart, Finset.sum_union hdisj]
      have hpart1 : ∑ t ∈ Finset.Icc 1 (min n T),
          (M.cost (μ t) (b t) (h t) (q t ω) - M.opt (μ t) (b t) (h t)) ≤
          C0 * (κ + 1) * (T : ℝ) ^ ((3 + v) / 4) := by
        calc
          ∑ t ∈ Finset.Icc 1 (min n T),
              (M.cost (μ t) (b t) (h t) (q t ω) - M.opt (μ t) (b t) (h t))
              ≤ ∑ _t ∈ Finset.Icc 1 (min n T), C0 := by
                refine Finset.sum_le_sum fun t ht => ?_
                have htT : t ∈ Finset.Icc 1 T := by simp only [Finset.mem_Icc] at ht ⊢; omega
                have ⟨hμt, hb, hh⟩ := hinst t htT
                exact per_period_regret_le_costBound hM hℓ hμt hb hh (hq_mem t htT)
          _ = C0 * ((min n T : ℕ) : ℝ) := by
                simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
          _ ≤ C0 * (n : ℝ) := by gcongr; exact_mod_cast Nat.min_le_left n T
          _ ≤ C0 * ((κ + 1) * (T : ℝ) ^ ((3 + v) / 4)) :=
                mul_le_mul_of_nonneg_left hn_ub (le_of_lt hC0)
          _ = C0 * (κ + 1) * (T : ℝ) ^ ((3 + v) / 4) := by ring
      have hpart2 : ∑ t ∈ Finset.Icc (n + 1) T,
          (M.cost (μ t) (b t) (h t) (q t ω) - M.opt (μ t) (b t) (h t)) ≤
          2 * ℓ * ((2 * γ * Real.sqrt (Real.log T) + Real.sqrt κ + 1 + Real.sqrt (κ + 1)) *
            (T : ℝ) ^ ((3 + v) / 4)) := by
        have hstep : ∑ t ∈ Finset.Icc (n + 1) T,
            (M.cost (μ t) (b t) (h t) (q t ω) - M.opt (μ t) (b t) (h t)) ≤
            2 * ℓ * ∑ t ∈ Finset.Icc (n + 1) T, |a t - μ t| := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun t ht => ?_
          have htT : t ∈ Finset.Icc 1 T := by simp only [Finset.mem_Icc] at ht ⊢; omega
          have ⟨hμt, hb, hh⟩ := hinst t htT
          rw [hq_pred t htT]
          exact per_period_regret_le_two_ell hM hℓ hsel hμt hb hh (a t)
        have hdiff_le : ∑ t ∈ Finset.Icc (n + 1) T, |a t - windowMean n t ω| ≤
            (γ * Real.sqrt (Real.log T) + Real.sqrt κ + 1) * (T : ℝ) ^ ((3 + v) / 4) := by
          by_cases hne : n + 1 ≤ T
          · have hnf : ¬ FirePred T := fun h => hfire ⟨T, h⟩
            dsimp only [FirePred] at hnf
            push Not at hnf
            exact le_of_lt (hnf hne le_rfl)
          · have hempty : Finset.Icc (n + 1) T = ∅ := by
              ext r; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
            rw [hempty, Finset.sum_empty]
            positivity
        have htri : ∑ t ∈ Finset.Icc (n + 1) T, |a t - μ t| ≤
            ∑ t ∈ Finset.Icc (n + 1) T, |a t - windowMean n t ω| +
              ∑ t ∈ Finset.Icc (n + 1) T, |windowMean n t ω - μ t| := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun t _ => abs_sub_le (a t) (windowMean n t ω) (μ t)
        have h2l : 0 ≤ 2 * ℓ := by linarith [hℓ.1]
        refine le_trans hstep (mul_le_mul_of_nonneg_left ?_ h2l)
        linarith
      have hreg_A : ∑ t ∈ Finset.Icc 1 T,
          (M.cost (μ t) (b t) (h t) (q t ω) - M.opt (μ t) (b t) (h t)) ≤
          A * Real.sqrt (Real.log T) * (T : ℝ) ^ ((3 + v) / 4) := by
        have h2l : 0 ≤ 2 * ℓ := by linarith [hℓ.1]
        have hnonneg_extra : 0 ≤ 2 * ℓ * ((γ * Real.sqrt (Real.log T) + Real.sqrt (κ + 1)) *
            (T : ℝ) ^ ((3 + v) / 4)) := by positivity
        rw [hsplit]
        linarith
      have hA_le_Bg : A ≤ B_good_coef := by
        have h1 : A ≤ A / cκ := (le_div_iff₀ hcκ_pos).mpr (by nlinarith)
        exact le_trans h1 (le_max_right _ _)
      calc
        ∑ t ∈ Finset.Icc 1 T, (M.cost (μ t) (b t) (h t) (q t ω) - M.opt (μ t) (b t) (h t))
            ≤ A * Real.sqrt (Real.log T) * (T : ℝ) ^ ((3 + v) / 4) := hreg_A
        _ = A * Real.sqrt (Real.log T) * (T : ℝ) ^ min ((3 + v) / 4) α := by rw [min_eq_left hle]
        _ ≤ B_good_coef * Real.sqrt (Real.log T) * (T : ℝ) ^ min ((3 + v) / 4) α := by gcongr

end SolNonstatNVTheorem2

theorem solution (M : Model) (ℓ δ : ℝ) (hM : M.Standing) (hℓ : M.LipschitzCost ℓ)
    (hδ : 0 < δ) (hnoise : M.NoiseMGFBound δ) (κ γ : ℝ) (hκ : 0 < κ) (hγ : 0 < γ)
    (hG1 : 288 * Real.exp 1 * δ ^ 2 ≤ κ * γ ^ 2) :
    ∃ C : ℝ, ∀ T : ℕ, 2 ≤ T → ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ∀ sel : ℝ → ℝ → ℝ → ℝ, M.IsArgminSelection sel →
      ∀ μ b h a : ℕ → ℝ, M.IsInstance T μ b h → demandVariation μ T ≤ (T : ℝ) ^ v →
        ∑ t ∈ Finset.Icc 1 T, |a t - μ t| ≤ (T : ℝ) ^ α →
          M.intervalRegret μ b h (M.perpPolicy sel b h a T v κ γ) 1 T ≤
            C * Real.sqrt (Real.log T) * (T : ℝ) ^ min ((3 + v) / 4) α := by
  let C0 : ℝ := SolNonstatNVTheorem2.costBound M ℓ
  have hC0 : 0 < C0 := SolNonstatNVTheorem2.costBound_pos hM hℓ
  let cκ : ℝ := Real.sqrt κ + 1 - Real.sqrt (κ + 1)
  have hcκ_pos : 0 < cκ := by
    have h1 : Real.sqrt (κ + 1) ^ 2 = κ + 1 := Real.sq_sqrt (by linarith)
    have h2 : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt (le_of_lt hκ)
    have h3 : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
    have h4 : 0 ≤ Real.sqrt (κ + 1) := Real.sqrt_nonneg _
    dsimp only [cκ]
    nlinarith
  let L2 : ℝ := Real.sqrt (Real.log 2)
  have hL2_pos : 0 < L2 := Real.sqrt_pos.mpr (Real.log_pos (by norm_num))
  let A : ℝ := C0 * (κ + 1) / L2 +
    2 * ℓ * (3 * γ + (Real.sqrt κ + 1 + 2 * Real.sqrt (κ + 1)) / L2)
  let B_good_coef : ℝ := max (2 * ℓ / L2) (A / cκ)
  have hBg_nn : 0 ≤ B_good_coef := le_trans (by have := hℓ.1; positivity) (le_max_left _ _)
  let C : ℝ := B_good_coef + 2 * C0 / L2
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨C, ?_⟩
  intro T hT v hv α hα sel hsel μ b h a hinst hV hpred
  set n := windowSize T v κ
  let P : Measure (ℕ → ℝ) := M.demandLaw μ
  have : IsProbabilityMeasure P := by dsimp only [P, Model.demandLaw]; infer_instance
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
  have hT2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hsqrt_logT_ge : L2 ≤ Real.sqrt (Real.log (T : ℝ)) :=
    Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) hT2)
  have hsqrt_logT_pos : 0 < Real.sqrt (Real.log (T : ℝ)) := lt_of_lt_of_le hL2_pos hsqrt_logT_ge
  have hmin_nn : 0 ≤ min ((3 + v) / 4) α := le_min (by linarith [hv.1]) hα.1
  have hTmin_ge1 : (1 : ℝ) ≤ (T : ℝ) ^ min ((3 + v) / 4) α := Real.one_le_rpow hT1 hmin_nn
  let q : ℕ → (ℕ → ℝ) → ℝ := M.perpPolicy sel b h a T v κ γ
  let reg : (ℕ → ℝ) → ℝ := fun ω =>
    ∑ t ∈ Finset.Icc 1 T, (M.cost (μ t) (b t) (h t) (q t ω) - M.opt (μ t) (b t) (h t))
  change ∫ ω, reg ω ∂P ≤ C * Real.sqrt (Real.log T) * (T : ℝ) ^ min ((3 + v) / 4) α
  by_cases hreg_int : Integrable reg P
  swap
  · rw [integral_undef hreg_int]
    positivity
  have hq_mem : ∀ t ∈ Finset.Icc 1 T, ∀ ω, q t ω ∈ M.Q := by
    intro t ht ω
    have ⟨_, hb, hh⟩ := hinst t ht
    dsimp only [q, Model.perpPolicy]
    split_ifs
    · exact (hsel.1 _ (SolNonstatNVTheorem2.clamp_mem_Icc hM _) _ hb _ hh).1
    · exact (hsel.1 _ (SolNonstatNVTheorem2.clamp_mem_Icc hM _) _ hb _ hh).1
  have hreg_le_C0T : ∀ ω, reg ω ≤ C0 * (T : ℝ) := by
    intro ω
    calc
      reg ω ≤ ∑ _t ∈ Finset.Icc 1 T, C0 := by
            refine Finset.sum_le_sum fun t ht => ?_
            have ⟨hμt, hb, hh⟩ := hinst t ht
            exact SolNonstatNVTheorem2.per_period_regret_le_costBound hM hℓ hμt hb hh (hq_mem t ht ω)
      _ = C0 * (T : ℝ) := by
            simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            ring
  let noiseSum : (ℕ → ℝ) → ℝ := fun ω =>
    ∑ r ∈ Finset.Icc (n + 1) T,
      |(1 / (n : ℝ)) * ∑ s ∈ Finset.Ico (r - n) r, (ω s - μ s)|
  let G : Set (ℕ → ℝ) := {ω | noiseSum ω ≤ γ * Real.sqrt (Real.log T) * (T : ℝ) ^ ((3 + v) / 4)}
  have hnoise_meas : Measurable noiseSum := by
    dsimp only [noiseSum]
    refine Finset.measurable_sum _ fun r _ => ?_
    have hinner : Measurable fun ω : ℕ → ℝ => ∑ s ∈ Finset.Ico (r - n) r, (ω s - μ s) :=
      Finset.measurable_sum _ fun s _ => (measurable_pi_apply s).sub_const _
    exact ((hinner.const_mul (1 / (n : ℝ))).abs)
  have hG_meas : MeasurableSet G := measurableSet_le hnoise_meas measurable_const
  have hGc_meas : P Gᶜ ≤ ENNReal.ofReal (2 / (T : ℝ)) := by
    have hGc_eq : Gᶜ = {ω | γ * Real.sqrt (Real.log T) * (T : ℝ) ^ ((3 + v) / 4) < noiseSum ω} := by
      ext ω; simp [G]
    rw [hGc_eq]
    exact SolNonstatNVTheorem2.bad_event_measure_le hM hδ hnoise hκ hγ hG1 hT
      (fun s hs => (hinst s hs).1)
  let B_good : ℝ := B_good_coef * Real.sqrt (Real.log T) * (T : ℝ) ^ min ((3 + v) / 4) α
  have hBg_pos_val : 0 ≤ B_good := by positivity
  have hreg_on_G : ∀ ω ∈ G, reg ω ≤ B_good := fun ω hω =>
    SolNonstatNVTheorem2.regret_le_on_G hM hℓ hκ hγ hT hv hα hsel hinst hV hpred ω hω
  let dom : (ℕ → ℝ) → ℝ := fun ω =>
    G.indicator (fun _ => B_good) ω + Gᶜ.indicator (fun _ => C0 * (T : ℝ)) ω
  have hdom_int : Integrable dom P :=
    ((integrable_const B_good).indicator hG_meas).add
      ((integrable_const (C0 * (T : ℝ))).indicator hG_meas.compl)
  have hreg_le_dom : ∀ ω, reg ω ≤ dom ω := by
    intro ω
    dsimp only [dom]
    by_cases hω : ω ∈ G
    · rw [Set.indicator_of_mem hω, Set.indicator_of_notMem (by simpa using hω), add_zero]
      exact hreg_on_G ω hω
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_mem hω, zero_add]
      exact hreg_le_C0T ω
  have hint_le : ∫ ω, reg ω ∂P ≤ ∫ ω, dom ω ∂P := integral_mono hreg_int hdom_int hreg_le_dom
  have hdom_eval : ∫ ω, dom ω ∂P = P.real G * B_good + P.real Gᶜ * (C0 * (T : ℝ)) := by
    dsimp only [dom]
    rw [integral_add ((integrable_const B_good).indicator hG_meas)
          ((integrable_const (C0 * (T : ℝ))).indicator hG_meas.compl),
        integral_indicator_const _ hG_meas, integral_indicator_const _ hG_meas.compl]
    simp [smul_eq_mul]
  have hPG_le1 : P.real G ≤ 1 := by
    rw [Measure.real_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := P) (s := G))
  have hPGc_le : P.real Gᶜ ≤ 2 / (T : ℝ) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hGc_meas
  have hC0_term : 2 * C0 ≤ (2 * C0 / L2) * Real.sqrt (Real.log T) * (T : ℝ) ^ min ((3 + v) / 4) α := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (Real.log T) / L2 := (one_le_div hL2_pos).mpr hsqrt_logT_ge
    have h2 : (1 : ℝ) ≤ (Real.sqrt (Real.log T) / L2) * (T : ℝ) ^ min ((3 + v) / 4) α := by
      calc
        (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (Real.sqrt (Real.log T) / L2) * (T : ℝ) ^ min ((3 + v) / 4) α :=
              mul_le_mul h1 hTmin_ge1 zero_le_one (by positivity)
    calc
      2 * C0 = 2 * C0 * 1 := by ring
      _ ≤ 2 * C0 * ((Real.sqrt (Real.log T) / L2) * (T : ℝ) ^ min ((3 + v) / 4) α) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2 * C0 / L2) * Real.sqrt (Real.log T) * (T : ℝ) ^ min ((3 + v) / 4) α := by ring
  calc
    ∫ ω, reg ω ∂P ≤ P.real G * B_good + P.real Gᶜ * (C0 * (T : ℝ)) := by
          rw [← hdom_eval]; exact hint_le
    _ ≤ 1 * B_good + (2 / (T : ℝ)) * (C0 * (T : ℝ)) := by
          gcongr
    _ = B_good + 2 * C0 := by
          have hTne : (T : ℝ) ≠ 0 := ne_of_gt hTpos
          field_simp
    _ ≤ B_good + (2 * C0 / L2) * Real.sqrt (Real.log T) * (T : ℝ) ^ min ((3 + v) / 4) α := by
          linarith
    _ = C * Real.sqrt (Real.log T) * (T : ℝ) ^ min ((3 + v) / 4) α := by
          dsimp only [C, B_good]
          ring
