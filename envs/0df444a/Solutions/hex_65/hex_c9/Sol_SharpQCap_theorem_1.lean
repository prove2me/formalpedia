-- Prove2me | solution 1 for SharpQCap.theorem_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:35:07.84251+00:00
-- url     : https://prove2.me/submissions/0531c3c1-ecae-4d82-baf1-bf1ccef75f66
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels
import Definitions.hex_74.hex_86.Def_SharpQCap_Codes
import Theorems.hex_3c.hex_02.Thm_SharpQCap_proposition_2

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace SharpQCap
namespace T1R
open WildeQIT

/-! ### Real-analysis helpers -/

/-- `∑_{j ≤ t} C(n, j) ≤ δ^{-t} (1-δ)^{-n}` for `0 < δ < 1`. -/
lemma binom_sum_le (n t : ℕ) (δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1) :
    ∑ j ∈ Finset.range (t + 1), (n.choose j : ℝ) ≤ (δ ^ t)⁻¹ * ((1 - δ) ^ n)⁻¹ := by
  have hδt : 0 < δ ^ t := pow_pos h0 t
  have h1δ : 0 < 1 - δ := by linarith
  have h1δn : 0 < (1 - δ) ^ n := pow_pos h1δ n
  have hterm : ∀ j ∈ Finset.range (t + 1),
      (n.choose j : ℝ) * (δ ^ t * (1 - δ) ^ n) ≤
        (n.choose j : ℝ) * (δ ^ j * (1 - δ) ^ (n - j)) := by
    intro j hj
    have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hjn : j ≤ n
    · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply mul_le_mul
      · exact pow_le_pow_of_le_one h0.le h1.le hjt
      · exact pow_le_pow_of_le_one h1δ.le (by linarith) (Nat.sub_le n j)
      · exact pow_nonneg h1δ.le _
      · exact pow_nonneg h0.le _
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  have hnn : ∀ j, 0 ≤ (n.choose j : ℝ) * (δ ^ j * (1 - δ) ^ (n - j)) := fun j =>
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg h0.le _) (pow_nonneg h1δ.le _))
  have hz : ∀ j, n < j → (n.choose j : ℝ) * (δ ^ j * (1 - δ) ^ (n - j)) = 0 := by
    intro j hj
    rw [Nat.choose_eq_zero_of_lt hj]
    simp
  have hfull : ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (δ ^ j * (1 - δ) ^ (n - j))
      = 1 := by
    have h := (add_pow δ (1 - δ) n).symm
    rw [show δ + (1 - δ) = 1 by ring, one_pow] at h
    exact (Finset.sum_congr rfl (fun j _ => by ring)).trans h
  have hsum1 : ∑ j ∈ Finset.range (t + 1), (n.choose j : ℝ) * (δ ^ j * (1 - δ) ^ (n - j))
      ≤ 1 := by
    refine le_trans ?_ hfull.le
    calc ∑ j ∈ Finset.range (t + 1), (n.choose j : ℝ) * (δ ^ j * (1 - δ) ^ (n - j))
        ≤ ∑ j ∈ Finset.range (max t n + 1),
            (n.choose j : ℝ) * (δ ^ j * (1 - δ) ^ (n - j)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj
            simp only [Finset.mem_range] at hj ⊢
            omega
          · intro j _ _
            exact hnn j
      _ = ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (δ ^ j * (1 - δ) ^ (n - j)) := by
          symm
          apply Finset.sum_subset
          · intro j hj
            simp only [Finset.mem_range] at hj ⊢
            omega
          · intro j hj hj'
            simp only [Finset.mem_range] at hj hj'
            exact hz j (by omega)
  have hmain : (∑ j ∈ Finset.range (t + 1), (n.choose j : ℝ)) * (δ ^ t * (1 - δ) ^ n) ≤ 1 := by
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum hterm).trans hsum1
  have hP : 0 < δ ^ t * (1 - δ) ^ n := mul_pos hδt h1δn
  calc ∑ j ∈ Finset.range (t + 1), (n.choose j : ℝ) ≤ 1 / (δ ^ t * (1 - δ) ^ n) :=
        (le_div_iff₀ hP).mpr hmain
    _ = (δ ^ t)⁻¹ * ((1 - δ) ^ n)⁻¹ := by rw [one_div, mul_inv]

/-- `(1 - δ)⁻¹ ≤ e^{2δ}` for `0 ≤ δ ≤ 1/2`. -/
lemma inv_one_sub_le_exp (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) :
    (1 - δ)⁻¹ ≤ Real.exp (2 * δ) := by
  have hpos : 0 < 1 - δ := by linarith
  have h2 : 1 + 2 * δ ≤ Real.exp (2 * δ) := by
    have := Real.add_one_le_exp (2 * δ)
    linarith
  have h3 : (1 - δ)⁻¹ ≤ 1 + 2 * δ := by
    rw [← one_div, div_le_iff₀ hpos]
    nlinarith
  linarith

/-- `δ log(1/δ) ≤ 2 √δ`, written with `δ = s²`. -/
lemma sq_log_inv_le (s : ℝ) (hs0 : 0 < s) : s ^ 2 * Real.log ((s ^ 2)⁻¹) ≤ 2 * s := by
  have h1 : Real.log ((s ^ 2)⁻¹) = 2 * Real.log s⁻¹ := by
    rw [← inv_pow, Real.log_pow]
    push_cast
    ring
  have h2 : Real.log s⁻¹ ≤ s⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hs0)
  have h3 : s ^ 2 * (2 * (s⁻¹ - 1)) = 2 * s - 2 * s ^ 2 := by
    field_simp
  calc s ^ 2 * Real.log ((s ^ 2)⁻¹) = s ^ 2 * (2 * Real.log s⁻¹) := by rw [h1]
    _ ≤ s ^ 2 * (2 * (s⁻¹ - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg s)
        linarith
    _ ≤ 2 * s := by rw [h3]; nlinarith [sq_nonneg s]


/-! ### Part 1: the exponential bound from Proposition 2 -/

section Part1

variable {A' B : Type} [Fintype A'] [DecidableEq A'] [Nonempty A'] [Fintype B] [DecidableEq B]

lemma nonempty_out (N : QChannel A' B) : Nonempty B := by
  by_contra h
  rw [not_nonempty_iff] at h
  obtain ⟨a⟩ := (inferInstance : Nonempty A')
  have := congrFun (congrFun N.complete a) a
  simp [Matrix.sum_apply, Matrix.mul_apply] at this

/-- The exponent estimate: `(tL + 2δn)/4 + (t ld - n r log 2)/2 ≤ -κ n`. -/
lemma exponent_le (n t r s δ κ L ld l2 : ℝ) (hn : 0 ≤ n) (ht0 : 0 ≤ t) (ht : t ≤ δ * n)
    (hL : 0 ≤ L) (hld : 0 ≤ ld) (hδL : δ * L ≤ 2 * s) (hδs : δ ≤ s)
    (hsr : s * (1 + ld) ≤ r * l2 / 4) (hκ : κ ≤ r * l2 / 4) :
    (t * L + 2 * δ * n) / 4 + (t * ld - n * r * l2) / 2 ≤ -(κ * n) := by
  have h1 : t * L ≤ δ * n * L := mul_le_mul_of_nonneg_right ht hL
  have h2 : δ * n * L = n * (δ * L) := by ring
  have h3 : n * (δ * L) ≤ n * (2 * s) := mul_le_mul_of_nonneg_left hδL hn
  have h4 : t * ld ≤ δ * n * ld := mul_le_mul_of_nonneg_right ht hld
  have h5 : δ * n * ld ≤ s * n * ld := by
    have := mul_le_mul_of_nonneg_right hδs hn
    exact mul_le_mul_of_nonneg_right this hld
  have h6 : n * (s * (1 + ld)) ≤ n * (r * l2 / 4) := mul_le_mul_of_nonneg_left hsr hn
  have h7 : κ * n ≤ (r * l2 / 4) * n := mul_le_mul_of_nonneg_right hκ hn
  have h8 : 2 * δ * n ≤ 2 * s * n := by nlinarith
  nlinarith

theorem part1 (N : QChannel A' B) (hN : IsAntidegradable N) :
    ∀ r : ℝ, 0 < r → ∃ γ : ℝ, 0 < γ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ M : ℕ,
      (2 : ℝ) ^ ((n : ℝ) * r) ≤ M → ∀ S : BellScheme N n M,
        S.fidelity ≤ (2 : ℝ) ^ (-(γ * n)) := by
  obtain ⟨a, ha, C, hC, hP2⟩ := SharpQCap.proposition_2
  intro r hr
  haveI := nonempty_out N
  have hd1 : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos
  have hd0 : (0 : ℝ) < (Fintype.card B : ℝ) := by linarith
  have hld0 : 0 ≤ Real.log (Fintype.card B : ℝ) := Real.log_nonneg hd1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1ld : 0 < 1 + Real.log (Fintype.card B : ℝ) := by linarith
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ,
      s = min (1 / 2) (r * Real.log 2 / (4 * (1 + Real.log (Fintype.card B : ℝ)))) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs_def]; exact lt_min (by norm_num) (by positivity)
  have hs_half : s ≤ 1 / 2 := by rw [hs_def]; exact min_le_left _ _
  have hs_r : s * (1 + Real.log (Fintype.card B : ℝ)) ≤ r * Real.log 2 / 4 := by
    have h : s ≤ r * Real.log 2 / (4 * (1 + Real.log (Fintype.card B : ℝ))) := by
      rw [hs_def]; exact min_le_right _ _
    calc s * (1 + Real.log (Fintype.card B : ℝ))
        ≤ (r * Real.log 2 / (4 * (1 + Real.log (Fintype.card B : ℝ)))) *
            (1 + Real.log (Fintype.card B : ℝ)) := mul_le_mul_of_nonneg_right h h1ld.le
      _ = r * Real.log 2 / 4 := by field_simp
  obtain ⟨δ, hδ_def⟩ : ∃ δ : ℝ, δ = s ^ 2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ_def]; positivity
  have hδs : δ ≤ s := by rw [hδ_def]; nlinarith
  have hδ_quarter : δ ≤ 1 / 4 := by rw [hδ_def]; nlinarith
  have hδL : δ * Real.log δ⁻¹ ≤ 2 * s := by rw [hδ_def]; exact sq_log_inv_le s hs0
  have hL0 : 0 ≤ Real.log δ⁻¹ := Real.log_nonneg (one_le_inv₀ hδ0 |>.mpr (by linarith))
  obtain ⟨κ, hκ_def⟩ : ∃ κ : ℝ, κ = min (a * δ ^ 2 / 4) (r * Real.log 2 / 4) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ_def]; exact lt_min (by positivity) (by positivity)
  have hκ1 : κ ≤ a * δ ^ 2 / 4 := by rw [hκ_def]; exact min_le_left _ _
  have hκ2 : κ ≤ r * Real.log 2 / 4 := by rw [hκ_def]; exact min_le_right _ _
  refine ⟨κ / (2 * Real.log 2), by positivity, ?_⟩
  refine ⟨⌈max (2 / δ) (max ((8 * C / δ) ^ 2) (4 / κ))⌉₊ + 1, ?_⟩
  intro n hn M hM S
  have hn_ge : max (2 / δ) (max ((8 * C / δ) ^ 2) (4 / κ)) ≤ (n : ℝ) := by
    have h1 := Nat.le_ceil (max (2 / δ) (max ((8 * C / δ) ^ 2) (4 / κ)))
    have h2 : ((⌈max (2 / δ) (max ((8 * C / δ) ^ 2) (4 / κ))⌉₊ : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : ⌈max (2 / δ) (max ((8 * C / δ) ^ 2) (4 / κ))⌉₊ ≤ n)
    linarith
  have hn1 : 2 / δ ≤ (n : ℝ) := le_trans (le_max_left _ _) hn_ge
  have hn2 : (8 * C / δ) ^ 2 ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_ge
  have hn3 : 4 / κ ≤ (n : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_ge
  have hnpos : (0 : ℝ) < n := by
    have : (1 : ℕ) ≤ n := by omega
    exact_mod_cast this
  obtain ⟨t, ht_def⟩ : ∃ t : ℕ, t = ⌊δ * n⌋₊ := ⟨_, rfl⟩
  have ht_le : (t : ℝ) ≤ δ * n := by rw [ht_def]; exact Nat.floor_le (by positivity)
  have ht_gt : δ * n - 1 < (t : ℝ) := by
    have := Nat.lt_floor_add_one (δ * n)
    rw [ht_def]
    linarith
  have hδn2 : 2 ≤ δ * n := by
    have := (div_le_iff₀ hδ0).mp hn1
    linarith
  have ht_half : δ * n / 2 ≤ (t : ℝ) := by linarith
  have hsqrt : 8 * C / δ ≤ Real.sqrt n := by
    rw [show (8 * C / δ) = Real.sqrt ((8 * C / δ) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt hn2
  have hcond1 : 4 * C * Real.sqrt n ≤ (t : ℝ) := by
    have hsn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnpos.le
    have h8 : 8 * C ≤ δ * Real.sqrt n := by
      have := mul_le_mul_of_nonneg_left hsqrt hδ0.le
      rwa [mul_div_cancel₀ _ hδ0.ne'] at this
    have : 4 * C * Real.sqrt n ≤ δ * n / 2 := by
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    linarith
  have hcond2 : (t : ℝ) ≤ n / 2 := by nlinarith
  have key := hP2 N hN n t hcond1 hcond2 M S
  have hM_pos : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM
  -- first term
  have hfirst : 2 * Real.exp (-(a * (t : ℝ) ^ 2 / n)) ≤ 2 * Real.exp (-(κ * n)) := by
    have hk : κ * n ≤ a * (t : ℝ) ^ 2 / n := by
      have h1 : (δ * n / 2) ^ 2 ≤ (t : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) ht_half 2
      rw [le_div_iff₀ hnpos]
      calc κ * n * n ≤ (a * δ ^ 2 / 4) * n * n := by gcongr
        _ = a * (δ * n / 2) ^ 2 := by ring
        _ ≤ a * (t : ℝ) ^ 2 := by gcongr
    have : Real.exp (-(a * (t : ℝ) ^ 2 / n)) ≤ Real.exp (-(κ * n)) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  -- second term
  have hBs : ∑ j ∈ Finset.range (t + 1), (n.choose j : ℝ) ≤
      Real.exp (t * Real.log δ⁻¹ + 2 * δ * n) := by
    have e1 : (δ ^ t)⁻¹ = Real.exp (t * Real.log δ⁻¹) := by
      rw [Real.exp_nat_mul, Real.exp_log (inv_pos.mpr hδ0), inv_pow]
    have e2 : ((1 - δ) ^ n)⁻¹ ≤ Real.exp (2 * δ * n) := by
      rw [← inv_pow, show 2 * δ * (n : ℝ) = n * (2 * δ) by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (by linarith))
        (inv_one_sub_le_exp δ hδ0.le (by linarith)) n
    calc ∑ j ∈ Finset.range (t + 1), (n.choose j : ℝ) ≤ (δ ^ t)⁻¹ * ((1 - δ) ^ n)⁻¹ :=
          binom_sum_le n t δ hδ0 (by linarith)
      _ ≤ Real.exp (t * Real.log δ⁻¹) * Real.exp (2 * δ * n) := by
          rw [e1]
          exact mul_le_mul_of_nonneg_left e2 (Real.exp_pos _).le
      _ = Real.exp (t * Real.log δ⁻¹ + 2 * δ * n) := by rw [Real.exp_add]
  have hmin : min 1 ((Fintype.card B : ℝ) ^ t / M) ≤
      Real.exp (t * Real.log (Fintype.card B : ℝ) - n * r * Real.log 2) := by
    refine (min_le_right _ _).trans ?_
    have hdt : (Fintype.card B : ℝ) ^ t = Real.exp (t * Real.log (Fintype.card B : ℝ)) := by
      rw [Real.exp_nat_mul, Real.exp_log hd0]
    have h2 : Real.exp (n * r * Real.log 2) ≤ M := by
      have : (2 : ℝ) ^ ((n : ℝ) * r) = Real.exp (n * r * Real.log 2) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        ring_nf
      rw [← this]
      exact hM
    rw [hdt, Real.exp_sub]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) h2
  have hsecond : (∑ j ∈ Finset.range (t + 1), (n.choose j : ℝ)) ^ ((1 : ℝ) / 4) *
      (min 1 ((Fintype.card B : ℝ) ^ t / M)) ^ ((1 : ℝ) / 2) ≤ Real.exp (-(κ * n)) := by
    have hB0 : 0 ≤ ∑ j ∈ Finset.range (t + 1), (n.choose j : ℝ) :=
      Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    have hm0 : 0 ≤ min 1 ((Fintype.card B : ℝ) ^ t / M) := le_min (by norm_num) (by positivity)
    calc (∑ j ∈ Finset.range (t + 1), (n.choose j : ℝ)) ^ ((1 : ℝ) / 4) *
          (min 1 ((Fintype.card B : ℝ) ^ t / M)) ^ ((1 : ℝ) / 2)
        ≤ (Real.exp (t * Real.log δ⁻¹ + 2 * δ * n)) ^ ((1 : ℝ) / 4) *
            (Real.exp (t * Real.log (Fintype.card B : ℝ) - n * r * Real.log 2)) ^
              ((1 : ℝ) / 2) := by
          apply mul_le_mul
          · exact Real.rpow_le_rpow hB0 hBs (by norm_num)
          · exact Real.rpow_le_rpow hm0 hmin (by norm_num)
          · positivity
          · positivity
      _ = Real.exp ((t * Real.log δ⁻¹ + 2 * δ * n) / 4 +
            (t * Real.log (Fintype.card B : ℝ) - n * r * Real.log 2) / 2) := by
          rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
          ring_nf
      _ ≤ Real.exp (-(κ * n)) := by
          apply Real.exp_le_exp.mpr
          exact exponent_le n t r s δ κ (Real.log δ⁻¹) (Real.log (Fintype.card B : ℝ))
            (Real.log 2) hnpos.le (Nat.cast_nonneg _) ht_le hL0 hld0 hδL hδs hs_r hκ2
  have htotal : S.fidelity ≤ 3 * Real.exp (-(κ * n)) := by
    have := key.trans (add_le_add hfirst hsecond)
    linarith
  have hfinal : 3 * Real.exp (-(κ * n)) ≤ (2 : ℝ) ^ (-(κ / (2 * Real.log 2) * n)) := by
    have e : (2 : ℝ) ^ (-(κ / (2 * Real.log 2) * n)) = Real.exp (-(κ * n) / 2) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      congr 1
      field_simp
    rw [e]
    have h3 : 3 ≤ Real.exp (κ * n / 2) := by
      have h1 := Real.add_one_le_exp (κ * n / 2)
      have h2 : 4 ≤ κ * n := by
        have := (div_le_iff₀ hκ0).mp hn3
        linarith
      linarith
    calc 3 * Real.exp (-(κ * n)) ≤ Real.exp (κ * n / 2) * Real.exp (-(κ * n)) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = Real.exp (-(κ * n) / 2) := by
          rw [← Real.exp_add]
          ring_nf
  exact htotal.trans hfinal

end Part1

/-! ### Part 2: `Q_exp(†)(N) = 0` -/

section Part2

/-- Trace preservation of a Kraus family acting on the right factor. -/
lemma trace_kraus {R Y Xs ι : Type} [Fintype R] [DecidableEq R] [Fintype Y] [Fintype Xs]
    [DecidableEq Xs] [Fintype ι] (P : ι → Matrix Y Xs ℂ) (hP : ∑ k, (P k)ᴴ * P k = 1)
    (X : Matrix (R × Xs) (R × Xs) ℂ) :
    (∑ k, ((1 : Matrix R R ℂ) ⊗ₖ P k) * X * ((1 : Matrix R R ℂ) ⊗ₖ P k)ᴴ).trace =
      X.trace := by
  rw [Matrix.trace_sum]
  have h : ∀ k, (((1 : Matrix R R ℂ) ⊗ₖ P k) * X * ((1 : Matrix R R ℂ) ⊗ₖ P k)ᴴ).trace =
      (((1 : Matrix R R ℂ) ⊗ₖ ((P k)ᴴ * P k)) * X).trace := by
    intro k
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, Matrix.one_mul]
  simp only [h, ← Matrix.trace_sum, ← Matrix.sum_mul]
  have h2 : ∑ k, (1 : Matrix R R ℂ) ⊗ₖ ((P k)ᴴ * P k) =
      (1 : Matrix R R ℂ) ⊗ₖ (1 : Matrix Xs Xs ℂ) := by
    rw [← hP]
    ext ⟨a, b⟩ ⟨c, e⟩
    simp [Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]
  rw [h2, one_kronecker_one, Matrix.one_mul]

variable {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]

lemma powKraus_complete (R : QChannel A' B) (n : ℕ) :
    ∑ k : Fin n → R.ι, (powKraus R n k)ᴴ * powKraus R n k = 1 := by
  ext x x'
  have h1 : ∀ a a' : A', ∑ i, ∑ b, star (R.K i b a) * R.K i b a' =
      (1 : Matrix A' A' ℂ) a a' := by
    intro a a'
    rw [← R.complete]
    simp [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply]
  have h2 : ∑ k : Fin n → R.ι, ((powKraus R n k)ᴴ * powKraus R n k) x x' =
      ∏ j, ∑ i, ∑ b, star (R.K i b (x j)) * R.K i b (x' j) := by
    rw [Fintype.prod_sum (fun j (i : R.ι) => ∑ b, star (R.K i b (x j)) * R.K i b (x' j))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [Matrix.mul_apply, conjTranspose_apply, powKraus, Matrix.of_apply, star_prod]
    rw [Fintype.prod_sum (fun j (b : B) => star (R.K (k j) b (x j)) * R.K (k j) b (x' j))]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.prod_mul_distrib]
  rw [Matrix.sum_apply, h2]
  simp only [h1, Matrix.one_apply]
  by_cases hxx : x = x'
  · subst hxx
    simp
  · rw [if_neg hxx]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hxx
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

lemma trace_refApply (N : QChannel A' B) (R : Type) [Fintype R] [DecidableEq R]
    (X : Matrix (R × A') (R × A') ℂ) : (refApply N R X).trace = X.trace :=
  trace_kraus N.K N.complete X

lemma trace_refPowApply (N : QChannel A' B) (n : ℕ) (R : Type) [Fintype R] [DecidableEq R]
    (X : Matrix (R × (Fin n → A')) (R × (Fin n → A')) ℂ) :
    (refPowApply N n R X).trace = X.trace :=
  trace_kraus (powKraus N n) (powKraus_complete N n) X

lemma trace_bellState (M : ℕ) (hM : 1 ≤ M) : (bellState M).trace = 1 := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  simp only [bellState, bellVec, Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply,
    Fintype.sum_prod_type]
  have h : ∀ i : Fin M, ∑ j : Fin M,
      (if (i, j).1 = (i, j).2 then (((Real.sqrt M)⁻¹ : ℝ) : ℂ) else 0) *
        star (if (i, j).1 = (i, j).2 then (((Real.sqrt M)⁻¹ : ℝ) : ℂ) else 0) =
      (((M : ℝ)⁻¹ : ℝ) : ℂ) := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp only [if_true, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      rw [← mul_inv, Real.mul_self_sqrt hM0.le]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  rw [Finset.sum_congr rfl (fun i _ => h i)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

lemma bellState_posSemidef (M : ℕ) : (bellState M).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

lemma refApply_posSemidef (N : QChannel A' B) (R : Type) [Fintype R] [DecidableEq R]
    {X : Matrix (R × A') (R × A') ℂ} (hX : X.PosSemidef) : (refApply N R X).PosSemidef := by
  unfold refApply
  exact Matrix.posSemidef_sum _ (fun i _ => hX.mul_mul_conjTranspose_same _)

lemma code_input_density {n M : ℕ} (hM : 1 ≤ M) (E : QChannel (Fin M) (Fin n → A')) :
    IsDensityOperator (refApply E (Fin M) (bellState M)) :=
  ⟨refApply_posSemidef E (Fin M) (bellState_posSemidef M), by
    rw [trace_refApply, trace_bellState M hM]⟩

/-- For `M = 1` the Bell overlap is the (real part of the) trace. -/
lemma bellOverlap_one (ω : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) :
    bellOverlap 1 ω = (ω.trace).re := by
  simp [bellOverlap, bellVec, dotProduct, Matrix.mulVec, Matrix.trace, Fintype.sum_prod_type]

/-- The trivial encoder `Fin 1 → A'^n` preparing a fixed basis state. -/
noncomputable def trivEnc [Nonempty A'] (n : ℕ) : QChannel (Fin 1) (Fin n → A') where
  ι := Unit
  K _ := Matrix.of fun a _ => if a = (fun _ => Classical.arbitrary A') then 1 else 0
  complete := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim i j]

/-- The trivial decoder `B^n → Fin 1` (the trace). -/
noncomputable def trivDec (n : ℕ) : QChannel (Fin n → B) (Fin 1) where
  ι := Fin n → B
  K b := Matrix.of fun _ c => if c = b then 1 else 0
  complete := by
    ext c c'
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    by_cases h : c = c'
    · subst h
      simp
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro b _
      apply Finset.sum_eq_zero
      intro s _
      by_cases hb : c = b
      · subst hb
        simp [Ne.symm h]
      · simp [hb]

/-- The trivial code sequence (`M_n = 1`). -/
noncomputable def trivSeq [Nonempty A'] (N : QChannel A' B) : CodeSeq N :=
  ⟨fun _ => 1, fun n => ⟨trivEnc n, trivDec n⟩⟩

lemma trivSeq_fidelity [Nonempty A'] (N : QChannel A' B) (n : ℕ) :
    (trivSeq N).fidelity n = 1 := by
  show schemeFidelity N n 1 (refApply (trivEnc n) (Fin 1) (bellState 1)) (trivDec n) = 1
  unfold schemeFidelity
  rw [bellOverlap_one, trace_refApply, trace_refPowApply, trace_refApply,
    trace_bellState 1 le_rfl]
  simp

lemma trivSeq_rate [Nonempty A'] (N : QChannel A' B) : (trivSeq N).liminfRate = 0 := by
  have h : ∀ n, (trivSeq N).rate n = 0 := by
    intro n
    simp [CodeSeq.rate, trivSeq]
  simp only [CodeSeq.liminfRate, h]
  exact liminf_const _

theorem part2 [Nonempty A'] (N : QChannel A' B)
    (h1 : ∀ r : ℝ, 0 < r → ∃ γ : ℝ, 0 < γ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ M : ℕ,
      (2 : ℝ) ^ ((n : ℝ) * r) ≤ M → ∀ S : BellScheme N n M,
        S.fidelity ≤ (2 : ℝ) ^ (-(γ * n))) :
    Qexp N = 0 := by
  apply le_antisymm
  · have hrate : ∀ ε : ℝ, 0 < ε → IsExpSCRate N ε := by
      intro ε hε r' hr'
      have hr'0 : 0 < r' := by linarith
      obtain ⟨γ, hγ, n₀, hn₀⟩ := h1 (r' / 2) (by linarith)
      refine ⟨γ, hγ, fun c hc => ?_⟩
      have hlt : ((r' / 2 : ℝ) : EReal) < c.liminfRate :=
        lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hc
      have hev : ∀ᶠ n in atTop, ((r' / 2 : ℝ) : EReal) < ((c.rate n : ℝ) : EReal) :=
        Filter.eventually_lt_of_lt_liminf hlt
      filter_upwards [hev, eventually_ge_atTop n₀, eventually_ge_atTop 1] with n hn hn0 hn1
      have hr : r' / 2 < c.rate n := EReal.coe_lt_coe_iff.mp hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
      have hlog : (n : ℝ) * (r' / 2) < Real.logb 2 (c.M n) := by
        have := (lt_div_iff₀ hn').mp hr
        linarith
      have hMpos : (0 : ℝ) < c.M n := by
        by_contra hneg
        push_neg at hneg
        have h0 : (c.M n : ℝ) = 0 := le_antisymm hneg (Nat.cast_nonneg _)
        rw [h0, Real.logb_zero] at hlog
        nlinarith
      have hM : (2 : ℝ) ^ ((n : ℝ) * (r' / 2)) ≤ c.M n := by
        calc (2 : ℝ) ^ ((n : ℝ) * (r' / 2)) ≤ (2 : ℝ) ^ (Real.logb 2 (c.M n)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog.le
          _ = c.M n := Real.rpow_logb (by norm_num) (by norm_num) hMpos
      have hM1 : 1 ≤ c.M n := by exact_mod_cast hMpos
      let S : BellScheme N n (c.M n) :=
        ⟨refApply (c.code n).E (Fin (c.M n)) (bellState (c.M n)),
          code_input_density hM1 (c.code n).E, (c.code n).D⟩
      exact hn₀ n hn0 (c.M n) hM S
    have hle : ∀ ε : ℝ, 0 < ε → Qexp N ≤ (ε : EReal) :=
      fun ε hε => sInf_le ⟨ε, hrate ε hε, rfl⟩
    by_contra hcon
    push_neg at hcon
    obtain ⟨x, hx0, hx⟩ := EReal.lt_iff_exists_real_btwn.mp hcon
    have hx0' : (0 : ℝ) < x := by exact_mod_cast hx0
    exact absurd (lt_of_lt_of_le hx (hle x hx0')) (lt_irrefl _)
  · apply le_sInf
    rintro x ⟨r, hr, rfl⟩
    by_contra hneg
    push_neg at hneg
    have hr0 : r < 0 := by exact_mod_cast hneg
    obtain ⟨γ, hγ, hcodes⟩ := hr (r / 2) (by linarith)
    have hev := hcodes (trivSeq N) (by
      rw [trivSeq_rate]
      exact_mod_cast (by linarith : r / 2 ≤ 0))
    obtain ⟨n, hn, hn1⟩ := (hev.and (eventually_ge_atTop 1)).exists
    rw [trivSeq_fidelity] at hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have : (2 : ℝ) ^ (-(γ * n)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith)
    linarith

end Part2

end T1R
end SharpQCap

open SharpQCap
open WildeQIT

/-- **Theorem 1** (exponential strong converse for antidegradable channels). -/
theorem solution {A' B : Type} [Fintype A'] [DecidableEq A'] [Nonempty A'] [Fintype B]
    [DecidableEq B] (N : QChannel A' B) (hN : IsAntidegradable N) :
    (∀ r : ℝ, 0 < r → ∃ γ : ℝ, 0 < γ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ M : ℕ,
      (2 : ℝ) ^ ((n : ℝ) * r) ≤ M → ∀ S : BellScheme N n M,
        S.fidelity ≤ (2 : ℝ) ^ (-(γ * n))) ∧
    Qexp N = 0 :=
  ⟨T1R.part1 N hN, T1R.part2 N (T1R.part1 N hN)⟩
