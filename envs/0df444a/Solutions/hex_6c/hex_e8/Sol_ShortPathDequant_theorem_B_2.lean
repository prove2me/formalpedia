-- Prove2me | solution 1 for ShortPathDequant.theorem_B_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:01:12.114193+00:00
-- url     : https://prove2.me/submissions/ae03e6ff-816e-4ceb-9e02-7678a812d7b5

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework
import Definitions.hex_f3.hex_24.Def_ShortPathDequant_Homog
import Theorems.hex_d4.hex_7e.Thm_ShortPathDequant_theorem_B_1
import Theorems.hex_c3.hex_93.Thm_ShortPathDequant_theorem_3_3
import Theorems.hex_28.hex_8f.Thm_ShortPathDequant_lemma_5_3

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

open ShortPathDequant
open Filter Topology
set_option maxHeartbeats 1000000 in
/-- **Theorem B.2** (Removing the known-optimum assumption in the given-`(γ, η)` regime),
arXiv:2604.12131v1, p. 35 (PDF 37).

Fix `k ≥ 1`, `η ∈ (0, 1)` and `γ > 0`. There are sample sizes `N(n)` and retention caps
`K(n) ≤ N(n)` (depending only on `n`, `k`, `η`, `γ`, not on the instance or `H_min`), `f = o(n)`
and `n₀` such that for all `n ≥ n₀` and every homogeneous degree-`k` objective `H` on `{−1, 1}^n`
with `|T_η| ≤ 2^{(1−γ)n}`, the ranking algorithm of Theorem B.1 (sample `N(n)` uniform points, keep
the `K(n)` of smallest `H`-value, ties broken arbitrarily, search `B(x, r^ns_η)` around each kept
point, output a point of minimum `H`-value among all examined points) outputs an optimum
assignment with probability at least `9/10` whatever the tie-breaking, and runs in at most
`2^{(1 − min{γ, h(q_η)})n + f(n)}` steps on every sample. -/
theorem solution (k : ℕ) (hk : 1 ≤ k) (η γ : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (hγ : 0 < γ) :
    ∃ (Ns Ks : ℕ → ℕ) (f : ℕ → ℝ), (∀ n, Ks n ≤ Ns n) ∧ IsLittleON f ∧
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ P : HomogPoly n k,
        ((thresholdSet P.eval η).card : ℝ) ≤ 2 ^ ((1 - γ) * n) →
        (∀ {Ω : Type} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
          (Z : ℕ → Ω → Cube n), IsUniformSource Pr Z →
          (9 / 10 : ℝ) ≤ Pr.real {ω | ∀ R : Finset ℕ,
            IsKSmallest P.eval (fun j => Z j ω) (Ns n) (Ks n) R →
              rankOutputsOptimum P.eval (fun j => Z j ω) (Ns n)
                (fun x => ball x (rNs k n η)) R}) ∧
        ∀ (z : ℕ → Cube n) (R : Finset ℕ), IsKSmallest P.eval z (Ns n) (Ks n) R →
          (rankCost z (Ns n) (fun x => ball x (rNs k n η)) R : ℝ)
            ≤ 2 ^ ((1 - min γ (h (qEta k η))) * n + f n) := by
  classical
  obtain ⟨g, hg, n₁, h33⟩ := theorem_3_3 k hk η hη0 hη1
  obtain ⟨g3, hg3, n₃, h53⟩ := lemma_5_3 k hk η hη0 hη1
  set q := qEta k η with hqdef
  have hhq1 : h q ≤ 1 := by
    unfold h
    rw [div_le_one (Real.log_pos one_lt_two)]
    exact Real.binEntropy_le_log_two
  have hhq0 : 0 ≤ h q := by
    unfold h
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have ha0 : 0 < (1 - η) ^ ((1 : ℝ) / k) := Real.rpow_pos_of_pos (by linarith) _
    have ha1 : (1 - η) ^ ((1 : ℝ) / k) < 1 :=
      Real.rpow_lt_one (by linarith) (by linarith) (by positivity)
    exact div_nonneg (Real.binEntropy_nonneg (by rw [hqdef, qEta]; linarith)
      (by rw [hqdef, qEta]; linarith)) (Real.log_pos one_lt_two).le
  set sF : ℕ → ℝ := fun n => 2 ^ (h q * n - |g n|) with hsF
  set tF : ℕ → ℝ := fun n => 2 ^ ((1 - γ) * n) with htF
  set Ns : ℕ → ℕ := fun n =>
    ⌈((Fintype.card (Cube n) : ℝ) / sF n) * Real.log (2 / (1 / 10 : ℝ))⌉₊ with hNs
  set Ks : ℕ → ℕ := fun n =>
    min (Ns n) ⌈(2 / (1 / 10 : ℝ)) * (Ns n) * tF n / (Fintype.card (Cube n) : ℝ)⌉₊ with hKs
  refine ⟨Ns, Ks, fun n => |g n| + |g3 n| + 9, fun n => min_le_left _ _, ?_,
    max (max n₁ n₃) 1, ?_⟩
  · -- `f = o(n)`
    unfold IsLittleON at hg hg3 ⊢
    have ha : ∀ g' : ℕ → ℝ, Tendsto (fun n : ℕ => g' n / (n : ℝ)) atTop (𝓝 0) →
        Tendsto (fun n : ℕ => |g' n| / (n : ℝ)) atTop (𝓝 0) := by
      intro g' hg'
      have h := hg'.abs
      simp only [abs_zero] at h
      refine h.congr fun n => ?_
      rw [abs_div, Nat.abs_cast]
    have h9 : Tendsto (fun n : ℕ => (9 : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 9
    have h := ((ha g hg).add (ha g3 hg3)).add h9
    simp only [add_zero] at h
    refine h.congr fun n => ?_
    rw [add_div, add_div]
  intro n hn P hT
  have hn₁ : n₁ ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
  have hn₃ : n₃ ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcube : (Fintype.card (Cube n) : ℝ) = 2 ^ (n : ℝ) := by
    rw [Real.rpow_natCast]
    simp [Cube]
  -- the objective is not identically zero (otherwise `T_η` is the whole cube)
  have hP : ∃ x, P.eval x ≠ 0 := by
    by_contra hP
    push_neg at hP
    have hHmin : Hmin P.eval = 0 := by
      obtain ⟨y, -, hy⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty P.eval
      rw [Hmin, hy, hP y]
    have hTall : thresholdSet P.eval η = Finset.univ := by
      ext x
      simp [thresholdSet, hP x, hHmin]
    rw [hTall, Finset.card_univ, hcube] at hT
    have : (1 - γ) * n < (n : ℝ) := by nlinarith
    have := Real.rpow_lt_rpow_of_exponent_lt one_lt_two this
    linarith
  obtain ⟨xstar, -, hxmin⟩ := Finset.univ.exists_min_image P.eval Finset.univ_nonempty
  have hxstar : P.eval xstar = Hmin P.eval := by
    apply le_antisymm
    · obtain ⟨y, -, hy⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty P.eval
      rw [Hmin, hy]
      exact hxmin y (Finset.mem_univ y)
    · exact Finset.inf'_le _ (Finset.mem_univ xstar)
  obtain ⟨hS1, hS2, hS3, -⟩ := h33 n hn₁ P hP xstar hxstar
  set S := nsSuccessfulSet k P.eval η xstar with hSdef
  have hsS : sF n ≤ S.card :=
    hS3.trans' (Real.rpow_le_rpow_of_exponent_le one_le_two
      (by linarith [le_abs_self (g n)]))
  have hsF0 : 0 < sF n := Real.rpow_pos_of_pos two_pos _
  refine ⟨fun Pr _ Z hZ => ?_, fun z R hR => ?_⟩
  · -- success probability (Theorem B.1 with `δ = 1/10`)
    have hB1 := (theorem_B_1 P.eval S (thresholdSet P.eval η) (sF n) (tF n) 0
      ((1 - η) * Hmin P.eval) (fun x => ball x (rNs k n η))
      (fun x hx => by
        have := hS1 hx
        simp only [thresholdSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this)
      (fun x hx => by simp [thresholdSet, hx])
      (fun x hx => by
        obtain ⟨-, y, hy, hyH⟩ := hS2 x hx
        exact ⟨y, hy, fun x' => by rw [hyH]; exact Finset.inf'_le _ (Finset.mem_univ x')⟩)
      hsF0 hsS hT (1 / 10) (by norm_num) (by norm_num) Pr Z hZ).1
    have e : (1 : ℝ) - 1 / 10 = 9 / 10 := by norm_num
    rw [e] at hB1
    exact hB1
  · -- running time
    obtain ⟨hRN, hRcard, -⟩ := hR
    set M : ℝ := 2 ^ (h q * n + |g3 n|) with hM
    have hball : ∀ x : Cube n, ((ball x (rNs k n η)).card : ℝ) ≤ M := fun x =>
      (h53 n hn₃ x).trans (Real.rpow_le_rpow_of_exponent_le one_le_two
        (by linarith [le_abs_self (g3 n)]))
    have hcost : (rankCost z (Ns n) (fun x => ball x (rNs k n η)) R : ℝ) ≤ Ns n + Ks n * M := by
      unfold rankCost
      push_cast
      have h1 : ∑ i ∈ R, ((ball (z i) (rNs k n η)).card : ℝ) ≤ ∑ _i ∈ R, M :=
        Finset.sum_le_sum fun i _ => hball _
      rw [Finset.sum_const, hRcard, nsmul_eq_mul] at h1
      linarith
    refine hcost.trans ?_
    -- exponent bookkeeping
    set c := min γ (h q) with hc
    set E := (1 - c) * n + |g n| + |g3 n| with hE
    have hc1 : c ≤ h q := min_le_right _ _
    have hcγ : c ≤ γ := min_le_left _ _
    have hE0 : 0 ≤ E := by
      have := abs_nonneg (g n)
      have := abs_nonneg (g3 n)
      nlinarith
    have h2E : 1 ≤ (2 : ℝ) ^ E := Real.one_le_rpow one_le_two hE0
    have hlog : Real.log (2 / (1 / 10 : ℝ)) ≤ 19 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 / (1 / 10) by norm_num)
      norm_num at this ⊢
      linarith
    have hlog0 : 0 ≤ Real.log (2 / (1 / 10 : ℝ)) := Real.log_nonneg (by norm_num)
    -- `|S| ≤ |T|` forces `h(q) n - |g n| ≤ (1 - γ) n`
    have hST : h q * n - |g n| ≤ (1 - γ) * n := by
      have h1 : sF n ≤ tF n := hsS.trans ((Nat.cast_le.mpr (Finset.card_le_card hS1)).trans hT)
      exact (Real.rpow_le_rpow_left_iff one_lt_two).mp h1
    -- `N`
    have hNs : (Ns n : ℝ) ≤ 20 * 2 ^ E := by
      have h1 : (Ns n : ℝ) < (Fintype.card (Cube n) : ℝ) / sF n * Real.log (2 / (1 / 10 : ℝ)) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2 : (Fintype.card (Cube n) : ℝ) / sF n ≤ 2 ^ E := by
        rw [hcube, hsF, ← Real.rpow_sub two_pos]
        apply Real.rpow_le_rpow_of_exponent_le one_le_two
        have := abs_nonneg (g3 n)
        nlinarith
      have h3 : (Fintype.card (Cube n) : ℝ) / sF n * Real.log (2 / (1 / 10 : ℝ)) ≤ 19 * 2 ^ E := by
        calc (Fintype.card (Cube n) : ℝ) / sF n * Real.log (2 / (1 / 10 : ℝ))
            ≤ 2 ^ E * 19 := mul_le_mul h2 hlog hlog0 (by positivity)
          _ = 19 * 2 ^ E := by ring
      linarith
    -- `K M`
    have hKM : (Ks n : ℝ) * M ≤ 401 * 2 ^ E := by
      have hK1 : (Ks n : ℝ) ≤ (2 / (1 / 10 : ℝ)) * (Ns n) * tF n / (Fintype.card (Cube n) : ℝ) + 1 := by
        have h1 : Ks n ≤ ⌈(2 / (1 / 10 : ℝ)) * (Ns n) * tF n / (Fintype.card (Cube n) : ℝ)⌉₊ :=
          min_le_right _ _
        have h2 := Nat.ceil_lt_add_one (show 0 ≤ (2 / (1 / 10 : ℝ)) * (Ns n) * tF n /
          (Fintype.card (Cube n) : ℝ) by positivity)
        have h3 : (Ks n : ℝ) ≤ ⌈(2 / (1 / 10 : ℝ)) * (Ns n) * tF n /
            (Fintype.card (Cube n) : ℝ)⌉₊ := by exact_mod_cast h1
        linarith
      have hM0 : 0 ≤ M := (Real.rpow_pos_of_pos two_pos _).le
      have htM : tF n * M / (Fintype.card (Cube n) : ℝ) ≤ 2 ^ (E - (1 - h q) * n - |g n|) := by
        rw [hcube, htF, hM, ← Real.rpow_add two_pos, ← Real.rpow_sub two_pos]
        apply Real.rpow_le_rpow_of_exponent_le one_le_two
        nlinarith
      have hMle : M ≤ 2 ^ E := by
        rw [hM]
        apply Real.rpow_le_rpow_of_exponent_le one_le_two
        nlinarith
      have hNt : (Ns n : ℝ) * (tF n * M / (Fintype.card (Cube n) : ℝ)) ≤ 20 * 2 ^ E := by
        have h1 : (Ns n : ℝ) < (Fintype.card (Cube n) : ℝ) / sF n *
            Real.log (2 / (1 / 10 : ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
        have hcs : (Fintype.card (Cube n) : ℝ) / sF n = 2 ^ ((1 - h q) * n + |g n|) := by
          rw [hcube, hsF, ← Real.rpow_sub two_pos]
          congr 1
          ring
        have hprod : (Fintype.card (Cube n) : ℝ) / sF n *
            (2 ^ (E - (1 - h q) * n - |g n|)) = 2 ^ E := by
          rw [hcs, ← Real.rpow_add two_pos]
          congr 1
          ring
        have hpos : 0 ≤ tF n * M / (Fintype.card (Cube n) : ℝ) := by positivity
        have hsmall : tF n * M / (Fintype.card (Cube n) : ℝ) ≤ 2 ^ E := by
          refine htM.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
          have := abs_nonneg (g n)
          nlinarith
        calc (Ns n : ℝ) * (tF n * M / (Fintype.card (Cube n) : ℝ))
            ≤ ((Fintype.card (Cube n) : ℝ) / sF n * Real.log (2 / (1 / 10 : ℝ)) + 1) *
                (tF n * M / (Fintype.card (Cube n) : ℝ)) :=
              mul_le_mul_of_nonneg_right h1.le hpos
          _ = Real.log (2 / (1 / 10 : ℝ)) * ((Fintype.card (Cube n) : ℝ) / sF n *
                (tF n * M / (Fintype.card (Cube n) : ℝ))) +
                tF n * M / (Fintype.card (Cube n) : ℝ) := by ring
          _ ≤ 19 * ((Fintype.card (Cube n) : ℝ) / sF n *
                (2 ^ (E - (1 - h q) * n - |g n|))) + 2 ^ E := by
              gcongr
          _ = 20 * 2 ^ E := by rw [hprod]; ring
      calc (Ks n : ℝ) * M
          ≤ ((2 / (1 / 10 : ℝ)) * (Ns n) * tF n / (Fintype.card (Cube n) : ℝ) + 1) * M :=
            mul_le_mul_of_nonneg_right hK1 hM0
        _ = 20 * ((Ns n : ℝ) * (tF n * M / (Fintype.card (Cube n) : ℝ))) + M := by
            field_simp
            ring
        _ ≤ 20 * (20 * 2 ^ E) + 2 ^ E := by gcongr
        _ = 401 * 2 ^ E := by ring
    have h29 : (2 : ℝ) ^ ((1 - c) * n + (|g n| + |g3 n| + 9)) = 512 * 2 ^ E := by
      rw [show (1 - c) * n + (|g n| + |g3 n| + 9) = E + 9 by rw [hE]; ring,
        Real.rpow_add two_pos]
      norm_num
      ring
    show (Ns n : ℝ) + Ks n * M ≤ 2 ^ ((1 - c) * n + (|g n| + |g3 n| + 9))
    rw [h29]
    linarith
