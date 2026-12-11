-- Prove2me | solution 1 for TaoFinitaryISP.lemma4_i
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:22:18.743604+00:00
-- url     : https://prove2.me/submissions/bc63ab66-020e-49b5-86fe-4ddcf7f00626

import Definitions.hex_ea.hex_f7.Def_TaoFinitaryISP_Defs
import Mathlib

open TaoFinitaryISP
open scoped InnerProductSpace ENNReal NNReal

namespace TaoAux_lemma4_i

theorem sq_sum_ne_top (v : L2) : ∑' i, ((‖v i‖₊ : ℝ≥0∞) ^ 2) ≠ ∞ := by
  have h1 : Summable (fun i => ‖v i‖ ^ (2 : ℝ≥0∞).toReal) :=
    (lp.hasSum_norm (by norm_num) v).summable
  have h2 : Summable (fun i => ((‖v i‖₊ ^ 2 : ℝ≥0) : ℝ)) := by
    refine h1.congr fun i => ?_
    simp
  have h3 : Summable (fun i => (‖v i‖₊ ^ 2 : ℝ≥0)) := NNReal.summable_coe.mp h2
  have h4 := ENNReal.tsum_coe_ne_top_iff_summable.mpr h3
  simpa [ENNReal.coe_pow] using h4

theorem tailSq_shift (x : ℕ → ℂ) (M : ℕ) :
    tailSq x M = ∑' k, ((‖x (k + (M - 1))‖₊ : ℝ≥0∞) ^ 2) := by
  unfold tailSq
  have hinj : Function.Injective (fun k : ℕ => k + (M - 1)) := add_left_injective _
  have hsupp : Function.support (fun i => if M ≤ i + 1 then ((‖x i‖₊ : ℝ≥0∞) ^ 2) else 0) ⊆
      Set.range (fun k : ℕ => k + (M - 1)) := by
    intro i hi
    rw [Function.mem_support] at hi
    have hMi : M ≤ i + 1 := by
      by_contra h
      exact hi (if_neg h)
    exact ⟨i - (M - 1), by simp only; omega⟩
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun k => ?_
  rw [if_pos (by omega)]

theorem tail_small (v : L2) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ M0 : ℕ, ∀ M ≥ M0, tailSq (fun i => v i) M ≤ ε := by
  have ht := ENNReal.tendsto_sum_nat_add (fun i => ((‖v i‖₊ : ℝ≥0∞) ^ 2)) (sq_sum_ne_top v)
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp ((tendsto_order.1 ht).2 ε hε)
  refine ⟨a + 1, fun M hM => ?_⟩
  have hM1 : a ≤ M - 1 := by omega
  rw [tailSq_shift]
  exact (ha (M - 1) hM1).le

theorem tail_small_fin {m : ℕ} (vs : Fin m → L2) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ M0 : ℕ, ∀ i : Fin m, ∀ M ≥ M0, tailSq (fun j => vs i j) M ≤ ε := by
  choose G hG using fun i : Fin m => tail_small (vs i) hε
  exact ⟨Finset.univ.sup G, fun i M hM =>
    hG i M (le_trans (Finset.le_sup (Finset.mem_univ i)) hM)⟩


end TaoAux_lemma4_i

open TaoAux_lemma4_i

theorem solution (F : ℕ → ℕ) (hF : IsGrowthFunction F) (m : ℕ) (vs : Fin m → L2)
    (hvs : ∀ i, ‖vs i‖ = 1) :
    ∃ N : ℕ → ℕ, IsIncSeq N ∧ ∀ i, IsSeqTight F N (fun j => vs i j) := by
  have hG : ∀ n : ℕ, ∃ M0 : ℕ, ∀ i : Fin m, ∀ M ≥ M0,
      tailSq (fun j => vs i j) M ≤ ((F n : ℝ≥0∞))⁻¹ :=
    fun n => tail_small_fin vs (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _))
  choose G hG' using hG
  let N : ℕ → ℕ := fun k => Nat.rec (max (G 0) 1) (fun _ prev => max (G prev) (prev + 1)) k
  have hN0 : N 0 = max (G 0) 1 := rfl
  have hNs : ∀ k, N (k + 1) = max (G (N k)) (N k + 1) := fun k => rfl
  refine ⟨N, ⟨strictMono_nat_of_lt_succ fun k => ?_, ?_⟩, fun i k => ?_⟩
  · rw [hNs]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  · rw [hN0]
    exact lt_of_lt_of_le one_pos (le_max_right _ _)
  · cases k with
    | zero =>
      simp only [if_true]
      exact hG' 0 i (N 0) (by rw [hN0]; exact le_max_left _ _)
    | succ j =>
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      exact hG' (N j) i (N (j + 1)) (by rw [hNs]; exact le_max_left _ _)
