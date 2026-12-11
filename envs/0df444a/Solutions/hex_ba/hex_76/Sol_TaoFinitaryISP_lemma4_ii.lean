-- Prove2me | solution 1 for TaoFinitaryISP.lemma4_ii
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:34:01.817435+00:00
-- url     : https://prove2.me/submissions/ff2681e5-5236-42a1-bf21-17d6c39e646e

import Definitions.hex_ea.hex_f7.Def_TaoFinitaryISP_Defs
import Mathlib

open TaoFinitaryISP
open scoped InnerProductSpace ENNReal NNReal

namespace TaoAux_lemma4_ii

theorem tailSq_le_iff (x : ℕ → ℂ) (M : ℕ) (c : ℝ≥0∞) :
    tailSq x M ≤ c ↔
      ∀ s : Finset ℕ, (∀ i ∈ s, M ≤ i + 1) → ∑ i ∈ s, (‖x i‖₊ : ℝ≥0∞) ^ 2 ≤ c := by
  unfold tailSq
  constructor
  · intro h s hs
    calc ∑ i ∈ s, (‖x i‖₊ : ℝ≥0∞) ^ 2
        = ∑ i ∈ s, (if M ≤ i + 1 then (‖x i‖₊ : ℝ≥0∞) ^ 2 else 0) :=
          Finset.sum_congr rfl fun i hi => (if_pos (hs i hi)).symm
      _ ≤ ∑' i, (if M ≤ i + 1 then (‖x i‖₊ : ℝ≥0∞) ^ 2 else 0) := ENNReal.sum_le_tsum s
      _ ≤ c := h
  · intro h
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    calc ∑ i ∈ s, (if M ≤ i + 1 then (‖x i‖₊ : ℝ≥0∞) ^ 2 else 0)
        = ∑ i ∈ s.filter (fun i => M ≤ i + 1), (‖x i‖₊ : ℝ≥0∞) ^ 2 := by
          rw [Finset.sum_filter]
      _ ≤ c := h _ (fun i hi => (Finset.mem_filter.mp hi).2)

theorem real_sum_le_of_enn (x : ℕ → ℂ) (s : Finset ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ∑ i ∈ s, (‖x i‖₊ : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal δ) : ∑ i ∈ s, ‖x i‖ ^ 2 ≤ δ := by
  have e : ENNReal.ofReal (∑ i ∈ s, ‖x i‖ ^ 2) = ∑ i ∈ s, (‖x i‖₊ : ℝ≥0∞) ^ 2 := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, enorm_eq_nnnorm]
  rw [← e] at h
  exact (ENNReal.ofReal_le_ofReal_iff hδ).mp h

theorem lemma4_ii' (F : ℕ → ℕ) (hF : IsGrowthFunction F) (N : ℕ → ℕ) (hN : IsIncSeq N)
    (vs : ℕ → L2)
    (hvs : ∀ k, ‖vs k‖ = 1 ∧
      IsTupleTight F (List.ofFn fun i : Fin (k + 1) => N i) (fun j => vs k j)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : L2, ‖v‖ = 1 ∧ IsSeqTight F N (fun j => v j) ∧
      Filter.Tendsto (fun k => vs (φ k)) Filter.atTop (nhds v) := by
  -- the tail bounds in a uniform shape
  have hT : ∀ k j, j ≤ k → tailSq (fun i => vs k i) (N j) ≤
      ((F (if j = 0 then 0 else N (j - 1)) : ℕ) : ℝ≥0∞)⁻¹ := by
    intro k j hjk
    have h := (hvs k).2 j (by simp; omega)
    rcases j with _ | j
    · simp only [if_true]
      simpa [-List.ofFn_succ] using h
    · simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      simpa [-List.ofFn_succ] using h
  -- coordinatewise compactness
  have hmem : ∀ k, (fun i => vs k i : ℕ → ℂ) ∈
      Set.pi Set.univ (fun _ : ℕ => Metric.closedBall (0 : ℂ) 1) := by
    intro k i _
    rw [mem_closedBall_zero_iff]
    exact (lp.norm_apply_le_norm (by norm_num) (vs k) i).trans (hvs k).1.le
  obtain ⟨a, -, φ, hφ, hlim⟩ :=
    (isCompact_univ_pi fun _ : ℕ => isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hmem
  have hlim' : ∀ i, Filter.Tendsto (fun k => vs (φ k) i) Filter.atTop (nhds (a i)) := by
    intro i
    exact (tendsto_pi_nhds.mp hlim) i
  have hbdd : Bornology.IsBounded (Set.range fun k => vs (φ k)) := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : L2)).mpr ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact (hvs (φ k)).1.le
  have hmemlp : Memℓp a 2 := lp.memℓp_of_tendsto hbdd hlim
  have hφk : ∀ k, k ≤ φ k := fun k => hφ.le_apply
  -- Fatou: the limit has the same tails
  have hfatou : ∀ j, tailSq a (N j) ≤ ((F (if j = 0 then 0 else N (j - 1)) : ℕ) : ℝ≥0∞)⁻¹ := by
    intro j
    rw [tailSq_le_iff]
    intro s hs
    have ht : Filter.Tendsto (fun k => ∑ i ∈ s, (‖vs (φ k) i‖₊ : ℝ≥0∞) ^ 2) Filter.atTop
        (nhds (∑ i ∈ s, (‖a i‖₊ : ℝ≥0∞) ^ 2)) := by
      refine tendsto_finsetSum _ fun i _ => ?_
      have h1 : Filter.Tendsto (fun k => (‖vs (φ k) i‖₊ : ℝ≥0∞)) Filter.atTop
          (nhds (‖a i‖₊ : ℝ≥0∞)) :=
        (ENNReal.continuous_coe.tendsto _).comp ((continuous_nnnorm.tendsto _).comp (hlim' i))
      exact ((ENNReal.continuous_pow 2).tendsto _).comp h1
    refine le_of_tendsto ht ?_
    filter_upwards [Filter.eventually_ge_atTop j] with k hk
    exact (tailSq_le_iff _ _ _).mp (hT (φ k) j (hk.trans (hφk k))) s hs
  -- norm convergence
  have hconv : Filter.Tendsto (fun k => vs (φ k)) Filter.atTop (nhds (⟨a, hmemlp⟩ : L2)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hδ : 0 < ε ^ 2 / 32 := by positivity
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (a := ENNReal.ofReal (ε ^ 2 / 32))
      (ENNReal.ofReal_pos.mpr hδ).ne'
    have hNn : n ≤ F (N n) := (hN.1.le_apply).trans (hF.le_apply)
    have hc : (((F (N n) : ℕ) : ℝ≥0∞))⁻¹ ≤ ENNReal.ofReal (ε ^ 2 / 32) :=
      (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr hNn)).trans hn.le
    have hhead : Filter.Tendsto (fun k => ∑ i ∈ Finset.range (N (n + 1)), ‖vs (φ k) i - a i‖ ^ 2)
        Filter.atTop (nhds (∑ i ∈ Finset.range (N (n + 1)), ‖a i - a i‖ ^ 2)) :=
      tendsto_finsetSum _ fun i _ => (((hlim' i).sub_const (a i)).norm.pow 2)
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at hhead
    have hev := (tendsto_order.1 hhead).2 (ε ^ 2 / 8) (by positivity)
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      (hev.and (Filter.eventually_ge_atTop (n + 1)))
    refine ⟨K, fun k hk => ?_⟩
    obtain ⟨hk1, hk2⟩ := hK k hk
    have htk : tailSq (fun i => vs (φ k) i) (N (n + 1)) ≤ ENNReal.ofReal (ε ^ 2 / 32) := by
      have h := hT (φ k) (n + 1) (hk2.trans (hφk k))
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] at h
      exact h.trans hc
    have hta : tailSq a (N (n + 1)) ≤ ENNReal.ofReal (ε ^ 2 / 32) := by
      have h := hfatou (n + 1)
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] at h
      exact h.trans hc
    rw [dist_eq_norm]
    have hle : ‖vs (φ k) - (⟨a, hmemlp⟩ : L2)‖ ≤ ε / 2 := by
      refine lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) fun s => ?_
      have e1 : ∀ i, ‖(vs (φ k) - (⟨a, hmemlp⟩ : L2)) i‖ ^ (2 : ℝ) =
          ‖vs (φ k) i - a i‖ ^ 2 := by
        intro i
        rw [Real.rpow_two]
        rfl
      rw [ENNReal.toReal_ofNat, Real.rpow_two, Finset.sum_congr rfl fun i _ => e1 i]
      rw [← Finset.sum_filter_add_sum_filter_not s (fun i => i + 1 < N (n + 1))]
      have hA : ∑ i ∈ s.filter (fun i => i + 1 < N (n + 1)), ‖vs (φ k) i - a i‖ ^ 2 ≤
          ε ^ 2 / 8 := by
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => by positivity)
          hk1.le
        intro i hi
        rw [Finset.mem_filter] at hi
        rw [Finset.mem_range]
        omega
      have hB : ∑ i ∈ s.filter (fun i => ¬ i + 1 < N (n + 1)), ‖vs (φ k) i - a i‖ ^ 2 ≤
          ε ^ 2 / 8 := by
        have hs' : ∀ i ∈ s.filter (fun i => ¬ i + 1 < N (n + 1)), N (n + 1) ≤ i + 1 := by
          intro i hi
          rw [Finset.mem_filter] at hi
          omega
        have h1 := real_sum_le_of_enn (fun i => vs (φ k) i) _ _ hδ.le
          ((tailSq_le_iff _ _ _).mp htk _ hs')
        have h2 := real_sum_le_of_enn a _ _ hδ.le ((tailSq_le_iff _ _ _).mp hta _ hs')
        have h3 : ∀ i ∈ s.filter (fun i => ¬ i + 1 < N (n + 1)), ‖vs (φ k) i - a i‖ ^ 2 ≤
            2 * ‖vs (φ k) i‖ ^ 2 + 2 * ‖a i‖ ^ 2 := by
          intro i _
          have hn1 := norm_sub_le (vs (φ k) i) (a i)
          nlinarith [norm_nonneg (vs (φ k) i - a i), norm_nonneg (vs (φ k) i), norm_nonneg (a i),
            sq_nonneg (‖vs (φ k) i‖ - ‖a i‖)]
        calc ∑ i ∈ s.filter (fun i => ¬ i + 1 < N (n + 1)), ‖vs (φ k) i - a i‖ ^ 2
            ≤ ∑ i ∈ s.filter (fun i => ¬ i + 1 < N (n + 1)),
                (2 * ‖vs (φ k) i‖ ^ 2 + 2 * ‖a i‖ ^ 2) := Finset.sum_le_sum h3
          _ = 2 * ∑ i ∈ s.filter (fun i => ¬ i + 1 < N (n + 1)), ‖vs (φ k) i‖ ^ 2 +
                2 * ∑ i ∈ s.filter (fun i => ¬ i + 1 < N (n + 1)), ‖a i‖ ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          _ ≤ ε ^ 2 / 8 := by linarith
      calc _ ≤ ε ^ 2 / 8 + ε ^ 2 / 8 := add_le_add hA hB
        _ ≤ (ε / 2) ^ 2 := by nlinarith [sq_nonneg ε]
    linarith
  refine ⟨φ, hφ, ⟨a, hmemlp⟩, ?_, hfatou, hconv⟩
  have h1 : Filter.Tendsto (fun k => ‖vs (φ k)‖) Filter.atTop (nhds ‖(⟨a, hmemlp⟩ : L2)‖) :=
    hconv.norm
  have h2 : (fun k => ‖vs (φ k)‖) = fun _ => (1 : ℝ) := funext fun k => (hvs (φ k)).1
  rw [h2] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds


end TaoAux_lemma4_ii

open TaoAux_lemma4_ii

theorem solution (F : ℕ → ℕ) (hF : IsGrowthFunction F) (N : ℕ → ℕ) (hN : IsIncSeq N)
    (vs : ℕ → L2)
    (hvs : ∀ k, ‖vs k‖ = 1 ∧ IsTupleTight F (List.ofFn fun i : Fin (k + 1) => N i) (fun j => vs k j)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : L2, ‖v‖ = 1 ∧ IsSeqTight F N (fun j => v j) ∧
      Filter.Tendsto (fun k => vs (φ k)) Filter.atTop (nhds v) :=
  lemma4_ii' F hF N hN vs hvs
