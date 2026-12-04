-- Prove2me | solution 1 for MultitaskContracts.corollary_10
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T12:26:40.077053+00:00
-- url     : https://prove2.me/submissions/31e550ff-710d-4d12-8ca9-bb7503f6834f

import Mathlib
import Definitions.hex_9a.hex_b5.Def_MultitaskContracts_Instance
import Definitions.hex_79.hex_22.Def_MultitaskContracts_bundle

open MultitaskContracts

/-- Per-task utility: `p_k t_k − c_k` under effort, `q_k t_k` under shirking. -/
noncomputable def cor10_f {K : Type*} [Fintype K] [DecidableEq K] (I : Instance K)
    (tk : K → ℝ) (S : Finset K) (k : K) : ℝ :=
  if k ∈ S then I.p k * tk k - I.c k else I.q k * tk k

/-- By the marginals (eq. (1)), the agent's utility under `Y ↦ ∑_{k∈Y} t_k` is `∑_k f_k(S)`. -/
theorem cor10_utility {K : Type*} [Fintype K] [DecidableEq K] (I : Instance K)
    (tk : K → ℝ) (S : Finset K) :
    I.toSetting.expect S (fun Y => ∑ k ∈ Y, tk k) - I.toSetting.cost S =
      ∑ k, cor10_f I tk S k := by
  have hmarg : ∀ k, ∑ Y, I.P S Y * (if k ∈ Y then tk k else 0) =
      (if k ∈ S then I.p k else I.q k) * tk k := by
    intro k
    simp_rw [mul_ite, mul_zero]
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    split_ifs with hk
    · rw [I.marginal_mem S k hk]
    · rw [I.marginal_not_mem S k hk]
  have hY : ∀ Y : Finset K, ∑ k ∈ Y, tk k = ∑ k, if k ∈ Y then tk k else 0 := by
    intro Y; rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hexp : I.toSetting.expect S (fun Y => ∑ k ∈ Y, tk k) =
      ∑ k, (if k ∈ S then I.p k else I.q k) * tk k := by
    simp only [ContractSetting.expect, Instance.toSetting]
    simp_rw [hY, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [hmarg]
  rw [hexp]
  simp only [Instance.toSetting, Instance.cost, cor10_f]
  have hc : ∑ k ∈ S, I.c k = ∑ k, if k ∈ S then I.c k else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hc, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

theorem solution {K : Type*} [Fintype K] [DecidableEq K] (I : Instance K) :
    ∃ t ∈ bundle K, I.Implements t Finset.univ := by
  set tk : K → ℝ := fun k => I.c k / (I.p k - I.q k) with htk
  refine ⟨fun Y => ∑ k ∈ Y, tk k, fun Y => Finset.sum_nonneg fun k _ =>
    div_nonneg (I.c_pos k).le (sub_pos.2 (I.q_lt_p k)).le, ?_⟩
  intro S'
  rw [cor10_utility, cor10_utility]
  have : ∀ k, cor10_f I tk S' k = cor10_f I tk Finset.univ k := by
    intro k
    have hpq : I.p k - I.q k ≠ 0 := (sub_pos.2 (I.q_lt_p k)).ne'
    have e : I.p k * tk k - I.c k = I.q k * tk k := by
      simp only [htk]; field_simp; ring
    by_cases b : k ∈ S' <;> simp [cor10_f, b, e]
  simp_rw [this]; exact le_refl _
