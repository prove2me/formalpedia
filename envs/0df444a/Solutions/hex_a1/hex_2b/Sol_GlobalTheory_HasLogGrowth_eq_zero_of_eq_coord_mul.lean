-- Prove2me | solution 1 for GlobalTheory.HasLogGrowth.eq_zero_of_eq_coord_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:59:34.770526+00:00
-- url     : https://prove2.me/submissions/9af55467-7f3f-4a62-bc7b-112d0f7deb66

import Mathlib
import Definitions.hex_47.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SmulOneLeAndLeSmulOneIffEigenvalues
import Definitions.hex_b2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NeZeroOnHyperplaneOfEventuallyNeZero
import Definitions.hex_d4.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ContinuousNormMulOneAddAbsLogPow
import Theorems.hex_ad.hex_31.Thm_GlobalTheory_continuous_norm_mul_one_add_abs_log_pow
import Theorems.hex_0d.hex_d7.Thm_GlobalTheory_HasLogGrowth_comp
import Theorems.hex_60.hex_dc.Thm_GlobalTheory_IsLogBoundedScalar_comp
import Theorems.hex_6c.hex_c9.Thm_GlobalTheory_IsLogBounded_comp
import Theorems.hex_85.hex_39.Thm_GlobalTheory_notMem_coordDivisor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Matrix Set
open scoped ComplexOrder MatrixOrder
namespace GlobalTheory
section
open Filter Metric Function Asymptotics
open scoped Topology
variable {ι : Type*} [Fintype ι] {S : Finset ι} {U : Set (ι → ℂ)}
private theorem tendsto_ite_eq_zero_nhds_zero {α : Type*} (p : α → ℂ) :
    Tendsto (fun t : ℂ => fun j => if p j = 0 then t else p j) (𝓝 0) (𝓝 p) := by
  have hc : Continuous (fun t : ℂ => fun j => if p j = 0 then t else p j) :=
    continuous_pi fun j => by split_ifs <;> fun_prop
  refine hc.tendsto' 0 p ?_
  funext j
  split_ifs with h
  exacts [h.symm, rfl]
private theorem ite_eq_zero_notMem_coordDivisor {α : Type*} (S : Finset α) (p : α → ℂ) {t : ℂ} (ht : t ≠ 0) :
    (fun j => if p j = 0 then t else p j) ∉ coordDivisor S id := by
  rw [notMem_coordDivisor]
  intro j _
  show (if p j = 0 then t else p j) ≠ 0
  split_ifs with h
  exacts [ht, h]
end
end GlobalTheory
end

set_option autoImplicit false
open Matrix Set
open scoped ComplexOrder MatrixOrder
open GlobalTheory
open Filter Metric Function Asymptotics
open scoped Topology
variable {ι : Type*} [Fintype ι] {S : Finset ι} {U : Set (ι → ℂ)}
namespace GlobalTheory
namespace HasLogGrowth
theorem _root_.solution (hU : IsOpen U) {f h : (ι → ℂ) → ℂ}
    (hf : HasLogGrowth S id U f) (hh : ContinuousOn h U) {k : ι}
    (he : ∀ z ∈ U, z ∉ coordDivisor S id → h z = z k * f z) {p : ι → ℂ} (hp : p ∈ U)
    (hk : p k = 0) : h p = 0 := by
  obtain ⟨K, hK, hpK, hKU⟩ := exists_compact_subset hU hp
  obtain ⟨C, N, hC, hb⟩ := hf.exists_one_le hKU hK
  set γ : ℂ → ι → ℂ := fun t j => if p j = 0 then t else p j with hγdef
  have hγ : Tendsto γ (𝓝[≠] 0) (𝓝 p) := (tendsto_ite_eq_zero_nhds_zero p).mono_left nhdsWithin_le_nhds
  obtain ⟨M, hM, key⟩ : ∃ M : ℝ, 1 ≤ M ∧
      ∀ t : ℂ, GlobalTheory.lwP₂ S (id (γ t)) ≤ M * (1 + |Real.log ‖t‖|) := by
    have hsum : 0 ≤ ∑ j ∈ S, |Real.log ‖p j‖| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hc : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨1 + ∑ j ∈ S, |Real.log ‖p j‖| + S.card, by linarith, fun t => ?_⟩
    have hs : ∑ j ∈ S, |Real.log ‖γ t j‖| ≤ ∑ j ∈ S, (|Real.log ‖p j‖| + |Real.log ‖t‖|) :=
      Finset.sum_le_sum fun j _ => by
        by_cases hj : p j = 0
        · simp only [hγdef, hj, if_true, norm_zero, Real.log_zero, abs_zero, zero_add, le_refl]
        · simp only [hγdef, hj, if_false]
          linarith [abs_nonneg (Real.log ‖t‖)]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
    have hL := abs_nonneg (Real.log ‖t‖)
    show 1 + ∑ j ∈ S, |Real.log ‖γ t j‖| ≤ _
    nlinarith [mul_nonneg hsum hL]
  have h1 : Tendsto (fun t => h (γ t)) (𝓝[≠] 0) (𝓝 (h p)) :=
    (hh.continuousAt (hU.mem_nhds hp)).tendsto.comp hγ
  have h2 : Tendsto (fun t => h (γ t)) (𝓝[≠] 0) (𝓝 0) := by
    have hφ := ((continuous_norm_mul_one_add_abs_log_pow N).tendsto' 0 0 (by simp)).const_mul
      (C * M ^ N)
    rw [mul_zero] at hφ
    refine squeeze_zero_norm' ?_ (hφ.mono_left nhdsWithin_le_nhds)
    filter_upwards [hγ (mem_interior_iff_mem_nhds.mp hpK), self_mem_nhdsWithin] with t htK ht0
    have hB : γ t ∉ coordDivisor S id := ite_eq_zero_notMem_coordDivisor S p ht0
    rw [he (γ t) (hKU htK) hB]
    have hk' : γ t k = t := by simp only [hγdef, hk, if_true]
    rw [hk', norm_mul]
    have hW0 : 0 ≤ GlobalTheory.lwP₂ S (id (γ t)) := (logWeight_pos _ _).le
    have hL := abs_nonneg (Real.log ‖t‖)
    have h3 : ‖f (γ t)‖ ≤ C * M ^ N * (1 + |Real.log ‖t‖|) ^ (N + 1) := by
      calc ‖f (γ t)‖ ≤ C * GlobalTheory.lwP₂ S (id (γ t)) ^ N := hb _ htK hB
        _ ≤ C * (M * (1 + |Real.log ‖t‖|)) ^ N :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW0 (key t) N) (by linarith)
        _ = C * M ^ N * (1 + |Real.log ‖t‖|) ^ N := by rw [mul_pow, mul_assoc]
        _ ≤ C * M ^ N * (1 + |Real.log ‖t‖|) ^ (N + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (Nat.le_succ N))
              (mul_nonneg (by linarith) (pow_nonneg (by linarith) _))
    calc ‖t‖ * ‖f (γ t)‖ ≤ ‖t‖ * (C * M ^ N * (1 + |Real.log ‖t‖|) ^ (N + 1)) :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ = C * M ^ N * (‖t‖ * (1 + |Real.log ‖t‖|) ^ (N + 1)) := by ring
  exact tendsto_nhds_unique h1 h2
end HasLogGrowth
end GlobalTheory
