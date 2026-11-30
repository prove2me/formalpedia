-- Prove2me | solution 1 for ExactDynamicSSSP.ExpectedUpdate.theorem_6_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:59:32.072732+00:00
-- url     : https://prove2.me/submissions/b8b537e8-6586-4a81-acf4-fe74bd67a127

import Mathlib
import Theorems.hex_18.hex_f6.Thm_ExactDynamicSSSP_ExpectedUpdate_lemma_6_3
import Theorems.hex_4c.hex_73.Thm_ExactDynamicSSSP_ExpectedUpdate_hopMax_supercritical

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.Glue64

theorem one_le_log {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have : Real.exp 1 ≤ n := le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) h3
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log n := Real.log_le_log (Real.exp_pos 1) this

/-- The real-arithmetic core of Theorem 6.4. -/
theorem ineq (K K' : ℝ) (hK : 0 < K) (hK' : 0 < K') (n m j : ℝ) (L : ℝ) (hn : 1 ≤ n)
    (hL : 1 ≤ L) (hm : 1 ≤ m) (hjm : j ≤ m + 1) (hmK : m ≤ K * n * L) :
    (1 + n * L / m) * (K' * (j / n) * L) ≤ K' * (K + 3) * L ^ 2 := by
  have hnpos : 0 < n := by linarith
  have hmpos : 0 < m := by linarith
  have hj2 : j ≤ 2 * m := by linarith
  have hjn : j / n ≤ (K + 1) * L := by
    rw [div_le_iff₀ hnpos]
    have : 1 ≤ n * L := by nlinarith
    nlinarith
  have h1 : (n * L / m) * (j / n) ≤ 2 * L := by
    have e : (n * L / m) * (j / n) = L * (j / m) := by field_simp
    rw [e]
    have : j / m ≤ 2 := by rw [div_le_iff₀ hmpos]; linarith
    nlinarith
  have e : (1 + n * L / m) * (K' * (j / n) * L) = K' * L * ((j / n) + (n * L / m) * (j / n)) := by
    ring
  rw [e]
  have : (j / n) + (n * L / m) * (j / n) ≤ (K + 3) * L := by nlinarith
  calc K' * L * ((j / n) + (n * L / m) * (j / n)) ≤ K' * L * ((K + 3) * L) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = K' * (K + 3) * L ^ 2 := by ring

end ExactDynamicSSSP.ExpectedUpdate.Glue64

open ExactDynamicSSSP.ExpectedUpdate ExactDynamicSSSP.ExpectedUpdate.Glue64 in
theorem solution (C : ℝ) (hC : 0 < C) (ε K : ℝ) (hε : 0 < ε) (hK : 0 < K) :
    ∃ K' : ℝ, 0 < K' ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 3 ≤ n →
      ∀ (s : Fin n) (m₀ : ℕ) (ops : ℕ → UpdKind) (t : ℕ), ValidOps n m₀ ops (t + 1) →
        (1 + ε) * n ≤ (edgeCount m₀ ops t : ℝ) →
        (edgeCount m₀ ops t : ℝ) ≤ K * n * Real.log n →
          expectedWork n C s m₀ ops t ≤ ENNReal.ofReal (K' * Real.log n ^ 2) := by
  obtain ⟨K3, hK3, n3, h3⟩ := lemma_6_3 C hC
  obtain ⟨Ks, hKs, ns, hs⟩ := hopMax_supercritical C hC ε (K + 1) hε (by linarith)
  refine ⟨K3 * (1 + Ks * (K + 3)), by positivity, max n3 ns, ?_⟩
  intro n hn hn3 s m₀ ops t hv hm1 hm2
  have hn3' : n3 ≤ n := le_trans (le_max_left _ _) hn
  have hns : ns ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hL1 := one_le_log hn3
  have h3' := h3 n hn3' hn3 s m₀ ops t hv
  generalize hm : edgeCount m₀ ops t = m at h3' hm1 hm2
  have hmR : (1 : ℝ) ≤ m := by nlinarith
  have hm1' : 1 ≤ m := by exact_mod_cast hmR
  have hsup : (Jset n m).sup (fun j => ∫⁻ g, (hopMax s g : ℝ≥0∞) ∂(gnm n C j)) ≤
      ENNReal.ofReal (Ks * (((m : ℝ) + 1) / n) * Real.log n) := by
    refine Finset.sup_le fun j hj => ?_
    simp only [Jset, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hj
    obtain ⟨hjm, h1, h2⟩ := hj
    have hjm1 : (m : ℝ) ≤ j ∧ (j : ℝ) ≤ m + 1 := by
      rcases hjm with rfl | rfl
      · exact ⟨le_rfl, by linarith⟩
      · push_cast; exact ⟨by linarith, le_rfl⟩
    have hjlo : (1 + ε) * n ≤ (j : ℝ) := by linarith
    have hjhi : (j : ℝ) ≤ (K + 1) * n * Real.log n := by
      have : (1 : ℝ) ≤ n * Real.log n := by nlinarith
      nlinarith
    refine (hs n hns s j hjlo hjhi h2).trans (ENNReal.ofReal_le_ofReal ?_)
    have : (j : ℝ) / n ≤ ((m : ℝ) + 1) / n := div_le_div_of_nonneg_right hjm1.2 hnpos.le
    have hL0 : 0 ≤ Real.log n := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hKs.le]
  refine (h3'.2 hm1').trans ?_
  calc ENNReal.ofReal K3 * (1 + ENNReal.ofReal (1 + n * Real.log n / m) *
        (Jset n m).sup (fun j => ∫⁻ g, (hopMax s g : ℝ≥0∞) ∂(gnm n C j)))
      ≤ ENNReal.ofReal K3 * (ENNReal.ofReal 1 + ENNReal.ofReal (1 + n * Real.log n / m) *
          ENNReal.ofReal (Ks * (((m : ℝ) + 1) / n) * Real.log n)) := by
        rw [ENNReal.ofReal_one]; gcongr
    _ = ENNReal.ofReal (K3 * (1 + (1 + n * Real.log n / m) *
          (Ks * (((m : ℝ) + 1) / n) * Real.log n))) := by
        have hL0 : 0 ≤ Real.log n := by linarith
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by norm_num) (by positivity),
          ← ENNReal.ofReal_mul hK3.le]
    _ ≤ ENNReal.ofReal (K3 * (1 + Ks * (K + 3)) * Real.log n ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        have key := ineq K Ks hK hKs n m (m + 1) (Real.log n) hn1 hL1 hmR le_rfl hm2
        have hL2 : 1 ≤ Real.log n ^ 2 := by nlinarith
        have e : K3 * (1 + Ks * (K + 3)) * Real.log n ^ 2 =
            K3 * (Real.log n ^ 2 + Ks * (K + 3) * Real.log n ^ 2) := by ring
        rw [e]
        apply mul_le_mul_of_nonneg_left _ hK3.le
        linarith
