-- Prove2me | solution 1 for PrivPrivSPA.small_price_single_large_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:19:50.509282+00:00
-- url     : https://prove2.me/submissions/7742c329-0770-4e2f-ba4a-a09abab261d8

import Theorems.hex_82.hex_11.Thm_PrivPrivSPA_min_pair_le_secmax
open PrivPrivSPA ProbabilityTheory MeasureTheory
theorem solution {N : ℕ} [Nonempty (Fin N)] {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (b : Ω → Fin N → ℝ) (hb : Measurable b) (hind : iIndepFun (fun i ω => b ω i) μ)
    (hnon : ∀ᵐ ω ∂μ, 0 ≤ secmax (b ω)) (hi : Integrable (fun ω => secmax (b ω)) μ)
    (t γ : ℝ) (ht : 0 < t) (hγ : 0 < γ) (hsmall : (∫ ω, secmax (b ω) ∂μ) < t*γ^2) :
    ∃ k : Fin N, ∀ j ≠ k, μ.real {ω | t ≤ b ω j} < γ := by
  classical
  let E (j : Fin N) := {ω | t ≤ b ω j}
  have hm (i) : MeasurableSet (E i) := measurableSet_le measurable_const ((measurable_pi_apply i).comp hb)
  by_cases h : ∃ k : Fin N, γ ≤ μ.real (E k)
  · obtain ⟨k,hk⟩ := h
    refine ⟨k,fun j hj => ?_⟩
    by_contra! hj'
    have he : μ.real (E j ∩ E k) = μ.real (E j)*μ.real (E k) :=
      congrArg ENNReal.toReal ((hind.indepFun hj).measure_inter_preimage_eq_mul (Set.Ici t) (Set.Ici t) measurableSet_Ici measurableSet_Ici) |>.trans ENNReal.toReal_mul
    have hpoint : (E j ∩ E k).indicator (fun _ => t) ≤ᵐ[μ] fun ω => secmax (b ω) := by
      filter_upwards [hnon] with ω hv
      by_cases h : ω ∈ E j ∩ E k
      · simpa [Set.indicator_of_mem h] using (le_min h.1 h.2).trans (min_pair_le_secmax (b ω) j k hj)
      · simpa [Set.indicator_of_notMem h] using hv
    have H := integral_mono_ae ((integrable_const t).indicator ((hm j).inter (hm k))) hi hpoint
    rw [integral_indicator_const t ((hm j).inter (hm k)),smul_eq_mul,he] at H
    have H' := mul_le_mul (show γ ≤ μ.real (E j) from hj') hk hγ.le measureReal_nonneg
    exact (not_lt_of_ge (by simpa [pow_two,mul_comm t] using (mul_le_mul_of_nonneg_right H' ht.le).trans H)) hsmall
  · exact ⟨Classical.arbitrary _,fun j _ => lt_of_not_ge (fun hj => h ⟨j,hj⟩)⟩
