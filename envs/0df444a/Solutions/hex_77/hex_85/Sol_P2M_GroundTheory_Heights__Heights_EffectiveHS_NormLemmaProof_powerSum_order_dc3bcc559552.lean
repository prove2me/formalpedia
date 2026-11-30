-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_powerSum_order_dc3bcc559552
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:53:02.492517+00:00
-- url     : https://prove2.me/submissions/2286e6e1-6e62-456a-8409-b60b77392a0b

import Mathlib
import Definitions.hex_6c.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShare
import Definitions.hex_7a.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNormLemmaX
import Theorems.hex_01.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_normSq_smul_e76505b6bdae
import Theorems.hex_e7.hex_76.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_exists_sheets_e7ade338ab36

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Filter Topology Metric Set
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.NormLemmaProof
variable {n : ℕ} {MS : Type} [TopologicalSpace MS]
namespace GroundTheory.Heights₂.Heights.EffectiveHS.NormLemmaProof
theorem _root_.solution {z : MS → (Fin n → ℂ)} {B : Set (Fin n → ℂ)} {δ : ℕ} {u : MS → ℂ}
    {m : ℕ} (hB : IsOpen B) (hcov : IsCoveringOfDegree z B δ)
    (horder : ∀ p, z p = 0 → OrderGT z u p m) (h0B : (0 : Fin n → ℂ) ∈ B) (v : Fin n → ℂ)
    {j : ℕ} (hj : 1 ≤ j) :
    ∃ K : ℝ, ∀ᶠ t in 𝓝 (0 : ℂ), ‖∑ᶠ q ∈ z ⁻¹' {t • v}, u q ^ j‖ ≤ K * ‖t‖ ^ (m * j + 1) := by
  obtain ⟨hz, hc, hdeg⟩ := hcov
  obtain ⟨ι, _, σ, W, hWo, hxW, hσc, hσz, hσb⟩ :=
    exists_sheets hB hz hc h0B (Set.finite_of_encard_eq_coe (hdeg _ h0B))
  choose Ci hCi using fun i => horder (σ i 0) (hσz 0 hxW i)
  set s := Real.sqrt (normSq v) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨∑ i, (max (Ci i) 0 * s ^ (m + 1)) ^ j, ?_⟩
  have hL : Tendsto (fun t : ℂ => t • v) (𝓝 0) (𝓝 0) := by
    have hline : Continuous fun t : ℂ => t • v := continuous_id.smul continuous_const
    have h1 := hline.tendsto 0
    rwa [zero_smul] at h1
  have hW' : ∀ᶠ t in 𝓝 (0 : ℂ), t • v ∈ W := hL.eventually (hWo.mem_nhds hxW)
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℂ), ‖t‖ ≤ 1 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with t ht
    simpa using ht
  have hsh : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ i, ‖u (σ i (t • v))‖ ≤
      Ci i * Real.sqrt (normSq (z (σ i (t • v)) - z (σ i 0))) ^ (m + 1) := by
    refine Filter.eventually_all.2 fun i => ?_
    have hσ0 : ContinuousAt (σ i) 0 := (hσc i).continuousAt (hWo.mem_nhds hxW)
    exact (hσ0.tendsto.comp hL).eventually (hCi i)
  filter_upwards [hW', hsmall, hsh] with t ht ht1 htb
  have h1 := finsum_mem_eq_of_bijOn (f := fun i => u (σ i (t • v)) ^ j)
    (g := fun q => u q ^ j) (fun i => σ i (t • v)) (hσb _ ht) (fun i _ => rfl)
  rw [← h1, finsum_mem_univ, finsum_eq_sum_of_fintype]
  have hτ := norm_nonneg t
  have hpow : ‖t‖ ^ ((m + 1) * j) ≤ ‖t‖ ^ (m * j + 1) :=
    pow_le_pow_of_le_one hτ ht1 (by rw [add_mul, one_mul]; omega)
  calc ‖∑ i, u (σ i (t • v)) ^ j‖ ≤ ∑ i, ‖u (σ i (t • v)) ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ i, (max (Ci i) 0 * s ^ (m + 1)) ^ j * ‖t‖ ^ ((m + 1) * j) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_pow, pow_mul, ← mul_pow]
        gcongr
        have hzi : z (σ i (t • v)) = t • v := hσz _ ht i
        have hz0 : z (σ i 0) = 0 := hσz 0 hxW i
        have hsq : Real.sqrt (normSq (z (σ i (t • v)) - z (σ i 0))) = ‖t‖ * s := by
          rw [hzi, hz0, sub_zero, normSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hτ]
        calc ‖u (σ i (t • v))‖ ≤ Ci i * Real.sqrt (normSq (z (σ i (t • v)) - z (σ i 0))) ^ (m + 1) :=
              htb i
          _ ≤ max (Ci i) 0 * (‖t‖ * s) ^ (m + 1) := by
              rw [hsq]
              exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          _ = max (Ci i) 0 * s ^ (m + 1) * ‖t‖ ^ (m + 1) := by ring
    _ ≤ ∑ i, (max (Ci i) 0 * s ^ (m + 1)) ^ j * ‖t‖ ^ (m * j + 1) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (∑ i, (max (Ci i) 0 * s ^ (m + 1)) ^ j) * ‖t‖ ^ (m * j + 1) := by
        rw [Finset.sum_mul]
end GroundTheory.Heights₂.Heights.EffectiveHS.NormLemmaProof
