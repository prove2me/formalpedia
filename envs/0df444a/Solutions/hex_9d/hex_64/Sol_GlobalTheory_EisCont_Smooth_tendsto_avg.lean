-- Prove2me | solution 1 for GlobalTheory.EisCont.Smooth.tendsto_avg
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:17:28.527483+00:00
-- url     : https://prove2.me/submissions/973339b7-00d6-4941-b61c-c482249a3e9f

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_6c.hex_e8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinContinuationOfDoublingMethod_c7975a4d50dc59a4
import Definitions.hex_8d.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixSDblDecZero
import Definitions.hex_22.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EventuallyOnto
import Definitions.hex_78.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedKFiniteFiniteDimensional
import Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsClosedEmbeddingOfLocallyCompact
import Definitions.hex_e0.hex_3b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_Garding
import Definitions.hex_2e.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedSectionSmooth
import Theorems.hex_6a.hex_3d.Thm_GlobalTheory_EisCont_Smooth_IsBump_weight
import Theorems.hex_83.hex_fd.Thm_GlobalTheory_EisCont_Smooth_integrable_avg
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology Set Filter GlobalTheory.Doubling GlobalTheory.EisCont
open CompanionTheory.D.gk.admitted.Gard (contDiff_integral_comp contDiff_Phi isCompact_mul_inv integral_mul_right_of_conj)
open scoped ContDiff NNReal
open GlobalTheory GlobalTheory.EisCont GlobalTheory.EisCont.Smooth
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] {N : ℕ}
  (j : H →* G) (ι : H →* Matrix (Fin N) (Fin N) ℂ)
variable {j ι} {φ : G → ℂ}
variable [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
variable {f : Matrix (Fin N) (Fin N) ℂ → ℝ} (hι : IsEmbedding ι) (h1 : ∀ y, ‖(ι y).det‖ = 1)
include hι h1
variable [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure]
variable (hj : Continuous j) {ψ : G → ℂ}
include hj
theorem solution {f : ℕ → Matrix (Fin N) (Fin N) ℂ → ℝ} (hf : ∀ i, IsBump (f i))
    (hs : ∀ i X, f i X ≠ 0 → X ∈ Metric.ball 1 (1 / (i + 1 : ℝ))) (hm : ∀ i, ∫ y, f i (ι y⁻¹ * 1) ∂μ = 1)
    (hψ : Continuous ψ) (g : G) : Tendsto (fun i => avg j ι μ (f i) ψ g) atTop (𝓝 (ψ g)) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => ?_
  have hV : {y : H | ‖ψ (g * j y⁻¹) - ψ g‖ < ε} ∈ 𝓝 1 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hε)
  rw [hι.isInducing.nhds_eq_comap, map_one, mem_comap] at hV
  obtain ⟨U, hU, hUV⟩ := hV
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hr)] with i hi
  obtain ⟨hw, hc⟩ := (hf i).weight hι h1 1
  have hI : Integrable (fun y => f i (ι y⁻¹ * 1)) μ := hw.integrable_of_hasCompactSupport hc
  have e : avg j ι μ (f i) ψ g - ψ g = ∫ y, f i (ι y⁻¹ * 1) • (ψ (g * j y) - ψ g) ∂μ := by
    simp only [smul_sub]
    rw [integral_sub (integrable_avg hι h1 μ hj (hf i) hψ g) (hI.smul_const _), integral_smul_const, hm, one_smul, avg]
  rw [mem_closedBall_iff_norm, e]
  refine (norm_integral_le_of_norm_le (hI.mul_const ε) (.of_forall fun y => ?_)).trans
    (by rw [integral_mul_const, hm, one_mul])
  rw [norm_smul, Real.norm_of_nonneg ((hf i).nonneg _)]
  by_cases hy : f i (ι y⁻¹ * 1) = 0
  · simp only [hy, zero_mul, le_rfl]
  · have := hUV (a := y⁻¹) (hrU (Metric.ball_subset_ball hi.le (by simpa only [mul_one] using hs i _ hy)))
    exact mul_le_mul_of_nonneg_left (by simpa only [mem_setOf_eq, inv_inv] using le_of_lt (mem_setOf.1 this)) ((hf i).nonneg _)
