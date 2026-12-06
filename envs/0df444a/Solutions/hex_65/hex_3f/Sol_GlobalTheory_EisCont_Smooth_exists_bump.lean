-- Prove2me | solution 1 for GlobalTheory.EisCont.Smooth.exists_bump
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:44:49.972511+00:00
-- url     : https://prove2.me/submissions/9bb1c865-188d-4527-b02c-99d0d0cb380e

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
import Theorems.hex_87.hex_2b.Thm_CompanionTheory_D_gk_admitted_Gard_exists_bump
import Theorems.hex_a1.hex_28.Thm_GlobalTheory_EisCont_Smooth_IsBump_supp_local
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open MeasureTheory Matrix Topology Set Filter GlobalTheory.Doubling GlobalTheory.EisCont
open CompanionTheory.D.gk.admitted.Gard (contDiff_integral_comp contDiff_Phi isCompact_mul_inv integral_mul_right_of_conj)
open scoped ContDiff NNReal
namespace GlobalTheory.EisCont.Smooth
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section Abstract
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] {N : ℕ}
  (j : H →* G) (ι : H →* Matrix (Fin N) (Fin N) ℂ)
variable {j ι} {φ : G → ℂ}
variable [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
variable {f : Matrix (Fin N) (Fin N) ℂ → ℝ} (hι : IsEmbedding ι) (h1 : ∀ y, ‖(ι y).det‖ = 1)
include hι h1
theorem IsBump.weight (hf : IsBump f) (X : Matrix (Fin N) (Fin N) ℂ) :
    (Continuous fun y => f (ι y⁻¹ * X)) ∧ HasCompactSupport fun y => f (ι y⁻¹ * X) :=
  let ⟨_, hU, _, hC, h⟩ := hf.supp_local hι h1 X
  ⟨hf.smooth.continuous.comp ((hι.continuous.comp continuous_inv).mul continuous_const),
    .intro hC (h X (mem_of_mem_nhds hU))⟩
end Abstract
end GlobalTheory.EisCont.Smooth
end
end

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
theorem solution {V : Set (Matrix (Fin N) (Fin N) ℂ)} (hV : V ∈ 𝓝 1) :
    ∃ f, IsBump f ∧ (∀ X, f X ≠ 0 → X ∈ V) ∧ ∫ y, f (ι y⁻¹ * 1) ∂μ = 1 := by
  have hD : {y : Matrix (Fin N) (Fin N) ℂ | y.det ≠ 0} ∈ 𝓝 (1 : Matrix (Fin N) (Fin N) ℂ) :=
    (isOpen_ne_fun continuous_id.matrix_det continuous_const).mem_nhds (by simp)
  obtain ⟨f, S, hf, h0, hf1, hS, hSW, hfS, hk⟩ := CompanionTheory.D.gk.admitted.Gard.exists_bump (inter_mem hV hD)
  have hb : IsBump f := ⟨hf, h0, hf1, ⟨S, hS, fun B hB => (hSW hB).2, hfS⟩, hk⟩
  obtain ⟨hw, hc⟩ := hb.weight hι h1 1
  have hpos := hw.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) (x := 1) hc (fun _ => h0 _) (by simpa using hf1)
  refine ⟨fun X => (∫ y, f (ι y⁻¹ * 1) ∂μ)⁻¹ * f X, ⟨contDiff_const.mul hf, fun X => mul_nonneg (inv_pos.2 hpos).le (h0 X),
    mul_ne_zero (inv_pos.2 hpos).ne' hf1, ⟨S, hS, fun B hB => (hSW hB).2, fun X h => hfS X (right_ne_zero_of_mul h)⟩,
    fun k h X => by rw [hk k h]⟩, fun X h => (hSW (hfS X (right_ne_zero_of_mul h))).1, ?_⟩
  rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']
