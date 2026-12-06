-- Prove2me | solution 1 for GlobalTheory.EisCont.Smooth.matSmooth_avg
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:42:47.554683+00:00
-- url     : https://prove2.me/submissions/fd23400f-846a-48c2-9a26-dbce1b6f233a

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
import Theorems.hex_5c.hex_c0.Thm_CompanionTheory_D_gk_admitted_Gard_contDiff_Phi
import Theorems.hex_e5.hex_54.Thm_CompanionTheory_D_gk_admitted_Gard_contDiff_integral_comp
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
variable (hj : Continuous j) {ψ : G → ℂ}
include hj
theorem solution (hf : IsBump f) (hψ : Continuous ψ) : MatSmooth j ι (avg j ι μ f ψ) := by
  intro C _
  let v : C(H, C(C, ℂ)) := ContinuousMap.curry ⟨fun p : H × C => ψ (p.2 * j p.1), by fun_prop⟩
  have hq : Continuous fun y => (ι y⁻¹, v y) := (hι.continuous.comp continuous_inv).prodMk v.continuous
  have key := contDiff_integral_comp μ _ (contDiff_Phi (H := C(C, ℂ)) hf.smooth) _ hq fun X₀ => by
    obtain ⟨U, hU, C, hC, h⟩ := hf.supp_local hι h1 X₀
    exact ⟨U, hU, C, hC, fun X hX y hy => by simp only [h X hX y hy, zero_smul]⟩
  refine ⟨_, key, fun c x => ?_⟩
  obtain ⟨hw, hc⟩ := hf.weight hι h1 (ι x)
  refine Eq.trans ?_ ((ContinuousMap.evalCLM (M := ℂ) ℝ c).integral_comp_comm
    ((hw.smul v.continuous).integrable_of_hasCompactSupport (μ := μ) hc.smul_right))
  rw [← integral_mul_left_eq_self _ x]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp [v, ← map_mul, mul_assoc]
