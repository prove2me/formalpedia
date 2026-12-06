-- Prove2me | solution 1 for GlobalTheory.EisCont.Smooth.avg_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:39:43.633375+00:00
-- url     : https://prove2.me/submissions/710d4586-1fe7-4930-90fd-c086dbc78b7b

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
import Theorems.hex_6b.hex_41.Thm_CompanionTheory_D_gk_admitted_Gard_integral_mul_right_of_conj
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
omit [TopologicalSpace G] [IsTopologicalGroup G] hj
theorem solution (hf : IsBump f) {k : G} {κ : H} (hκ : ι κ ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hk : ∀ y, k * j y = j (κ * y * κ⁻¹) * k) (g : G) : avg j ι μ f ψ (g * k) = avg j ι μ f (fun x => ψ (x * k)) g := by
  obtain ⟨hw, hc⟩ := hf.weight hι h1 1
  have e : (ι κ)ᴴ = ι κ⁻¹ :=
    (Matrix.inv_eq_left_inv (Matrix.mem_unitaryGroup_iff'.1 hκ)).symm.trans
      (Matrix.inv_eq_left_inv (by rw [← map_mul, inv_mul_cancel, map_one]))
  have e2 : ∀ y, f (ι (κ * y * κ⁻¹)⁻¹ * 1) = f (ι y⁻¹ * 1) := fun y => by
    rw [← hf.conj _ hκ, e]
    simp [← map_mul, mul_assoc]
  rw [avg, avg, ← integral_mul_right_of_conj μ hw hc (fun _ => hf.nonneg _) (by simpa using hf.one) κ⁻¹
    (by simpa only [inv_inv] using e2) fun y => f (ι y⁻¹ * 1) • ψ (g * j y * k),
    ← integral_mul_left_eq_self (fun y => f (ι (y * κ⁻¹)⁻¹ * 1) • ψ (g * j (y * κ⁻¹) * k)) κ]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [e2, mul_assoc g, hk]
