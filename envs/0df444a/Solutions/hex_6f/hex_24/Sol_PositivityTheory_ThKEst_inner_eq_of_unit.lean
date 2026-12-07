-- Prove2me | solution 1 for PositivityTheory.ThKEst.inner_eq_of_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:30:12.744409+00:00
-- url     : https://prove2.me/submissions/a49c0c03-64f7-4295-94f6-41a736d52133

import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_ef.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarAdelicVectorsBoundsPureTensorsSlices
import Definitions.hex_59.hex_a3.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CoefEq
import Theorems.hex_4e.hex_e0.Thm_PositivityTheory_ThKEst_polar_int
import Theorems.hex_a6.hex_e2.Thm_PositivityTheory_ThKEst_memLp_two_schA
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace PositivityTheory.ThKEst
theorem _root_.solution (μ : Measure (κ → AF F)) [μ.IsAddHaarMeasure] (T : Module.End ℂ ((κ → AF F) → ℂ))
    (hp : ∀ φ ∈ schA F κ, T φ ∈ schA F κ) (hu : ∀ φ ∈ schA F κ, ∫⁻ x, ‖T φ x‖ₑ ^ 2 ∂μ = ∫⁻ x, ‖φ x‖ₑ ^ 2 ∂μ)
    {Φ Ψ : (κ → AF F) → ℂ} (hΦ : Φ ∈ schA F κ) (hΨ : Ψ ∈ schA F κ) :
    ∫ x, T Φ x * (starRingEnd ℂ) (T Ψ x) ∂μ = ∫ x, Φ x * (starRingEnd ℂ) (Ψ x) ∂μ := by
  have hI := (schA F κ).smul_mem Complex.I hΨ
  rw [polar_int (memLp_two_schA μ (hp _ hΦ)) (memLp_two_schA μ (hp _ hΨ)),
    polar_int (memLp_two_schA μ hΦ) (memLp_two_schA μ hΨ), ← map_smul, ← map_add, ← map_sub, ← map_add, ← map_sub,
    hu _ (add_mem hΦ hΨ), hu _ (sub_mem hΦ hΨ), hu _ (add_mem hΦ hI), hu _ (sub_mem hΦ hI)]
end PositivityTheory.ThKEst
