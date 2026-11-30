-- Prove2me | solution 1 for GlobalTheory.Dec.ConstTermNorm.continuous_integral_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:31:15.549108+00:00
-- url     : https://prove2.me/submissions/5ff5adcb-3f32-497e-a3ec-2a26c6345bd2

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_a4.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarBallGrowthUnitaryJ
import Definitions.hex_d4.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrableExpNegMulOfSublevelGrowth
import Definitions.hex_f9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarSubgroupBiInvariantStatement
import Definitions.hex_b7.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalVolumeGrowthStatement
import Definitions.hex_15.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilFormulaWithCutoffSubgroupStatement
import Definitions.hex_ff.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryRepMatrixCoefficientBound
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder ContDiff
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.ConstTermNorm
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
namespace GlobalTheory.Dec.ConstTermNorm
theorem _root_.solution (ν : Measure G) (D : G → ℝ) (hDc : Continuous D)
    (hDi : ∀ g, D g⁻¹ = D g) (hDm : ∀ g h, D (g * h) ≤ D g + D h) (c C : ℝ) (hc : 0 ≤ c)
    (hν : Integrable (fun m => Real.exp (-(c * D m))) ν) (a : G → ℂ) (ha : Continuous a)
    (hb : ∀ g, ‖a g‖ ≤ C * Real.exp (-(c * D g))) :
    Continuous (fun g => ∫ m, a (m * g) ∂ν) := by
  have hC : 0 ≤ C := by
    have h1 := hb 1
    have h2 := Real.exp_pos (-(c * D 1))
    nlinarith [norm_nonneg (a 1)]
  refine continuous_iff_continuousAt.2 fun g₀ => ?_
  have hev : ∀ᶠ g in nhds g₀, D g < D g₀ + 1 :=
    hDc.continuousAt.eventually (gt_mem_nhds (lt_add_one (D g₀)))
  refine continuousAt_of_dominated
    (bound := fun m => C * Real.exp (c * (D g₀ + 1)) * Real.exp (-(c * D m))) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun g =>
      (ha.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
  · filter_upwards [hev] with g hg
    refine Filter.Eventually.of_forall fun m => ?_
    have hm : D m ≤ D (m * g) + D g := by
      have h3 := hDm (m * g) g⁻¹
      rwa [mul_inv_cancel_right, hDi] at h3
    have k1 := mul_le_mul_of_nonneg_left hm hc
    have k2 := mul_le_mul_of_nonneg_left hg.le hc
    calc ‖a (m * g)‖ ≤ C * Real.exp (-(c * D (m * g))) := hb _
      _ ≤ C * Real.exp (c * (D g₀ + 1)) * Real.exp (-(c * D m)) := by
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
        nlinarith
  · exact hν.const_mul _
  · exact Filter.Eventually.of_forall fun m =>
      (ha.comp (continuous_const.mul continuous_id)).continuousAt
end GlobalTheory.Dec.ConstTermNorm
