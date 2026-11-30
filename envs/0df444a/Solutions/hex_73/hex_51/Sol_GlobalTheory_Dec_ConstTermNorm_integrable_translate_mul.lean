-- Prove2me | solution 1 for GlobalTheory.Dec.ConstTermNorm.integrable_translate_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:26:52.270618+00:00
-- url     : https://prove2.me/submissions/4fa75501-36af-4d36-9c8f-4b9738a1e668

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
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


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
theorem _root_.solution (ν μ : Measure G) [SFinite ν] [SFinite μ] (D : G → ℝ) (hD0 : ∀ g, 0 ≤ D g)
    (hDi : ∀ g, D g⁻¹ = D g) (hDm : ∀ g h, D (g * h) ≤ D g + D h) (c C C' : ℝ) (hc : 0 ≤ c)
    (hν : Integrable (fun m => Real.exp (-(c / 2 * D m))) ν)
    (hμ : Integrable (fun m => Real.exp (-(c / 2 * D m))) μ) (a b : G → ℂ) (ha : Continuous a) (hb : Continuous b)
    (hab : ∀ g, ‖a g‖ ≤ C * Real.exp (-(c * D g))) (hbb : ∀ g, ‖b g‖ ≤ C' * Real.exp (-(c * D g))) :
    Integrable (fun p : G × G => a (p.1 * p.2) * b p.2) (ν.prod μ) := by
  have hC : 0 ≤ C := by
    have h1 := hab 1
    have h2 := Real.exp_pos (-(c * D 1))
    nlinarith [norm_nonneg (a 1)]
  have hC' : 0 ≤ C' := by
    have h1 := hbb 1
    have h2 := Real.exp_pos (-(c * D 1))
    nlinarith [norm_nonneg (b 1)]
  have hmeas : AEStronglyMeasurable (fun p : G × G => a (p.1 * p.2) * b p.2) (ν.prod μ) :=
    ((ha.comp continuous_mul).mul (hb.comp continuous_snd)).aestronglyMeasurable
  refine Integrable.mono' ((hν.mul_prod hμ).const_mul (C * C')) hmeas
    (Filter.Eventually.of_forall fun p => ?_)
  obtain ⟨m, y⟩ := p
  have hm : D m ≤ D (m * y) + D y := by
    have h3 := hDm (m * y) y⁻¹
    rwa [mul_inv_cancel_right, hDi] at h3
  have k0 := mul_nonneg hc (hD0 (m * y))
  have k1 := mul_le_mul_of_nonneg_left hm hc
  show ‖a (m * y) * b y‖ ≤ C * C' * (Real.exp (-(c / 2 * D m)) * Real.exp (-(c / 2 * D y)))
  rw [norm_mul]
  calc ‖a (m * y)‖ * ‖b y‖ ≤ (C * Real.exp (-(c * D (m * y)))) * (C' * Real.exp (-(c * D y))) :=
        mul_le_mul (hab _) (hbb _) (norm_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)
    _ = C * C' * Real.exp (-(c * D (m * y)) + -(c * D y)) := by rw [Real.exp_add]; ring
    _ ≤ C * C' * (Real.exp (-(c / 2 * D m)) * Real.exp (-(c / 2 * D y))) := by
        rw [← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_nonneg hC hC')
        nlinarith
end GlobalTheory.Dec.ConstTermNorm
