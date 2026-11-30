-- Prove2me | solution 1 for GlobalTheory.TorusLip.decay_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:35:11.512131+00:00
-- url     : https://prove2.me/submissions/7b061568-a0ba-47ca-8177-ca141f8767d6

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_fe.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasis
import Definitions.hex_19.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryRepMatrixCoefficientBoundStatement
import Definitions.hex_f9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarSubgroupBiInvariantStatement
import Definitions.hex_b7.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalVolumeGrowthStatement
import Definitions.hex_4b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneParameterConjugationBound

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
open GlobalTheory GlobalTheory.TorusLip
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]
omit [TopologicalSpace G] [IsTopologicalGroup G]
namespace GlobalTheory.TorusLip
theorem _root_.solution {δ : G → ℝ} (hinv : ∀ g, δ g⁻¹ = δ g) (hsub : ∀ g g', δ (g * g') ≤ δ g + δ g') {c C : ℝ}
    (hc : 0 ≤ c) {f : G → ℂ} (hf : ∀ g, ‖f g‖ ≤ C * Real.exp (-(c * δ g))) (x y g : G) :
    ‖f (x * g * y)‖ ≤ C * Real.exp (c * (δ x + δ y)) * Real.exp (-(c * δ g)) := by
  have hC : 0 ≤ C := by
    by_contra h
    have h' : C * Real.exp (-(c * δ 1)) < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge h) (Real.exp_pos _)
    linarith [norm_nonneg (f 1), hf 1]
  have hd : δ g ≤ δ x + δ (x * g * y) + δ y := by
    have e : g = x⁻¹ * (x * g * y) * y⁻¹ := by group
    have h1 := hsub (x⁻¹ * (x * g * y)) y⁻¹
    have h2 := hsub x⁻¹ (x * g * y)
    rw [← e, hinv] at h1
    rw [hinv] at h2
    linarith
  have hm := mul_le_mul_of_nonneg_left hd hc
  calc ‖f (x * g * y)‖ ≤ C * Real.exp (-(c * δ (x * g * y))) := hf _
    _ ≤ C * Real.exp (c * (δ x + δ y) + -(c * δ g)) := by
        apply mul_le_mul_of_nonneg_left _ hC
        apply Real.exp_le_exp.mpr
        nlinarith
    _ = C * Real.exp (c * (δ x + δ y)) * Real.exp (-(c * δ g)) := by rw [Real.exp_add]; ring
end GlobalTheory.TorusLip
