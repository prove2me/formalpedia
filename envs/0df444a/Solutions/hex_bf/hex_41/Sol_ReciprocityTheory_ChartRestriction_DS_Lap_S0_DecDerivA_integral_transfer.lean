-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecDerivA.integral_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:17:53.689136+00:00
-- url     : https://prove2.me/submissions/74adfdd3-11d0-4f5e-aa68-f415d3256e00

import Definitions.hex_68.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamLeOfKTypes
import Definitions.hex_98.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FormulaF
import Definitions.hex_c2.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_PsiFor
import Definitions.hex_fb.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IntegrableOfDecayVG
import Definitions.hex_7d.hex_d0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_IfaceSt
import Definitions.hex_c7.hex_06.Def_Formalism_RealPlaceAnalysis_InstMeasurableSpaceUJ
import Definitions.hex_33.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_DecDerivA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecDerivA
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecDerivA
theorem _root_.solution (ε : Fin n → Bool) (ν : Measure (S7.UJ ε)) [ν.IsHaarMeasure] :
    ∃ c : ℝ, ∀ Φ : Matrix (Fin n) (Fin n) ℂ → ℂ,
      ∫ y : Formalism.REAL.UJ ε, Φ (Formalism.MainNotions.S.umat y) ∂(Formalism.REAL.muG ε) = (c : ℂ) * ∫ y, Φ (S7.toM y) ∂ν := by
  suffices H : ∀ (H : Subgroup (Matrix (Fin n) (Fin n) ℂ)ˣ), H = S7.UJ ε → ∀ (m : MeasurableSpace H),
      @BorelSpace H _ m → ∀ (μH : Measure H), μH.IsHaarMeasure → ∃ c : ℝ, ∀ Φ : Matrix (Fin n) (Fin n) ℂ → ℂ,
        ∫ y, Φ ((y : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) ∂μH =
          (c : ℂ) * ∫ y, Φ (S7.toM y) ∂ν by
    exact H _ (Subgroup.ext fun _ => Iff.rfl) _ inferInstance (Formalism.REAL.muG ε) (Formalism.REAL.instIsHaarMuG n ε)
  rintro H rfl m hb μH hμH
  obtain rfl : m = borel _ := hb.measurable_eq
  refine ⟨(Measure.haarScalarFactor μH ν : ℝ), fun Φ => ?_⟩
  have e := Measure.isMulLeftInvariant_eq_smul μH ν
  conv_lhs => rw [e]
  rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
end ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecDerivA
