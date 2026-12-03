-- Prove2me | solution 1 for GlobalTheory.T.snc_pullback_section_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T02:41:27.693757+00:00
-- url     : https://prove2.me/submissions/b1b59fd8-b50b-4636-8552-6f750b84b970

import Mathlib
import Definitions.hex_a8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncPullbackSectionBound
import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_09.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncPullbackSectionBoundStatement
import Theorems.hex_00.hex_4f.Thm_GlobalTheory_LogNormPullbackBound_lintegral_absLogNorm_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (d : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas d X) (L : LocPot X) (s : X → X → ℂ), IsPotential A L → IsSection A L s →
    (∀ y, normSec L s y ≤ 1) →
    ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (B : FinHolAtlas n Y)
    (μ : Y → X) (hμ : HoloMap B A μ) (r : ℕ) (W : Fin r → Set Y) (m₀ : Fin r → ℕ),
    IsSNC B (L.pullback μ hμ.1) (fun y z => s (μ y) (μ z)) m₀ W →
    ∀ [MeasurableSpace Y] [BorelSpace Y] (Φ : Fin n → LocPot Y), (∀ i, IsPotential B (Φ i)) →
    (∀ i, IsPsh B (Φ i)) →
    ∫⁻ y, absLogNorm L s (μ y) ∂maMeasure B Φ ≤
      ENNReal.ofReal (mInt B Φ (fun y => -logNormSec L s (μ y))) := by
  first | exact @GlobalTheory.LogNormPullbackBound.lintegral_absLogNorm_le | exact GlobalTheory.LogNormPullbackBound.lintegral_absLogNorm_le | (intros; apply GlobalTheory.LogNormPullbackBound.lintegral_absLogNorm_le <;> assumption)
end _root_.GlobalTheory.T
