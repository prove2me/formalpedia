-- Prove2me | solution 1 for GlobalTheory.T.measure_uniformizer_multiple_matrices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:39:36.169095+00:00
-- url     : https://prove2.me/submissions/60a83c18-dffb-467c-a3f3-b3c78390e959

import Mathlib
import Definitions.hex_4d.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MeasureUniformizerMultipleMatrices
import Definitions.hex_55.hex_e3.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InstBorelGL
import Definitions.hex_29.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MeasureUniformizerMultipleMatricesStatement
import Theorems.hex_cd.hex_ec.Thm_GlobalTheory_CompanionTheory_QL_Vol_vol_IIset


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.QL
open scoped ComplexConjugate ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] {O : Subring F} {ϖ : F} {nrm : AbsoluteValue F ℝ} {q : ℕ}, LF O ϖ nrm q → ∀ n m : ℕ, ∀ (dx : Measure (Matrix (Fin n) (Fin m) F)), dx.IsAddLeftInvariant → dx (intMat O n m) = 1 → dx (IIset O ϖ : Set (Matrix (Fin n) (Fin m) F)) = ENNReal.ofReal ((q : ℝ) ^ (-((n * m : ℕ) : ℤ))) := by
  first | exact @GlobalTheory.CompanionTheory.QL.Vol.vol_IIset | exact GlobalTheory.CompanionTheory.QL.Vol.vol_IIset | (intros; apply GlobalTheory.CompanionTheory.QL.Vol.vol_IIset <;> assumption)
end _root_.GlobalTheory.T
