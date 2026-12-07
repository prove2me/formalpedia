-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormFib.nfib_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:51:23.27549+00:00
-- url     : https://prove2.me/submissions/8a3dab15-878b-41d8-9b00-d2b24868bac9

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_77.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilModulusHypothesis
import Definitions.hex_bb.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormImageNeighbourhoodEventually
import Definitions.hex_90.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHaarMeasureComapSubtype

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormFib
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [MeasurableSpace E] [BorelSpace E] [Algebra F E]
omit [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]
namespace GlobalTheory.CompanionTheory.NormFib
theorem _root_.solution {f : E → ℂ} {a : Fˣ} (ha : a ∉ (normUnits F E).range) : nfib E f a = 0 := by
  refine dif_neg ?_
  rintro ⟨t, ht⟩
  exact ha ⟨t, Units.ext ht⟩
end GlobalTheory.CompanionTheory.NormFib
