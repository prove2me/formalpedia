-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormFib.nfib_normUnits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:49:51.734422+00:00
-- url     : https://prove2.me/submissions/4a9bac53-1c2f-44c3-865a-0ab5763cb7e1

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
theorem _root_.solution {f : E → ℂ}
    (hinv : ∀ (x : E) (u : Eˣ), Algebra.norm F (u : E) = 1 → f (x * u) = f x) (x : Eˣ) :
    nfib E f (normUnits F E x) = f x := by
  have h : ∃ t : Eˣ, Algebra.norm F (t : E) = (normUnits F E x : Fˣ) := ⟨x, rfl⟩
  rw [nfib, dif_pos h]
  have hs : normUnits F E h.choose = normUnits F E x := Units.ext h.choose_spec
  have hu : Algebra.norm F (((h.choose⁻¹ * x : Eˣ)) : E) = 1 := by
    have h1 : normUnits F E (h.choose⁻¹ * x) = 1 := by
      rw [map_mul, map_inv, hs, inv_mul_cancel]
    exact congrArg Units.val h1
  have := hinv (h.choose : E) (h.choose⁻¹ * x) hu
  rw [← this, Units.val_mul, Units.mul_inv_cancel_left]
end GlobalTheory.CompanionTheory.NormFib
