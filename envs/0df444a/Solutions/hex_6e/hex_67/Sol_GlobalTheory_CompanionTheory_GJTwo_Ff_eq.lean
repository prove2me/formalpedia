-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GJTwo.Ff_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:32:39.486419+00:00
-- url     : https://prove2.me/submissions/02e8a347-113e-4cdf-8e62-c94afe58a001

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_88.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Row1
import Definitions.hex_88.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableFixedFunction
import Definitions.hex_95.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralGL2EqFiberCoordinates

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJTwo
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GJTwo
theorem _root_.solution (f : GL (Fin 2) F → ℂ) :
    Ff f = (cellU F).indicator fun p => (cellD p : ℝ) • (f ∘ cellPsi) p := by
  funext p
  by_cases h : p.2.2 = 0 ∨ p.1 1 = 0
  · have hn : p ∉ cellU F := fun hc => h.elim hc.1 hc.2
    rw [Set.indicator_of_notMem hn, Ff, dif_pos h]
  · have hn : p ∈ cellU F := ⟨fun e => h (Or.inl e), fun e => h (Or.inr e)⟩
    rw [Set.indicator_of_mem hn, Ff, dif_neg h, Function.comp_apply, cellPsi, dif_pos hn,
      Complex.real_smul, mul_comm, cellD, Real.coe_toNNReal _ (by positivity)]
    rfl
end GlobalTheory.CompanionTheory.GJTwo
