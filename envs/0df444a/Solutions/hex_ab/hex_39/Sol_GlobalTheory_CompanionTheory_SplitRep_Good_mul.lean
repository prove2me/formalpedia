-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitRep.Good.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:20:21.620619+00:00
-- url     : https://prove2.me/submissions/2cd491e6-fc0d-4011-9293-9ffb9929c0dd

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_d0.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableCharMul
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormUnitPair
import Definitions.hex_b4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitRepresentationHypothesis
import Theorems.hex_8b.hex_27.Thm_GlobalTheory_CompanionTheory_SplitGauss_trace_swap
import Theorems.hex_2f.hex_61.Thm_GlobalTheory_CompanionTheory_WeilSplit_norm_pair
import Theorems.hex_d2.hex_25.Thm_GlobalTheory_CompanionTheory_WeilSplit_nsg_pair


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitRep
open GlobalTheory.CompanionTheory.WeilSplit (norm_pair nsg_pair)
open GlobalTheory.CompanionTheory.SplitGauss (trace_swap)
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.SplitRep
namespace Good
theorem _root_.solution {χ : AddChar F Circle} {x y : Matrix (Fin 2) (Fin 2) F} (hx : Good χ x) (hy : Good χ y) :
    Good χ (x * y) := by
  refine ⟨by rw [Matrix.det_mul, hx.1, hy.1, one_mul], fun g hg Φ hΦ => ?_⟩
  have a := hy.2 x hx.1 Φ hΦ
  have b := hx.2 g hg _ a.1
  have c := hy.2 (g * x) (by rw [Matrix.det_mul, hg, hx.1, one_mul]) Φ hΦ
  exact ⟨by rw [a.2]; exact b.1, by rw [← mul_assoc, c.2, b.2, a.2]⟩
end Good
end GlobalTheory.CompanionTheory.SplitRep
