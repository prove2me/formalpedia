-- Prove2me | solution 1 for GlobalTheory.T.cm_euler_product_discr_unramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:38:58.443133+00:00
-- url     : https://prove2.me/submissions/e4826f7b-5413-4645-94a4-857b12af56cc

import Mathlib
import Definitions.hex_69.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmEulerProductDiscrUnramified
import Definitions.hex_a7.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualUnramifiedPlaces
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_7a.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmEulerProductDiscrUnramifiedStatement
import Theorems.hex_b4.hex_fe.Thm_GlobalTheory_DensityEuler_euler_product_discr_unramified


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (I : AutInst) (M : ℕ), 2 ≤ M → HasProd (fun u : IsDedekindDomain.HeightOneSpectrum (𝓞 I.F) => 1 - GlobalTheory.IndefiniteRowSideFullHecke.SelfDualUnramifiedPlaces.eta I.F I.E u ^ M * (GlobalTheory.IndefiniteRowSideFullHecke.SelfDualUnramifiedPlaces.resCard I.F u ^ M)⁻¹) (Formalism.HermitianLatticesTheory.lValEta I.E M)⁻¹ ∧ |(discr I.F : ℝ)| = (2 * Formalism.HermitianLatticesTheory.vInv I.E) ^ I.f ∧ ∀ u, GlobalTheory.IndefiniteRowSideFullHecke.SelfDualUnramifiedPlaces.UnramifiedPlace I.F I.E u := by
  first | exact @GlobalTheory.DensityEuler.euler_product_discr_unramified | exact GlobalTheory.DensityEuler.euler_product_discr_unramified | (intros; apply GlobalTheory.DensityEuler.euler_product_discr_unramified <;> assumption)
end _root_.GlobalTheory.T
