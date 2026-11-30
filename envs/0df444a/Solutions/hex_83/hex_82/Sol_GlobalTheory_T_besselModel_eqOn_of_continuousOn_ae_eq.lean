-- Prove2me | solution 1 for GlobalTheory.T.besselModel_eqOn_of_continuousOn_ae_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:39:03.354949+00:00
-- url     : https://prove2.me/submissions/0f8485c4-d4e6-44e5-a9b9-57eab48f42ba

import Mathlib
import Definitions.hex_2c.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelEqOnOfContinuousOnAeEq
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_20.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelEqOnOfContinuousOnAeEqStatement
import Theorems.hex_8b.hex_de.Thm_GlobalTheory_SgInf_AeqCont_eqOn_of_ae


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k r : ℕ) {B : Type} [NormedAddCommGroup B] (μG : Measure (Mt k r)) (f g : Mat k r → B), IsHaarOn (GG k r) μG → ContinuousOn f (GG k r) → ContinuousOn g (GG k r) → (fun x : Mt k r => f (Matrix.of x)) =ᵐ[μG] (fun x => g (Matrix.of x)) → ∀ x ∈ GG k r, f x = g x := by
  first | exact @GlobalTheory.SgInf.AeqCont.eqOn_of_ae | exact GlobalTheory.SgInf.AeqCont.eqOn_of_ae | (intros; apply GlobalTheory.SgInf.AeqCont.eqOn_of_ae <;> assumption)
end _root_.GlobalTheory.T
