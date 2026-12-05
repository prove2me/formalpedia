-- Prove2me | solution 1 for GlobalTheory.T.nonempty_algHom_completion_of_split_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:47:58.000992+00:00
-- url     : https://prove2.me/submissions/eda56fee-497d-4580-a4f1-41336929abca

import Mathlib
import Definitions.hex_14.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyAlgHomCompletionOfSplitPlace
import Mathlib
import Definitions.hex_a9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsReading
import Definitions.hex_1e.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyAlgHomCompletionOfSplitPlaceStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_93.hex_ba.Thm_GlobalTheory_SplitPlaceEmb_nonempty_algHom_of_not_nonSplitAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (v : HeightOneSpectrum (𝓞 D.host.F)) (ε : AF D.host.F), IsPlaceIdem D v ε →
    ¬ GlobalTheory.WeilParts.NonSplitAt D v ε → Nonempty (D.host.E →ₐ[D.host.F] Fv D.host.F v) := by
  first | exact @GlobalTheory.SplitPlaceEmb.nonempty_algHom_of_not_nonSplitAt | exact GlobalTheory.SplitPlaceEmb.nonempty_algHom_of_not_nonSplitAt | (intros; apply GlobalTheory.SplitPlaceEmb.nonempty_algHom_of_not_nonSplitAt <;> assumption)
end _root_.GlobalTheory.T
