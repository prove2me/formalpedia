-- Prove2me | solution 1 for GlobalTheory.TamOne.IntLocComplete.isAdicComplete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:08:04.884123+00:00
-- url     : https://prove2.me/submissions/16b19b50-fd42-4a68-8219-5b09ba1d65f5

import Mathlib
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_b6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_GaussRingCompletionRename
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_91.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteLocalExtensionIdeal
import Theorems.hex_85.hex_31.Thm_GlobalTheory_TamOne_IntLocComplete_finite
import Theorems.hex_1c.hex_f1.Thm_GlobalTheory_TamOne_IntLocComplete_extIdeal_map_eq
import Theorems.hex_06.hex_4c.Thm_GlobalTheory_SelfDualGenus_isAdicComplete_adicCompletionIntegers
import Theorems.hex_7d.hex_c7.Thm_GlobalTheory_isAdicComplete_map_of_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
noncomputable section
open GlobalTheory GlobalTheory.TamOne GlobalTheory.TamOne.IntLocComplete
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [local instance] ovAlg
namespace GlobalTheory.TamOne.IntLocComplete
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E →
    ∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)),
      IsAdicComplete ((extIdeal v).map (intLocIncl (E := E) v)) (intLoc (maximalRealSubfield E) E v) := by
  intro E _ _ _ _ v
  haveI := GlobalTheory.SelfDualGenus.isAdicComplete_adicCompletionIntegers v
  haveI := finite (E := E) v
  rw [extIdeal_map_eq]
  exact GlobalTheory.isAdicComplete_map_of_finite _ _
end GlobalTheory.TamOne.IntLocComplete
