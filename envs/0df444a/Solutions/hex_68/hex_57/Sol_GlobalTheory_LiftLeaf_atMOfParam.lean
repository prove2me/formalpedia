-- Prove2me | solution 1 for GlobalTheory.LiftLeaf.atMOfParam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:33:33.01654+00:00
-- url     : https://prove2.me/submissions/94e3ad2e-9aa5-455b-8d0b-fbe5d0c08d80

import Mathlib
import Definitions.hex_ea.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_HeckeSplitOne
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleIndexBoundAllPowers
import Definitions.hex_9e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AtMOfParamRec
import Theorems.hex_52.hex_ea.Thm_GlobalTheory_LiftLeaf_atMOfParam_rec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LiftLeaf
open GlobalTheory.TypeLeaf Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
namespace GlobalTheory.LiftLeaf
theorem _root_.solution (D : D7) (i : D.nd.Loc) : AtMOfParam D.nd D.naut i :=
  atMOfParam_rec D.nd D.naut i
end GlobalTheory.LiftLeaf
