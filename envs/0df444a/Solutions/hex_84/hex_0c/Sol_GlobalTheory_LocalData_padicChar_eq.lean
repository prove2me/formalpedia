-- Prove2me | solution 1 for GlobalTheory.LocalData.padicChar_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:46:17.695825+00:00
-- url     : https://prove2.me/submissions/af4534ec-7b15-4ac9-afd7-f37f0eb8dcb3

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S.Loc NumberField IsDedekindDomain ValuativeRel Topology Filter
open scoped TensorProduct
open GlobalTheory GlobalTheory.LocalData
variable {K : Type*} [NormedField K] [IsUltrametricDist K] (l : ℕ) [hl : Fact l.Prime]
namespace GlobalTheory.LocalData
theorem _root_.solution {x : ℚ_[l]} {a : ℚ} (ha : IsPrincipalPart l x a) :
    padicChar l x = Complex.exp (2 * Real.pi * Complex.I * (a : ℂ)) :=
  (exists_isPrincipalPart l x).choose_spec.exp_eq l ha
end GlobalTheory.LocalData
