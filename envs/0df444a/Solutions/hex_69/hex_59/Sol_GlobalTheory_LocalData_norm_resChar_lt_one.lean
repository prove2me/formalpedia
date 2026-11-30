-- Prove2me | solution 1 for GlobalTheory.LocalData.norm_resChar_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:50:24.471278+00:00
-- url     : https://prove2.me/submissions/df1ed6f3-4658-42af-9de5-69d09010edc6

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Theorems.hex_52.hex_39.Thm_GlobalTheory_LocalData_resChar_mem
import Theorems.hex_9d.hex_d9.Thm_Formalism_BasicNotions_resChar_mem
import Theorems.hex_50.hex_cc.Thm_Formalism_MainNotions_J_resChar_mem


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
variable {F : Type} [Field F] [NumberField F] (p : HeightOneSpectrum (𝓞 F))
namespace GlobalTheory.LocalData
theorem _root_.solution : ‖((resChar p : ℕ) : p.adicCompletion F)‖ < 1 := by
  have := (NumberField.FinitePlace.norm_lt_one_iff_mem F p _).2 (resChar_mem p)
  rwa [map_natCast, map_natCast] at this
end GlobalTheory.LocalData
