-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.val_dig_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:55:46.65785+00:00
-- url     : https://prove2.me/submissions/fe0bff27-9299-422c-8f76-2856a70c1d71

import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
attribute [instance] FieldData.fld FieldData.nf
namespace Formalism.MainNotions.Inhab
theorem _root_.solution {φ φ' : Formalism.HC.Frame} (h : φ = φ') (s : ℕ) (u : φ.A) (u' : φ'.A) (hu : u.val = u'.val) :
    (φ.dig s + u).val = (φ'.dig s + u').val := by
  subst h
  rw [Formalism.HC.Frame.A.val_injective _ hu]
end Formalism.MainNotions.Inhab
