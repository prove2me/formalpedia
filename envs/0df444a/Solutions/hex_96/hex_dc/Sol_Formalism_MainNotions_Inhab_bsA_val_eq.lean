-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.bsA_val_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:08:56.835701+00:00
-- url     : https://prove2.me/submissions/b5e1476f-551d-4079-815b-c769b380a6f2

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
theorem _root_.solution {φ φ' : Formalism.HC.Frame} (hφ : φ = φ') (h t : φ.A) (h' t' : φ'.A)
    (hh : h.val = h'.val) (ht : t.val = t'.val) : (bsA h t).val = (bsA h' t').val := by
  subst hφ
  rw [Formalism.HC.Frame.A.val_injective _ hh, Formalism.HC.Frame.A.val_injective _ ht]
end Formalism.MainNotions.Inhab
