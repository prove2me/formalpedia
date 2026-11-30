-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.mem_TT_iff_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:47:13.717552+00:00
-- url     : https://prove2.me/submissions/7405a10a-547c-4133-a70d-a3968f04b1a3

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
theorem _root_.solution {D D' : D7} (_he : D.R.e = D'.R.e)
    (hTT : D.host.TT.image Formalism.HC.Frame.A.val = D'.host.TT.image Formalism.HC.Frame.A.val) (t : G.HH D) (t' : G.HH D')
    (ht : t.val = t'.val) : t ∈ D.host.TT ↔ t' ∈ D'.host.TT := by
  constructor
  · intro h
    have h1 : t.val ∈ D'.host.TT.image Formalism.HC.Frame.A.val := hTT ▸ Finset.mem_image_of_mem _ h
    obtain ⟨s, hs, hst⟩ := Finset.mem_image.1 h1
    have : s = t' := Formalism.HC.Frame.A.val_injective _ (hst.trans ht)
    exact this ▸ hs
  · intro h
    have h1 : t'.val ∈ D.host.TT.image Formalism.HC.Frame.A.val := hTT ▸ Finset.mem_image_of_mem _ h
    obtain ⟨s, hs, hst⟩ := Finset.mem_image.1 h1
    have : s = t := Formalism.HC.Frame.A.val_injective _ (hst.trans ht.symm)
    exact this ▸ hs
end Formalism.MainNotions.Inhab
