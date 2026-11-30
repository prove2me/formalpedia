-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.ioPr_resChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:45:23.361036+00:00
-- url     : https://prove2.me/submissions/c01fd542-9836-4e4c-a0d9-110242239e02

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (hio : IoPrime L) (w : D.what₂.places.Pl) : ioPr L (D.what₂.places.resChar w) = L.io w := by
  have hex : ∃ w' : D.what₂.places.Pl, D.what₂.places.resChar w' = D.what₂.places.resChar w := ⟨w, rfl⟩
  unfold ioPr
  rw [dif_pos hex]
  exact hio _ _ hex.choose_spec
end Formalism.L2.GlobalTheoryTheory.FamRec
