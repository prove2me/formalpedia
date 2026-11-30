-- Prove2me | solution 1 for Formalism.HermitianLatticesTheory.genusCovol_locS_idem
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-22T19:35:44.422972+00:00
-- url     : https://prove2.me/submissions/4975ac51-99ba-42ea-a2bd-f83833c2755b

import Mathlib
import Definitions.hex_e3.hex_f6.Def_Formalism_HermitianLattices_DefsCS
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_e8.hex_1f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusBasic
import Definitions.hex_d3.hex_30.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusScale
import Definitions.hex_d7.hex_aa.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusCovolBound
import Definitions.hex_ac.hex_28.Def_Formalism_FockGram_FockGramProofs_CovolGram
import Definitions.hex_83.hex_16.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusCovol

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.HermitianLatticesTheory
variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
namespace Formalism.HermitianLatticesTheory
theorem _root_.solution (S : Submonoid R) (L : Submodule R W) :
    locS S (locS S L) ≤ locS S L := by
  rintro x ⟨s, hs, t, ht, hx⟩
  refine ⟨t * s, S.mul_mem ht hs, ?_⟩
  rwa [mul_smul]
end Formalism.HermitianLatticesTheory
