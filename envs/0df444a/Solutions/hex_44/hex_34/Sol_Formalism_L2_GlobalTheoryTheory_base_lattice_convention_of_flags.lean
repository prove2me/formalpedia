-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.base_lattice_convention_of_flags
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:01:39.652614+00:00
-- url     : https://prove2.me/submissions/b05703cd-cd5a-47bf-9317-18fbb6a264f2

import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_6b.hex_56.Def_Formalism_LocalToGlobal_HermitianColumns_ClsNonempty
import Definitions.hex_01.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfFlags
import Theorems.hex_cb.hex_59.Thm_Formalism_L2_GlobalTheoryTheory_tauLL_of_K

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.FrobeniusOrbits NumberField
namespace Formalism.L2.GlobalTheoryTheory
theorem _root_.solution {D : D7} (X : ErrX D) (hs : SeenDef D X) (u : D.what₂.Word)
    (h : AdmBRest D u (X.piT u)) : product_first_zeroth_parts.admB D u := by
  refine ⟨X.piT u, X.piT_K u, X.piT_norm u, fun w hw => ?_, h⟩
  rw [hs u w hw]
  constructor
  · intro h1
    have := h1 (D.eTau.symm 1)
    rwa [tauLL_of_K D _ (X.piT_K u)] at this
  · intro h1 τ
    rwa [tauLL_of_K D _ (X.piT_K u)]
end Formalism.L2.GlobalTheoryTheory
