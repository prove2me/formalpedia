-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LemB.ontoAll_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T09:52:57.612053+00:00
-- url     : https://prove2.me/submissions/569fe580-f5fe-4e0a-9d71-0eaa3b8181f7

import Definitions.hex_51.hex_6f.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_MixedChange
import Definitions.hex_c0.hex_ee.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_DuCount
import Definitions.hex_a3.hex_46.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_SecondBranchOfRationality
import Theorems.hex_e2.hex_c0.Thm_Formalism_L2_GlobalTheoryTheory_LemB_onto_Bw
import Theorems.hex_da.hex_e4.Thm_Formalism_L2_GlobalTheoryTheory_LemB_onto_tL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LemB
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField MvPolynomial Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Classical
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.LemB
theorem _root_.solution (hRC : RatInC D u) (hRG : RatGL D u) : OntoAll D u :=
  fun T hA w hw hs v _ B B' hB hB' => ⟨onto_Bw hRC hRG T hA w hw hs v B B' hB hB', onto_tL hRC hRG T hA w hw B hB _⟩
end Formalism.L2.GlobalTheoryTheory.LemB
