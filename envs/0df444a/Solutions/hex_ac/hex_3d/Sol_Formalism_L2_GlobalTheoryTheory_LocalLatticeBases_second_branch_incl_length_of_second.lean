-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.second_branch_incl_length_of_second
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:17:28.330509+00:00
-- url     : https://prove2.me/submissions/3ce58b49-ab47-4d70-8d13-35ded9707c1c

import Definitions.hex_6e.hex_16.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PowSmulLatticeLeWeightLatticeTop
import Definitions.hex_03.hex_e2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CongruenceNoKernelOfHeckeRamified
import Definitions.hex_59.hex_81.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SlopeFormulaOfCharacterFinite
import Definitions.hex_3c.hex_76.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SecondBranchInclLengthOfLengths
import Theorems.hex_4c.hex_df.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_weight_lattice_inclusions


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (Tt : Formalism.L2.Forms.FormsTied D u) (hL : SeenPlaceLatticeLengthFormula D u) : SecondBranchInclusionLength D u :=
  fun w hw hs v hb => ⟨(weight_lattice_inclusions D u Tt w hw hs v).2 hb, hL w hw hs v hb⟩
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
