-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.local_global_lattice_of_compatible_forms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:58:20.577993+00:00
-- url     : https://prove2.me/submissions/90f1b5fd-ebe9-4d42-a797-dc0f4e47437b

import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_34.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocElim
import Definitions.hex_63.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocInd
import Theorems.hex_d7.hex_b9.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_local_GL_stabilises_lattice
import Theorems.hex_02.hex_68.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwBasisInd_of_stab
import Theorems.hex_98.hex_1b.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwLocGlob_of_ind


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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField Classical
open scoped Matrix
variable (D : D7)
variable (u : D.what₂.Word)
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (Tt : FormsTied D u) : BwLocGlob D u Tt := bwLocGlob_of_ind (D := D) (u := u) Tt (bwBasisInd_of_stab D u Tt (fun w _ => local_GL_stabilises_lattice D w))
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
