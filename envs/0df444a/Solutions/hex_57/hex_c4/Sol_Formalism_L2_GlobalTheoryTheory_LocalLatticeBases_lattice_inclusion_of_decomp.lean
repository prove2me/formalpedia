-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.lattice_inclusion_of_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:10:34.518883+00:00
-- url     : https://prove2.me/submissions/8ded963f-c6c9-47f6-b666-66f72c3db157

import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_34.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocElim
import Definitions.hex_63.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocInd
import Theorems.hex_a4.hex_e7.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_local_global_lattice_of_compatible_forms
import Theorems.hex_ec.hex_de.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_lattice_inclusion_of_decomp_glob
import Theorems.hex_b2.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_local_bases_exist_of_compatible_forms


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
theorem _root_.solution
    (h2 : ∀ (D : D7) (u : D.what₂.Word) (Tt : FormsTied D u), BwDecomp D u Tt) : WeightLatticeInclusionFamily := lattice_inclusion_of_decomp_glob (fun D u Tt => local_bases_exist_of_compatible_forms (D := D) (u := u) Tt) h2
    (fun D u Tt => local_global_lattice_of_compatible_forms D u Tt)
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
