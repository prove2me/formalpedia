-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.Br.forms_of_lattice_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T18:46:18.628914+00:00
-- url     : https://prove2.me/submissions/ae802505-4537-4dc0-99da-474540143f23

import Definitions.hex_eb.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationClassTranslateMem
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClassMapEstimateOfPartial
import Definitions.hex_69.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExistsOnOfPosDef
import Definitions.hex_09.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_TilEqLevel
import Definitions.hex_7f.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_DefNOfFact
import Definitions.hex_59.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_FormsOfLatticeExtension
import Theorems.hex_7d.hex_7d.Thm_Formalism_L2_GlobalTheoryTheory_Br_forms_of_kernel_extension
import Theorems.hex_fb.hex_33.Thm_Formalism_L2_GlobalTheoryTheory_Br_extLevK_of
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open Formalism.L2.GlobalTheoryTheory.LocalLatticeBases (frameTranslate)
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
open TensorProduct
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution (hL : ∀ (D : D7) (u : D.what₂.Word) (Ch : ℕ → Type) (chOf : ∀ i, (D.mem u).C.cls i → Ch i)
    (Tf : FormsTiedSym D u Ch chOf), ExtLevL Tf) : FormsCarriedToComplement :=
  forms_of_kernel_extension fun D u Ch chOf Tf => extLevK_of Tf (hL D u Ch chOf Tf)
end Formalism.L2.GlobalTheoryTheory.Br
