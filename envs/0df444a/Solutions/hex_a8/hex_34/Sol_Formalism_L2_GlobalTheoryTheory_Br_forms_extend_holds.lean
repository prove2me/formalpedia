-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.forms_extend_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:29:58.830132+00:00
-- url     : https://prove2.me/submissions/74a9459a-1c57-450d-b844-50023368ca8c

import Definitions.hex_70.hex_16.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_StabFunGen
import Definitions.hex_07.hex_2a.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_FormsExtendHolds
import Theorems.hex_f8.hex_40.Thm_Formalism_L2_GlobalTheoryTheory_Br_extLevL_holds
import Theorems.hex_87.hex_6d.Thm_Formalism_L2_GlobalTheoryTheory_Br_forms_of_lattice_extension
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
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution : FormsCarriedToComplement :=
  forms_of_lattice_extension fun _ _ _ _ Tf => extLevL_holds Tf
end Formalism.L2.GlobalTheoryTheory.Br
