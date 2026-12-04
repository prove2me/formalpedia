-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LemB.G0.local_global_lattice_level_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:32:33.248489+00:00
-- url     : https://prove2.me/submissions/993aa0ad-9238-4613-b4b8-2809a27e077e

import Definitions.hex_63.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocInd
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_68.hex_7b.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_LocalGlobalOfBasisIndependence
import Theorems.hex_db.hex_1a.Thm_Formalism_L2_GlobalTheoryTheory_LemB_G0_local_global_of_basis_independence
import Theorems.hex_46.hex_05.Thm_Formalism_L2_GlobalTheoryTheory_LemB_G0_bwBasisInd_of_stab0
import Theorems.hex_d7.hex_b9.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_local_GL_stabilises_lattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LemB Formalism.L2.GlobalTheoryTheory.LemB.G0
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField Classical Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open scoped Matrix
variable (D : D7) (u : D.what₂.Word)
namespace Formalism.L2.GlobalTheoryTheory.LemB.G0
theorem _root_.solution (Tt : Forms0 D u) : BwLocGlob0 D u Tt :=
  local_global_of_basis_independence D u Tt (bwBasisInd_of_stab0 D u Tt fun w _ => local_GL_stabilises_lattice D w)
end Formalism.L2.GlobalTheoryTheory.LemB.G0
