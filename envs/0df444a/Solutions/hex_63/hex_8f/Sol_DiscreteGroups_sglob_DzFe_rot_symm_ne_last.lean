-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFe.rot_symm_ne_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:15:19.929556+00:00
-- url     : https://prove2.me/submissions/33b8c33a-a01e-4802-8532-8ebc338ca449

import Mathlib
import Definitions.hex_08.hex_a7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeMat
import Definitions.hex_d8.hex_e9.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeDec
import Theorems.hex_e5.hex_4b.Thm_DiscreteGroups_sglob_DzFe_rot_symm_zero
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open GlobalTheory.GLq GlobalTheory.Whittaker GlobalTheory.SmGL Matrix
open scoped Classical
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ} [Fact g.Prime] {m : ℕ}
namespace DiscreteGroups.sglob.DzFe
theorem _root_.solution (i : Fin (m + 1)) (hi : i ≠ 0) : (finRotate (m + 1)).symm i ≠ Fin.last m := fun h =>
  hi ((finRotate (m + 1)).symm.injective (h.trans rot_symm_zero.symm))
end DiscreteGroups.sglob.DzFe
