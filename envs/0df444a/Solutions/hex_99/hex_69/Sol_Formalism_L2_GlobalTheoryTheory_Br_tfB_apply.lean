-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.tfB_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T19:01:18.970516+00:00
-- url     : https://prove2.me/submissions/e201c6c9-1ab0-418b-a37c-baf8e85e1966

import Definitions.hex_da.hex_f3.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NfAllBrTenLe
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_39.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_BlkFockLe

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
open MvPolynomial Matrix
open scoped ComplexOrder
variable {σ : Type}
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution (f g : MvPolynomial σ ℂ) : tfB f g = Formalism.REAL.fockF f g := rfl
end Formalism.L2.GlobalTheoryTheory.Br
