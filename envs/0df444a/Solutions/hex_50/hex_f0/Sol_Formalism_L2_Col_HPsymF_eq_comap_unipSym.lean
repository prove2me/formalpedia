-- Prove2me | solution 1 for Formalism.L2.Col.HPsymF_eq_comap_unipSym
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:51:43.035786+00:00
-- url     : https://prove2.me/submissions/15999693-8c90-442f-ac75-181417ce989a

import Definitions.hex_f5.hex_e7.Def_Formalism_LocalToGlobal_Columns_RecLevelDiv
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Theorems.hex_5e.hex_7f.Thm_Formalism_L2_Col_HPsym_eq_unipSym

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
variable {κ : Type} [CommRing κ] {K : Type} [Field K]
namespace Formalism.L2.Col
theorem _root_.solution (r k rS : ℕ) :
    HPsymF κ r k rS = (Formalism.L2.DIV.unipSym κ r rS k).comap (toSymOrd κ r k rS) := by
  rw [HPsymF, HPsym_eq_unipSym]
end Formalism.L2.Col
