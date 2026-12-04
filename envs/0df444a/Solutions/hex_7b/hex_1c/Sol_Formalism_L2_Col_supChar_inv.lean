-- Prove2me | solution 1 for Formalism.L2.Col.supChar_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:39:12.268184+00:00
-- url     : https://prove2.me/submissions/a42b96ff-c1bb-4a02-af4f-655b5d8d2a34

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Theorems.hex_77.hex_d0.Thm_Formalism_L2_Col_supChar_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {κ K : Type} [CommRing κ] [Field K] {n r : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (ψ : AddChar κ K) (a : ℕ) (bl : List ℕ) (S : Finset ℕ) :
    supChar ψ⁻¹ n a bl S = (supChar ψ n a bl S)⁻¹ := by
  ext M
  rw [MonoidHom.inv_apply, supChar_val, Units.val_inv_eq_inv_val, supChar_val, AddChar.inv_apply, AddChar.map_neg_eq_inv]
end Formalism.L2.Col
