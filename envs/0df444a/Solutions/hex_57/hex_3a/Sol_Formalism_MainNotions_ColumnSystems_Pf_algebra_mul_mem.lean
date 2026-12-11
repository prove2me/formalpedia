-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.algebra_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:52:54.344954+00:00
-- url     : https://prove2.me/submissions/a6577dbc-544d-47f5-9e67-cebe90d9f428

import Definitions.hex_7d.hex_37.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NdHomSingle
import Definitions.hex_da.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_PreDef
import Definitions.hex_4f.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MonomialWeightedHomogeneous
import Theorems.hex_86.hex_99.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inA_iff_inWj0
import Theorems.hex_09.hex_f0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWPow_zero_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {X : Loc} {O : Type} [CommRing O] [IsDomain O]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {P Q : RHH O X} (hP : InA P) (hQ : InA Q) : InA (P * Q) := by
  rw [Formalism.MainNotions.G.WittFrameLocaliserOrders.inA_iff_inWj0 (w := (1 : O))] at hP hQ ⊢
  exact Formalism.MainNotions.G.WittFrameLocaliserOrders.inWPow_zero_mul hP hQ
end Formalism.MainNotions.ColumnSystems.Pf
