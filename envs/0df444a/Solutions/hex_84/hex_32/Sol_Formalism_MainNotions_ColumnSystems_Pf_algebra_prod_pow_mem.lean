-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.algebra_prod_pow_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:52:56.584456+00:00
-- url     : https://prove2.me/submissions/fd707e91-15e8-4caf-aa68-bc4a7e307e49

import Definitions.hex_7d.hex_37.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NdHomSingle
import Definitions.hex_da.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_PreDef
import Definitions.hex_4f.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MonomialWeightedHomogeneous
import Theorems.hex_86.hex_99.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inA_iff_inWj0
import Theorems.hex_5e.hex_a8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWPow_zero_pow
import Theorems.hex_cd.hex_71.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_prod0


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
theorem _root_.solution {κ : Type} (s : Finset κ) (P : κ → RHH O X) (n : κ → ℕ) (h : ∀ a ∈ s, InA (P a)) :
    InA (∏ a ∈ s, P a ^ n a) := by
  rw [Formalism.MainNotions.G.WittFrameLocaliserOrders.inA_iff_inWj0 (w := (1 : O))]
  refine Formalism.MainNotions.G.WittFrameLocaliserOrders.inWj_prod0 s _ (fun a ha => Formalism.MainNotions.G.WittFrameLocaliserOrders.inWPow_zero_pow ?_ _)
  exact (Formalism.MainNotions.G.WittFrameLocaliserOrders.inA_iff_inWj0 _).1 (h a ha)
end Formalism.MainNotions.ColumnSystems.Pf
