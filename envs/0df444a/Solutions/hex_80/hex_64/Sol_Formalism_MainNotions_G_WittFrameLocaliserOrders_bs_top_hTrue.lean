-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bs_top_hTrue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:12:14.31768+00:00
-- url     : https://prove2.me/submissions/894156ee-277a-42f2-9c5f-8273603eeb36

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_c3.hex_f7.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bs_hTrue_eq
import Theorems.hex_f0.hex_ef.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bs_top_newCoord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {p n' : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O] {k : ℕ}
variable {r : ℕ} (Fr : Frames n' r)
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (g : Matrix (Fin k) (Fin k) (WF p n')) (h : MvPolynomial (TV n' k) O) (hh : OnTops Fr h) :
    hTrue p n' O n' g h ∈ supported (KK O) {v : TV n' k | v.1 ∈ Fr.TT} := by
  rw [bs_hTrue_eq]
  refine sum_mem fun d hd => mul_mem (Subalgebra.algebraMap_mem _ _) (prod_mem fun i hi => pow_mem ?_ _)
  refine bs_top_newCoord Fr g i (hh i ?_)
  rw [mem_vars]
  exact ⟨d, support_map_subset _ _ hd, hi⟩
end Formalism.MainNotions.G.WittFrameLocaliserOrders
