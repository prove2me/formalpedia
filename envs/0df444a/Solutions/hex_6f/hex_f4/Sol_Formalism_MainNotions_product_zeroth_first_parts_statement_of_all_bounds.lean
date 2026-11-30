-- Prove2me | solution 1 for Formalism.MainNotions.product_zeroth_first_parts.statement_of_all_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:15:18.631436+00:00
-- url     : https://prove2.me/submissions/66d14a86-eb1d-4ebe-a7a5-5594410ff855

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Theorems.hex_66.hex_2a.Thm_Formalism_MainNotions_product_zeroth_first_parts_Prov_loc_even
import Theorems.hex_18.hex_db.Thm_Formalism_MainNotions_product_zeroth_first_parts_Prov_one_letter_local_even_product

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.product_zeroth_first_parts
open Formalism.BasicNotions
variable (D : Formalism.BasicNotions.D7) (X : Prov D)
namespace Formalism.MainNotions.product_zeroth_first_parts
theorem _root_.solution {C : ℝ} (h : ExportAllConjugates C) (h4 : Conclusion4) : Stmt D X C := by
  unfold Stmt admitted adm1 adm3 Conclusion1 Conclusion2 PointsLemma
  rintro ⟨h1, -, h3⟩
  refine ⟨fun i hl => (h.1 _ (h1 i ⟨hl, X.loc_even i⟩)).1, fun i hl => (h.1 _ (h1 i ⟨hl, X.loc_even i⟩)).2,
    fun i hl => h.2 _ (h3 i ⟨hl, X.one_letter_local_even_product i⟩), h4⟩
end Formalism.MainNotions.product_zeroth_first_parts
