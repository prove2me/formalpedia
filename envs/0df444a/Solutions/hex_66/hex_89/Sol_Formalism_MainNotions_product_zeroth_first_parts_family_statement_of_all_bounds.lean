-- Prove2me | solution 1 for Formalism.MainNotions.product_zeroth_first_parts.family_statement_of_all_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:46:14.042173+00:00
-- url     : https://prove2.me/submissions/248d18a3-bbaa-48ed-bc94-5671aa804944

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Theorems.hex_6f.hex_f4.Thm_Formalism_MainNotions_product_zeroth_first_parts_statement_of_all_bounds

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
namespace Formalism.MainNotions.product_zeroth_first_parts
theorem _root_.solution {C : ℝ} (h : ExportAllConjugates C) (h4 : Conclusion4) {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (CH : ℝ) :
    KudlaFamilyStatement C Fm CH := by
  unfold KudlaFamilyStatement ErrorExponentStatement
  intro XF _
  refine ⟨fun x hx i hadm => ?_, h4⟩
  obtain ⟨a, b, c, _⟩ := statement_of_all_bounds (Fm.D x i) (XF x hx i) h h4 hadm
  exact ⟨a, b, c⟩
end Formalism.MainNotions.product_zeroth_first_parts
