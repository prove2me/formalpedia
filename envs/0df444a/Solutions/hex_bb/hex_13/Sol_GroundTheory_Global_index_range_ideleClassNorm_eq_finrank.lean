-- Prove2me | solution 1 for GroundTheory.Global.index_range_ideleClassNorm_eq_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:29:36.531147+00:00
-- url     : https://prove2.me/submissions/aba08369-f805-4fb5-b964-eff7ca7ecd6d

import Mathlib
import Definitions.hex_5a.hex_21.Def_GroundTheory_GlobalFields_FirstInequality
import Definitions.hex_9e.hex_dc.Def_GroundTheory_GlobalFields_SecondInequality_PowFinrankMemRangeInfiniteLocalNorm
import Definitions.hex_ff.hex_f9.Def_GroundTheory_GlobalFields_SecondInequality_Reduction
import Definitions.hex_ec.hex_04.Def_GroundTheory_GlobalFields_SecondInequality_Cyclic
import Theorems.hex_25.hex_3f.Thm_GroundTheory_Global_secondInequality
import Theorems.hex_eb.hex_ca.Thm_GroundTheory_Global_SecondInequalityRoots_secondInequality
import Theorems.hex_5a.hex_ba.Thm_GroundTheory_Global_enatCard_quotient_le_iff
import Theorems.hex_5e.hex_02.Thm_GroundTheory_Global_finrank_le_index_range_ideleClassNorm
import Theorems.hex_c1.hex_59.Thm_P2M_GroundTheory_Global_firstInequality__66e81aacc9f0
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField GroundTheory.GroupCoh Module
universe u
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
namespace GroundTheory.Global
theorem _root_.solution [IsCyclic Gal(L/K)] :
    (ideleClassNorm K L).range.index = finrank K L := by
  obtain ⟨hge, hne⟩ := finrank_le_index_range_ideleClassNorm (K := K) (L := L)
  have hle := ((enatCard_quotient_le_iff _ _).1 (secondInequality.{u} K L)).2
  exact le_antisymm hle hge
end GroundTheory.Global
