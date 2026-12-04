-- Prove2me | solution 1 for GlobalTheory.CharPair.GradR.homogeneousComponent_embR_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:52:50.913694+00:00
-- url     : https://prove2.me/submissions/9eb8ce7a-d7bb-4436-bed9-55929624c1b2

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_36.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousComponentInRangeEmbedding
import Theorems.hex_73.hex_bd.Thm_GlobalTheory_CharPair_GradR_embR_isHomogeneous
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
open GlobalTheory GlobalTheory.CharPair GlobalTheory.CharPair.GradR
namespace GlobalTheory.CharPair.GradR
theorem _root_.solution (P Q R : ℕ) (h : P ≤ R) (k : ℕ) (G : Mdl P Q) (n : ℕ) :
    homogeneousComponent n (embR P Q R h k G) ∈ LinearMap.range (embR P Q R h k) := by
  rw [← sum_homogeneousComponent G, map_sum, map_sum]
  refine Submodule.sum_mem _ fun m _ => ?_
  rw [homogeneousComponent_of_mem (embR_isHomogeneous P Q R h k (homogeneousComponent_isHomogeneous m G))]
  split_ifs
  · exact LinearMap.mem_range_self _ _
  · exact Submodule.zero_mem _
end GlobalTheory.CharPair.GradR
