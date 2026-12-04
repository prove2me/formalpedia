-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Robba.exists_norm1_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T18:33:21.243537+00:00
-- url     : https://prove2.me/submissions/c3cf6267-35f9-468a-8b77-9440fb48fdaf

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_30.hex_f3.Def_GroundTheory_PAdicHodge_RobbaLazard
import Definitions.hex_ce.hex_57.Def_GroundTheory_PAdicHodge_RobbaAmice
import Theorems.hex_f7.hex_bf.Thm_GroundTheory_PAdicHodge_Robba_gaussNorm_nonneg_alt
import Theorems.hex_3a.hex_e1.Thm_GroundTheory_PAdicHodge_Robba_norm_coeff_le_norm1
import Theorems.hex_77.hex_e1.Thm_GroundTheory_PAdicHodge_Robba_gaussNorm_eq_zero_iff_alt
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_21.hex_0c.Thm_GroundTheory_PAdicHodge_exists_norm_le_mul_of_lt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Robba
namespace GroundTheory.PAdicHodge.Robba
theorem _root_.solution [IsDiscreteValuationRing (normInteger K)] {f : Robba K}
    (hf : f ∈ bounded K) : ∃ n, norm1 f = ‖f.coeff n‖ := by
  obtain ⟨q, hq0, hq1, hq⟩ := exists_norm_le_mul_of_lt (K := K)
  by_cases h0 : norm1 f = 0
  · exact ⟨0, by rw [h0, ((gaussNorm_eq_zero_iff_alt hf).1 h0)]; simp⟩
  have hpos : 0 < norm1 f := lt_of_le_of_ne (gaussNorm_nonneg_alt f) (Ne.symm h0)
  have hlt : q * norm1 f < norm1 f := by nlinarith
  obtain ⟨n₁, hn₁⟩ := exists_lt_of_lt_ciSup hlt
  refine ⟨n₁, le_antisymm (ciSup_le fun n => not_lt.1 fun hn => ?_) (norm_coeff_le_norm1 hf n₁)⟩
  have := hq _ _ hn
  have := norm_coeff_le_norm1 hf n
  nlinarith [norm_nonneg (f.coeff n₁)]
end GroundTheory.PAdicHodge.Robba
