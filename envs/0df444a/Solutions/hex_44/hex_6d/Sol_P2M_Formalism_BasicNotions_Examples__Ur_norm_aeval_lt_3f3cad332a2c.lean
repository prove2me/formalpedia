-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__Ur_norm_aeval_lt_3f3cad332a2c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:07:21.710589+00:00
-- url     : https://prove2.me/submissions/fa78ee82-599e-4cce-9a70-6d41433bc2e8

import Mathlib
import Definitions.hex_3f.hex_90.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UrRing
import Theorems.hex_e3.hex_c6.Thm_P2M_Formalism_BasicNotions_Examples__Ur_mem_max_50fcbf5845d8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.Ur
open Polynomial IsLocalRing
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
variable (M : Subfield C)
namespace Formalism.BasicNotions.Examples₂.Ur
theorem _root_.solution (g : (ball M)[X]) (h : g.map (residue (ball M)) = 0) {α : C} (hα : ‖α‖ ≤ 1) :
    ‖aeval α g‖ < 1 := by
  rw [aeval_eq_sum_range]
  have : (Finset.range (g.natDegree + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty this
    (fun i => g.coeff i • α ^ i)
  refine hi.trans_lt ?_
  have h1 : ‖(g.coeff i : C)‖ < 1 := (mem_max M _).mp ((residue_eq_zero_iff _).mp (by
    rw [← coeff_map, h, coeff_zero]))
  rw [Algebra.smul_def, norm_mul, norm_pow]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h1 (pow_le_one₀ (norm_nonneg _) hα)
end Formalism.BasicNotions.Examples₂.Ur
