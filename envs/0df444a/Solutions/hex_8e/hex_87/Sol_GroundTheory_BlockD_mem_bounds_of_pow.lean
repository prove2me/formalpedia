-- Prove2me | solution 1 for GroundTheory.BlockD.mem_bounds_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:41:04.165304+00:00
-- url     : https://prove2.me/submissions/2d8da6f5-a209-48b0-a960-f647fb525fb5

import Mathlib
import Definitions.hex_ee.hex_4a.Def_Formalism_UnipotentAdelicQuotients_SiegelSetsSL2Adelic
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_39.hex_12.Def_GroundTheory_AutomorphicForms_ReductionSplitting
import Definitions.hex_be.hex_c3.Def_GroundTheory_IdeleRoots_ClassicalIdeles_ExistsPosBoundsOfIsCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open GroundTheory GroundTheory.BlockD
noncomputable section
namespace GroundTheory.BlockD
theorem _root_.solution {x A B : ℝ} {d : ℕ} (hd : d ≠ 0) (hx : 0 < x) (hA : A ≤ x ^ d)
    (hB : x ^ d ≤ B) : min 1 A ≤ x ∧ x ≤ max 1 B := by
  rcases le_or_gt 1 x with h | h
  · exact ⟨(min_le_left _ _).trans h, ((le_self_pow₀ h hd).trans hB).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (hA.trans (pow_le_of_le_one hx.le h.le hd)),
      h.le.trans (le_max_left _ _)⟩
end GroundTheory.BlockD
