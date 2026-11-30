-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.natDegree_ltPoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:34:54.265135+00:00
-- url     : https://prove2.me/submissions/7d3bcd32-0753-4aba-b054-34884ed49792

import Mathlib
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
import Definitions.hex_50.hex_55.Def_GroundTheory_LocalFields_Eisenstein
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Polynomial
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution (π : 𝒪[K]) : (ltPoly π).natDegree = Nat.card 𝓀[K] := by
  have hq := one_lt_card_residueField' K
  rw [ltPoly, add_comm, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  calc degree (C π * X) ≤ 1 := degree_C_mul_X_le π
    _ < Nat.card 𝓀[K] := by exact_mod_cast hq
end GroundTheory.LocalField.FormalGroup
