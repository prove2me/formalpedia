-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.T_pow_four_mem_eta6Group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:11:32.829661+00:00
-- url     : https://prove2.me/submissions/11c51507-238a-4b22-b82f-e9baede94b90

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_52.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EtaSixProductDifferentiable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane
open scoped MatrixGroups ModularForm
open GlobalTheory GlobalTheory.HeckeFamilyMatrices
open Complex Function ModularForm
open scoped Manifold Real
namespace GlobalTheory.HeckeFamilyMatrices
theorem _root_.solution : ModularGroup.T ^ 4 ∈ eta6Group := by
  rw [mem_eta6Group, map_pow, eta6Mult_T_eq_I, I_pow_four]
end GlobalTheory.HeckeFamilyMatrices
