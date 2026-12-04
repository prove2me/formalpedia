-- Prove2me | solution 1 for GlobalTheory.LevelType.IsLift.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:39:55.184301+00:00
-- url     : https://prove2.me/submissions/5eb30d07-8eb7-4a80-abdc-1eef593840b8

import Mathlib
import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTypeGroupBlockLift
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_30.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContractNeZero
import Definitions.hex_e3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsLiftOfMemKO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelType
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.SmGL.DepthZero ValuativeRel Matrix
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {p : ℕ}
  {n : Type} [Fintype n] [DecidableEq n]
variable [Fact p.Prime]
namespace GlobalTheory.LevelType
namespace IsLift
theorem _root_.solution (hp : resCard F = p) {g g' : GL n (ZMod p)} {h h' : GL n F} (H : IsLift g h) (H' : IsLift g' h') :
    IsLift (g * g') (h * h') := by
  obtain ⟨κ, hκ, hr⟩ := (isLift_iff hp g h).1 H
  obtain ⟨κ', hκ', hr'⟩ := (isLift_iff hp g' h').1 H'
  exact (isLift_iff hp _ _).2 ⟨κ * κ', by rw [map_mul, hκ, hκ'], by rw [map_mul, hr, hr']⟩
end IsLift
end GlobalTheory.LevelType
