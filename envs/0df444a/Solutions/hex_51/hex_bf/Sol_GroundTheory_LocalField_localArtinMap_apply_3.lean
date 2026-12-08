-- Prove2me | solution 3 for GroundTheory.LocalField.localArtinMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:41:10.902227+00:00
-- url     : https://prove2.me/submissions/5d7da9ca-09ef-47a8-9ec8-5f496f8c8a95

import Mathlib
import Definitions.hex_56.hex_2b.Def_GroundTheory_LocalFields_MaximalAbelianExtension
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Definitions.hex_7c.hex_51.Def_GroundTheory_LocalFields_Existence
import Definitions.hex_4e.hex_94.Def_GroundTheory_LocalFields_LocalArtinMap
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
open Abstract ValuativeRel GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
theorem solution (x : Kˣ) :
    localArtinMap K Ω x = topologicalAbelianizationEquiv K Ω (localReciprocityLimit K Ω x) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold localArtinMap; try unfold topologicalAbelianizationEquiv; try unfold localReciprocityLimit; first | rfl | simp_all | ring | omega | grind | aesop)
