-- Prove2me | solution 2 for GroundTheory.LocalField.coe_integerEquivOfVle
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:32.890254+00:00
-- url     : https://prove2.me/submissions/3088e75d-fb6a-48dc-9966-66f92ca0ce12

import Mathlib
import Definitions.hex_d9.hex_c5.Def_GroundTheory_LocalFields_LocalArtinUniqueness
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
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
open ValuativeRel
variable {K K' : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
  (e : K ≃+* K') (he : ∀ x y : K, e x ≤ᵥ e y ↔ x ≤ᵥ y)
omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [TopologicalSpace K']
  [IsNonarchimedeanLocalField K']
theorem solution (x : 𝒪[K]) : (integerEquivOfVle e he x : K') = e x := by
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
