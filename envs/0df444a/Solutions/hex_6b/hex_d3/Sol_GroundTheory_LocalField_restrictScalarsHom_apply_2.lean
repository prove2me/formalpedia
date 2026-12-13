-- Prove2me | solution 2 for GroundTheory.LocalField.restrictScalarsHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:33.275816+00:00
-- url     : https://prove2.me/submissions/79d3774e-e3ab-42b5-9f2a-e5c1c6de3024

import Mathlib
import Definitions.hex_d9.hex_c5.Def_GroundTheory_LocalFields_LocalArtinUniqueness
import Definitions.hex_94.hex_b1.Def_GroundTheory_LocalFields_LocalReciprocityLimitAbstract
import Definitions.hex_d8.hex_f3.Def_GroundTheory_LocalFields_LocalArtinBaseChange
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
open Abstract ValuativeRel
variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (E : IntermediateField K Ω)
theorem solution (σ : Ω ≃ₐ[E] Ω) (x : Ω) : restrictScalarsHom E σ x = σ x := by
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
  | (try unfold restrictScalarsHom; first | rfl | simp_all | ring | omega | grind | aesop)
