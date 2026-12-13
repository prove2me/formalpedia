-- Prove2me | solution 2 for GroundTheory.Global.restrictScalarsHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:33.534181+00:00
-- url     : https://prove2.me/submissions/082aebbc-5c4f-4977-8168-c1ec04dad020

import Mathlib
import Definitions.hex_99.hex_21.Def_GroundTheory_GlobalFields_NormResidueSymbol_FunctorialFinite
import Definitions.hex_c9.hex_26.Def_GroundTheory_GlobalFields_NormResidueSymbol_FunctorialInfinite
import Definitions.hex_aa.hex_d7.Def_GroundTheory_GlobalFields_NormResidueSymbol_Functorial
import Theorems.hex_6b.hex_d3.Thm_GroundTheory_LocalField_restrictScalarsHom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.restrictScalarsHom_apply


set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField AdeleBaseChange IdeleGroup
noncomputable section
variable {K K' L L' : Type*} [Field K] [NumberField K] [Field K'] [NumberField K'] [Field L]
  [NumberField L] [Field L'] [NumberField L'] [Algebra K K'] [Algebra K L] [Algebra K L']
  [Algebra K' L'] [Algebra L L'] [IsScalarTower K K' L'] [IsScalarTower K L L']
omit [NumberField K] [NumberField K'] [NumberField L']
theorem solution (σ : L' ≃ₐ[K'] L') : restrictScalarsHom K σ = σ.restrictScalars K := by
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
  | (try unfold restrictScalarsHom; try unfold restrictScalars; first | rfl | simp_all | ring | omega | grind | aesop)
