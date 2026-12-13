-- Prove2me | solution 2 for GroundTheory.Global.FiniteSubfield.coe_openSubgroup
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:34.740652+00:00
-- url     : https://prove2.me/submissions/f1b8e854-89c3-4e2c-8f7d-3edd9e87f7b1

import Mathlib
import Definitions.hex_72.hex_6b.Def_GroundTheory_GlobalFields_IdeleClassGroup_Theory
import Definitions.hex_08.hex_97.Def_GroundTheory_GlobalFields_NormResidueSymbol_Cyclotomic
import Definitions.hex_ff.hex_27.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Isomorphism
import Definitions.hex_b8.hex_f1.Def_GroundTheory_GlobalFields_GlobalReciprocity_InfKerDegreeLeOfLeSupZhatField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField GroundTheory.LocalField.Abstract
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.FiniteSubfield
theorem solution (F : FiniteSubfield) :
    (F.openSubgroup : Subgroup (ℚ̄ ≃ₐ[ℚ] ℚ̄)) = F.1.fixingSubgroup := by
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
  | (try unfold Subgroup; try unfold fixingSubgroup; first | rfl | simp_all | ring | omega | grind | aesop)
