-- Prove2me | solution 1 for GroundTheory.Global.CyclotomicSymbol.agreesOn_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:15:52.358741+00:00
-- url     : https://prove2.me/submissions/9c3b7ec1-7d82-4c50-a70a-5d3a41c12916

import Mathlib
import Definitions.hex_87.hex_11.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicCompositum
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_85.hex_5e.Def_GroundTheory_GlobalFields_CyclotomicCharacters_Degree
import Definitions.hex_33.hex_15.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalContinuous
import Definitions.hex_23.hex_d9.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicImage
import Theorems.hex_7d.hex_5b.Thm_GroundTheory_Global_RationalSymbol_coe_ideleSymbol_apply
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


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
open NumberField IntermediateField IdeleGroup
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.CyclotomicSymbol
open FiniteSubfield RationalSymbol _root_.GroundTheory.Global.Cyclotomic
namespace GroundTheory.Global.CyclotomicSymbol
theorem _root_.solution (m : ℕ+) (g : ℚ̄ ≃ₐ[ℚ] ℚ̄) (x : IdeleGroup ℚ) :
    AgreesOn m g (reciprocityMap (IdeleClassGroup.mk ℚ x)) ↔
      g.restrictNormal (rootsOfUnityField m) = ideleSymbol ℚ (rootsOfUnityField m) x := by
  constructor
  · intro h
    refine AlgEquiv.ext fun y ↦ Subtype.ext ?_
    rw [coe_ideleSymbol_apply]
    exact (AlgEquiv.restrictNormal_commutes g (rootsOfUnityField m) y).trans (h y y.2)
  · intro h z hz
    have h1 := AlgEquiv.restrictNormal_commutes g (rootsOfUnityField m) ⟨z, hz⟩
    rw [h] at h1
    exact h1.symm.trans (coe_ideleSymbol_apply m x ⟨z, hz⟩)
end GroundTheory.Global.CyclotomicSymbol
