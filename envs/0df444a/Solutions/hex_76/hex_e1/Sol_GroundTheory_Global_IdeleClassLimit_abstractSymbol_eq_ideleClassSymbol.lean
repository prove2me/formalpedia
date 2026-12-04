-- Prove2me | solution 1 for GroundTheory.Global.IdeleClassLimit.abstractSymbol_eq_ideleClassSymbol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:06:22.595692+00:00
-- url     : https://prove2.me/submissions/3688359e-2ff2-4371-ad79-6b865d5f3e6a

import Mathlib
import Definitions.hex_b8.hex_f1.Def_GroundTheory_GlobalFields_GlobalReciprocity_InfKerDegreeLeOfLeSupZhatField
import Definitions.hex_85.hex_77.Def_GroundTheory_GlobalFields_GlobalReciprocity_Layers
import Theorems.hex_6a.hex_78.Thm_GroundTheory_Global_IdeleClassLimit_abstractSymbol_mk_of_le_sup_zhatField
import Theorems.hex_32.hex_b8.Thm_GroundTheory_Global_CyclotomicSymbol_ideleClassSymbol_mk
import Theorems.hex_14.hex_da.Thm_GroundTheory_Global_IdeleClassGroup_mk_surjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.CyclotomicSymbol.ideleClassSymbol_mk



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField GroundTheory.LocalField.Abstract IdeleGroup
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield RationalSymbol CyclotomicSymbol _root_.GroundTheory.Global.Cyclotomic ProfiniteInteger
variable (K L : FiniteSubfield) [hKL : Fact (K ≤ L)]
  [(L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal]
namespace GroundTheory.Global.IdeleClassLimit
theorem _root_.solution [IsMulCommutative (L.1 ≃ₐ[K.1] L.1)]
    (hL : L.1 ≤ K.1 ⊔ zhatField) :
    abstractSymbol K L = Abelianization.of.comp (ideleClassSymbol L.1
      (range_diagonal_le_ker_ideleSymbol_of_le_sup_zhatField K L hL)) := by
  refine MonoidHom.ext fun c ↦ ?_
  obtain ⟨x, rfl⟩ := IdeleClassGroup.mk_surjective K.1 c
  rw [MonoidHom.comp_apply, ideleClassSymbol_mk, abstractSymbol_mk_of_le_sup_zhatField K L hL]
end GroundTheory.Global.IdeleClassLimit
