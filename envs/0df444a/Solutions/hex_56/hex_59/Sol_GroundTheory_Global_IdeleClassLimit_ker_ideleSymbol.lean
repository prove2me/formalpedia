-- Prove2me | solution 1 for GroundTheory.Global.IdeleClassLimit.ker_ideleSymbol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:13:43.613836+00:00
-- url     : https://prove2.me/submissions/5ca1217b-e401-4196-8d96-7af41b150dc8

import Mathlib
import Definitions.hex_5d.hex_1b.Def_GroundTheory_GlobalFields_GlobalReciprocity_FinitePlaces
import Definitions.hex_b4.hex_58.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlaces
import Definitions.hex_99.hex_2c.Def_GroundTheory_GlobalFields_NormResidueSymbol_Surjective
import Definitions.hex_82.hex_b3.Def_GroundTheory_GlobalFields_Adele_IdeleBasis
import Definitions.hex_b6.hex_4a.Def_GroundTheory_GlobalFields_GlobalReciprocity_RangeDiagonalLeKerIdeleSymbol
import Theorems.hex_fb.hex_a1.Thm_GroundTheory_Global_CyclotomicSymbol_range_diagonal_le_ker_ideleSymbol
import Theorems.hex_e0.hex_15.Thm_GroundTheory_Global_IdeleClassGroup_ker_mk
import Theorems.hex_14.hex_da.Thm_GroundTheory_Global_IdeleClassGroup_mk_surjective
import Theorems.hex_08.hex_9b.Thm_GroundTheory_Global_range_ideleNorm_le_ker_ideleSymbol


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
open IsDedekindDomain NumberField IntermediateField IdeleGroup Filter Topology
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield
variable (K L : FiniteSubfield) [hKL : Fact (K ≤ L)]
  [(L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal] [IsMulCommutative (L.1 ≃ₐ[K.1] L.1)]
namespace GroundTheory.Global.IdeleClassLimit
theorem _root_.solution :
    (ideleSymbol K.1 L.1).ker = (diagonal K.1).range ⊔ (ideleNorm K.1 L.1).range := by
  refine le_antisymm (fun x hx ↦ ?_)
    (sup_le (range_diagonal_le_ker_ideleSymbol K L) (range_ideleNorm_le_ker_ideleSymbol L.1))
  have hc : IdeleClassGroup.mk K.1 x ∈ (classSymbol K L).ker := hx
  rw [ker_classSymbol] at hc
  obtain ⟨c, hc⟩ := hc
  obtain ⟨y, rfl⟩ := IdeleClassGroup.mk_surjective L.1 c
  have hy : IdeleClassGroup.mk K.1 (ideleNorm K.1 L.1 y) = IdeleClassGroup.mk K.1 x := hc
  have hd : (ideleNorm K.1 L.1 y)⁻¹ * x ∈ (diagonal K.1).range := by
    rw [← IdeleClassGroup.ker_mk, MonoidHom.mem_ker, map_mul, map_inv, hy, inv_mul_cancel]
  have hx : x = ideleNorm K.1 L.1 y * ((ideleNorm K.1 L.1 y)⁻¹ * x) := by
    rw [mul_inv_cancel_left]
  rw [hx]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_right ⟨y, rfl⟩) (Subgroup.mem_sup_left hd)
end GroundTheory.Global.IdeleClassLimit
