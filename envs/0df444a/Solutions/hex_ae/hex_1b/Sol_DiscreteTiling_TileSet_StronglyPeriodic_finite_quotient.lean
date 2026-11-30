-- Prove2me | solution 1 for DiscreteTiling.TileSet.StronglyPeriodic.finite_quotient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T06:23:12.041811+00:00
-- url     : https://prove2.me/submissions/10014de7-154a-4504-9490-f0fa8aa7328d

module
public import Definitions.hex_71.hex_c7.Def_AM_Mathlib_Combinatorics_Tiling_Function_Tiling
public import Definitions.hex_45.hex_57.Def_AM_Mathlib_Combinatorics_Tiling_Isohedral
public import Mathlib.Algebra.Order.Group.Basic
public import Mathlib.LinearAlgebra.FreeModule.Int
public import Mathlib.GroupTheory.OrderOfElement
public import Definitions.hex_76.hex_eb.Def_AM_Mathlib_Combinatorics_Tiling_Periodic
public import Theorems.hex_a8.hex_b8.Thm_DiscreteTiling_TileSet_stronglyPeriodic_iff
public import Theorems.hex_06.hex_ad.Thm_DiscreteTiling_TileSetFunction_toVarTileSetFunction_apply
public import Theorems.hex_c1.hex_1e.Thm_DiscreteTiling_TileSetFunction_toVarTileSetFunction_const
public import Theorems.hex_c9.hex_27.Thm_DiscreteTiling_TileSetFunction_toVarTileSetFunction_toTileSetFunction
public import Theorems.hex_0c.hex_36.Thm_DiscreteTiling_TileSet_coeSet_sigma
public import Theorems.hex_4f.hex_cf.Thm_DiscreteTiling_TileSet_coeSet_sum
public import Theorems.hex_18.hex_71.Thm_DiscreteTiling_TileSet_coe_sigma
public import Theorems.hex_bf.hex_ec.Thm_DiscreteTiling_TileSet_coe_sum
public import Theorems.hex_81.hex_92.Thm_DiscreteTiling_TileSet_finiteDistinctIntersectionsOn_empty
public import Theorems.hex_b4.hex_b4.Thm_DiscreteTiling_TileSet_finiteDistinctIntersectionsOn_of_subsingleton
public import Theorems.hex_8a.hex_89.Thm_DiscreteTiling_TileSet_finiteDistinctIntersectionsOn_univ_iff
public import Theorems.hex_69.hex_00.Thm_DiscreteTiling_TileSet_isTilingOf_empty
public import Theorems.hex_f9.hex_be.Thm_DiscreteTiling_TileSet_mem_sum
public import Theorems.hex_78.hex_b8.Thm_DiscreteTiling_TileSet_quotientPlacedTileOfquotientTilePoint_apply_mk
public import Theorems.hex_74.hex_f0.Thm_DiscreteTiling_TileSet_quotientPointOfquotientTilePoint_apply_mk
public import Theorems.hex_00.hex_c7.Thm_DiscreteTiling_TileSet_smul_prod_one
public import Theorems.hex_31.hex_82.Thm_DiscreteTiling_TileSet_smul_prod_refl
public import Theorems.hex_cb.hex_36.Thm_DiscreteTiling_TileSet_symmetryGroup_of_isEmpty
public import Theorems.hex_47.hex_46.Thm_DiscreteTiling_TileSet_symmetryGroup_reindex
public import Theorems.hex_96.hex_c6.Thm_DiscreteTiling_TileSet_symmetryGroup_reindex_of_bijective
public import Theorems.hex_e9.hex_2a.Thm_DiscreteTiling_TileSet_unionEqUniv_reindex_iff_of_surjective
attribute [local simp] DiscreteTiling.TileSet.coeSet_sigma
attribute [local simp] DiscreteTiling.TileSet.coeSet_sum
attribute [local simp] DiscreteTiling.TileSet.coe_sigma
attribute [local simp] DiscreteTiling.TileSet.coe_sum
attribute [local simp] DiscreteTiling.TileSet.finiteDistinctIntersectionsOn_empty
attribute [local simp] DiscreteTiling.TileSet.finiteDistinctIntersectionsOn_of_subsingleton
attribute [local simp] DiscreteTiling.TileSet.finiteDistinctIntersectionsOn_univ_iff
attribute [local simp] DiscreteTiling.TileSet.isTilingOf_empty
attribute [local simp] DiscreteTiling.TileSet.mem_sum
attribute [local simp] DiscreteTiling.TileSet.quotientPlacedTileOfquotientTilePoint_apply_mk
attribute [local simp] DiscreteTiling.TileSet.quotientPointOfquotientTilePoint_apply_mk
attribute [local simp] DiscreteTiling.TileSet.smul_prod_one
attribute [local simp] DiscreteTiling.TileSet.smul_prod_refl
attribute [local simp] DiscreteTiling.TileSet.symmetryGroup_of_isEmpty
attribute [local simp] DiscreteTiling.TileSet.symmetryGroup_reindex
attribute [local simp] DiscreteTiling.TileSet.symmetryGroup_reindex_of_bijective
attribute [local simp] DiscreteTiling.TileSet.unionEqUniv_reindex_iff_of_surjective
attribute [local simp] DiscreteTiling.TileSetFunction.toVarTileSetFunction_apply
attribute [local simp] DiscreteTiling.TileSetFunction.toVarTileSetFunction_const
attribute [local simp] DiscreteTiling.TileSetFunction.toVarTileSetFunction_toTileSetFunction



set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open DiscreteTiling
open Function
open scoped Cardinal Nat Pointwise
variable {G X ιₚ ιₜ : Type*} [Group G] [MulAction G X] {ps : Protoset G X ιₚ}
open DiscreteTiling.TileSet
namespace DiscreteTiling.TileSet
namespace StronglyPeriodic
theorem _root_.solution {t : TileSet ps ιₜ} (h : t.StronglyPeriodic) :
    Finite <| MulAction.orbitRel.Quotient G X := by
  rw [stronglyPeriodic_iff, (MulAction.equivSubgroupOrbits X t.symmetryGroup).finite_iff] at h
  by_contra hi
  revert h
  rw [imp_false]
  rw [not_finite_iff_infinite] at hi ⊢
  suffices ∀ ω : MulAction.orbitRel.Quotient G X, Nonempty
      (MulAction.orbitRel.Quotient t.symmetryGroup (MulAction.orbitRel.Quotient.orbit ω)) by
    infer_instance
  intro ω
  rw [nonempty_quotient_iff]
  simpa using! ω.nonempty_orbit
end StronglyPeriodic
end DiscreteTiling.TileSet
