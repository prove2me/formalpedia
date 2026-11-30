-- Prove2me | solution 1 for DiscreteTiling.TileSet.mem_sigma
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T05:54:59.76948+00:00
-- url     : https://prove2.me/submissions/f7e5137e-d204-41d7-8cf6-45d859cdb2d1

module
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Combinatorics.Tiling.Tile
public import Mathlib.GroupTheory.GroupAction.Basic
public import Definitions.hex_cb.hex_9c.Def_AM_Mathlib_Combinatorics_Tiling_TileSet
public import Theorems.hex_00.hex_c7.Thm_DiscreteTiling_TileSet_smul_prod_one
public import Theorems.hex_31.hex_82.Thm_DiscreteTiling_TileSet_smul_prod_refl
public import Theorems.hex_cb.hex_36.Thm_DiscreteTiling_TileSet_symmetryGroup_of_isEmpty
public import Theorems.hex_47.hex_46.Thm_DiscreteTiling_TileSet_symmetryGroup_reindex
public import Theorems.hex_96.hex_c6.Thm_DiscreteTiling_TileSet_symmetryGroup_reindex_of_bijective
public import Theorems.hex_bf.hex_ec.Thm_DiscreteTiling_TileSet_coe_sum
public import Theorems.hex_4f.hex_cf.Thm_DiscreteTiling_TileSet_coeSet_sum
public import Theorems.hex_f9.hex_be.Thm_DiscreteTiling_TileSet_mem_sum
public import Theorems.hex_18.hex_71.Thm_DiscreteTiling_TileSet_coe_sigma
public import Theorems.hex_0c.hex_36.Thm_DiscreteTiling_TileSet_coeSet_sigma
attribute [local simp] DiscreteTiling.TileSet.smul_prod_one
attribute [local simp] DiscreteTiling.TileSet.smul_prod_refl
attribute [local simp] DiscreteTiling.TileSet.symmetryGroup_of_isEmpty
attribute [local simp] DiscreteTiling.TileSet.symmetryGroup_reindex
attribute [local simp] DiscreteTiling.TileSet.symmetryGroup_reindex_of_bijective
attribute [local simp] DiscreteTiling.TileSet.coe_sum
attribute [local simp] DiscreteTiling.TileSet.coeSet_sum
attribute [local simp] DiscreteTiling.TileSet.mem_sum
attribute [local simp] DiscreteTiling.TileSet.coe_sigma
attribute [local simp] DiscreteTiling.TileSet.coeSet_sigma

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open DiscreteTiling
open Function
open scoped Pointwise
variable {G X ιₚ : Type*} [Group G] [MulAction G X]
variable {ps : Protoset G X ιₚ} {ι ιₜ ιₜ' ιₜ'' ιₜ''' E E' F : Type*} {ιₜι ιₜ'ι : ι → Type*}
variable [EquivLike E ιₜ' ιₜ] [EquivLike E' ιₜ'' ιₜ'] [FunLike F ιₜ' ιₜ] [EmbeddingLike F ιₜ' ιₜ]
open DiscreteTiling.TileSet
attribute [coe] tiles
namespace DiscreteTiling.TileSet
theorem _root_.solution {pt : PlacedTile ps} {t : (i : ι) → TileSet ps (ιₜι i)} :
    pt ∈ TileSet.sigma t ↔ ∃ i, pt ∈ t i := by
  simp [← mem_coeSet]
end DiscreteTiling.TileSet
