-- Prove2me | solution 2 for DiscreteTiling.TileSet.smul_subtype
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:16:51.838724+00:00
-- url     : https://prove2.me/submissions/593a428a-ed1c-4aad-951c-fd83f18a1663

module
public import Definitions.hex_e5.hex_57.Def_AM_Mathlib_Combinatorics_Tiling_Function_Disjoint
public import Definitions.hex_81.hex_cc.Def_AM_Mathlib_Combinatorics_Tiling_TileSetCard
public import Definitions.hex_99.hex_e4.Def_AM_Mathlib_Combinatorics_Tiling_Patch
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open DiscreteTiling
open Function
open scoped Cardinal Pointwise
variable {G X ιₚ ιₜ ιₜ' Eᵤ : Type*} [Group G] [MulAction G X] {ps : Protoset G X ιₚ}
universe u
variable {ιᵤ ιᵤ' : Type u} [EquivLike Eᵤ ιᵤ' ιᵤ]
open DiscreteTiling.TileSet
theorem solution (g : G) (t : TileSet ps ιₜ) (p : ιₜ → Prop) :
    g • (t.subtype p) = (g • t).subtype p := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
