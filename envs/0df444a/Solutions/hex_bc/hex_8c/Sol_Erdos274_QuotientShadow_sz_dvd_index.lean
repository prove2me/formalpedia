-- Prove2me | solution 1 for Erdos274.QuotientShadow.sz_dvd_index
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:10:56.534201+00:00
-- url     : https://prove2.me/submissions/3223d70f-78a1-44f7-ae71-68fde2bbf99a

module
public import Definitions.hex_dc.hex_90.Def_Erdos274_ExactCovering_Pieces
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Index
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Theorems.hex_88.hex_7d.Thm_Erdos274_QuotientShadow_orbit_shK

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open MulAction Finset
open scoped Pointwise
universe u v
open Erdos274.QuotientShadow
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
variable [Fintype G] (C : Group.ExactCovering G ι) (F : Subgroup G)
variable [F.Normal]
namespace Erdos274.QuotientShadow
theorem _root_.solution (j : ι) : sz C F j ∣ F.index := by
  rw [sz, ← orbit_shK, ← index_stabilizer]
  exact (Subgroup.index_dvd_card _).trans (Subgroup.card_subgroup_dvd_card _)
end Erdos274.QuotientShadow
