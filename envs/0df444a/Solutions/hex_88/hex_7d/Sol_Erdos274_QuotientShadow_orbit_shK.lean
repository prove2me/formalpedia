-- Prove2me | solution 1 for Erdos274.QuotientShadow.orbit_shK
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:09:51.851242+00:00
-- url     : https://prove2.me/submissions/67cbef71-c212-48ef-8e2d-4ae807da116a

module
public import Definitions.hex_dc.hex_90.Def_Erdos274_ExactCovering_Pieces
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Index
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Theorems.hex_a8.hex_08.Thm_Erdos274_QuotientShadow_mem_shadow_iff
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorMass_singleton
attribute [local simp] Erdos274.mass_empty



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
theorem _root_.solution (j : ι) :
    orbit (shK C F j) ((C.reps j : G) : G ⧸ F) = shadow C F j := by
  ext δ
  rw [MulAction.mem_orbit_iff, mem_shadow_iff]
  constructor
  · rintro ⟨⟨k, hk⟩, rfl⟩
    obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hk
    refine ⟨h, hh, ?_⟩
    rw [Subgroup.mk_smul, smul_eq_mul]
    simp [MulAut.conj_apply]
  · rintro ⟨h, hh, rfl⟩
    refine ⟨⟨_, (show _ ∈ shK C F j from Subgroup.mem_map.mpr ⟨h, hh, rfl⟩)⟩, ?_⟩
    rw [Subgroup.mk_smul, smul_eq_mul]
    simp [MulAut.conj_apply]
end Erdos274.QuotientShadow
