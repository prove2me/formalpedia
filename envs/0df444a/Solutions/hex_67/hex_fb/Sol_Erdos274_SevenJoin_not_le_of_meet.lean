-- Prove2me | solution 1 for Erdos274.SevenJoin.not_le_of_meet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:22:08.830774+00:00
-- url     : https://prove2.me/submissions/8117de86-452c-467a-bafc-2c37e43fd47d

module
public import Definitions.hex_dc.hex_90.Def_Erdos274_ExactCovering_Pieces
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Index
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Theorems.hex_a8.hex_08.Thm_Erdos274_QuotientShadow_mem_shadow_iff
public import Theorems.hex_c1.hex_f8.Thm_Erdos274_NormaliserSlice_eq_of_mem_cell
public import Theorems.hex_ac.hex_fa.Thm_Erdos274_NormaliserSlice_mul_mem_cell


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open MulAction Finset
open scoped Pointwise
universe u v
open Erdos274.SevenJoin
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
variable (C : Group.ExactCovering G κ) (F : Subgroup G)
namespace Erdos274.SevenJoin
theorem _root_.solution {j k : κ} (hj : ¬ F ≤ C.parts j) {δ : G ⧸ F}
    (hδj : δ ∈ QuotientShadow.shadow C F j)
    (hδk : δ ∈ QuotientShadow.shadow C F k) : ¬ F ≤ C.parts k := by
  intro hle
  obtain ⟨h, hh, hδ⟩ := (QuotientShadow.mem_shadow_iff C F).mp hδj
  obtain ⟨h', hh', hδ'⟩ := (QuotientShadow.mem_shadow_iff C F).mp hδk
  have hq : (C.reps k * h')⁻¹ * (C.reps j * h) ∈ F :=
    QuotientGroup.eq.mp (hδ'.trans hδ.symm)
  have hx : C.reps j * h ∈ C.reps k • (C.parts k : Set G) := by
    have := NormaliserSlice.mul_mem_cell C
      (show C.reps k * h' ∈ C.reps k • (C.parts k : Set G) from
        Set.smul_mem_smul_set hh') (hle hq)
    have e : C.reps k * h' * ((C.reps k * h')⁻¹ * (C.reps j * h)) =
        C.reps j * h := by group
    rwa [e] at this
  have hjc : C.reps j * h ∈ C.reps j • (C.parts j : Set G) :=
    Set.smul_mem_smul_set hh
  have hjk := NormaliserSlice.eq_of_mem_cell C hjc hx
  exact hj (by rw [hjk]; exact hle)
end Erdos274.SevenJoin
