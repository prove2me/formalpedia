-- Prove2me | solution 1 for Erdos274.Chamber.relIndex_eq_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:29:21.943304+00:00
-- url     : https://prove2.me/submissions/b46d9675-37b8-4cf2-b648-a9eeea1a8365

module
public import Definitions.hex_36.hex_4d.Def_Erdos274_KnownCases_Solvable_SevenJoin
public import Definitions.hex_26.hex_4f.Def_Erdos274_KnownCases_Solvable_HallRestriction
public import Definitions.hex_0e.hex_29.Def_Erdos274_KnownCases_Solvable_Chamber

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Chamber
open QuotientShadow SevenJoin
open scoped Pointwise
universe u v
variable {G : Type u} [Group G] [Finite G]
namespace Erdos274.Chamber
theorem _root_.solution {Y₁ Y₂ F : Subgroup G} (h₁ : Y₁ ≤ F) (h₂ : Y₂ ≤ F)
    (hcop : Nat.Coprime (Y₁.relIndex F) (Y₂.relIndex F)) :
    Y₂.relIndex Y₁ = Y₂.relIndex F := by
  have hA : Y₂.relIndex Y₁ * Y₁.relIndex F = (Y₂ ⊓ Y₁).relIndex F := by
    rw [← Subgroup.inf_relIndex_right Y₂ Y₁,
      Subgroup.relIndex_mul_relIndex (Y₂ ⊓ Y₁) Y₁ F inf_le_right h₁]
  have hB : Y₁.relIndex Y₂ * Y₂.relIndex F = (Y₂ ⊓ Y₁).relIndex F := by
    rw [inf_comm, ← Subgroup.inf_relIndex_right Y₁ Y₂,
      Subgroup.relIndex_mul_relIndex (Y₁ ⊓ Y₂) Y₂ F inf_le_right h₂]
  have hdvd : Y₂.relIndex F ∣ Y₂.relIndex Y₁ := by
    have h : Y₂.relIndex F ∣ Y₂.relIndex Y₁ * Y₁.relIndex F := hA ▸ Dvd.intro_left _ hB
    exact hcop.symm.dvd_of_dvd_mul_right h
  have hle : Y₂.relIndex Y₁ ≤ Y₂.relIndex F :=
    Subgroup.relIndex_le_of_le_right h₁ (Y₂.subgroupOf F).index_ne_zero_of_finite
  have hpos : 0 < Y₂.relIndex Y₁ := Nat.pos_of_ne_zero (Y₂.subgroupOf Y₁).index_ne_zero_of_finite
  exact le_antisymm hle (Nat.le_of_dvd hpos hdvd)
end Erdos274.Chamber
