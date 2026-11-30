-- Prove2me | solution 1 for MoserTardos.Inst.count_le_card_check
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T08:34:44.73174+00:00
-- url     : https://prove2.me/submissions/c4d6a3f5-9779-4461-86fb-089ddd012c4e

module
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main
public import Theorems.hex_3c.hex_96.Thm_MoserTardos_Inst_build_injective
public import Theorems.hex_55.hex_23.Thm_MoserTardos_Inst_check_build


set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
open Classical
namespace MoserTardos.Inst
theorem _root_.solution (a₀ : α) {t : ℕ} (T : ι × Fin t → α) (j : Fin n) :
    I.count (extend a₀ T) j t ≤
      (univ.filter fun τ : I.Tr (t + 1) j => I.Check a₀ τ T).card := by
  classical
  unfold count
  refine card_le_card_of_injOn (fun s => I.build (extend a₀ T) s t s j) ?_ ?_
  · intro s hs
    obtain ⟨hs, hl⟩ := mem_filter.1 hs
    exact mem_filter.2 ⟨mem_univ _, I.check_build a₀ T hl (mem_range.1 hs) (mem_range.1 hs).le⟩
  · intro s₁ h₁ s₂ h₂ h
    obtain ⟨r₁, l₁⟩ := mem_filter.1 (mem_coe.1 h₁)
    obtain ⟨r₂, l₂⟩ := mem_filter.1 (mem_coe.1 h₂)
    exact I.build_injective l₁ l₂ (mem_range.1 r₁).le (mem_range.1 r₂).le h
end MoserTardos.Inst
