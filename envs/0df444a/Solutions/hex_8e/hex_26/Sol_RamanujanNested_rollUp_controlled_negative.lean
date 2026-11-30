-- Prove2me | solution 1 for RamanujanNested.rollUp_controlled_negative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:59:32.492048+00:00
-- url     : https://prove2.me/submissions/15f4edf6-9852-434d-acc5-9e27b78482e4

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_8c.hex_dc.Def_RamanujanNested_ControlledNegative
public import Theorems.hex_e8.hex_c9.Thm_RamanujanNested_rollUp_radicand_nonneg
public import Theorems.hex_bc.hex_c0.Thm_RamanujanNested_rollUp_bounded


set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {A Aneg T : ℝ} (hA : 0 ≤ A) (hAneg : 0 ≤ Aneg)
    (hbound : Aneg ≤ 1 / rStar A) (hT0 : 0 ≤ T) (hTA : T ≤ rStar A) :
    ∀ (d : ℕ) (a : ℕ → ℝ), (∀ k, -Aneg ≤ a k) → (∀ k, a k ≤ A) →
      (0 ≤ rollUp a T d ∧ rollUp a T d ≤ rStar A) ∧
      (0 ≤ 1 + a 1 * rollUp (fun k => a (k + 1)) T d) := by
  intro d a ha_lo ha_hi
  refine ⟨rollUp_bounded hA hT0 hTA d a ha_hi,
    rollUp_radicand_nonneg hA hAneg hbound hT0 hTA d a ha_lo ha_hi⟩
end RamanujanNested
