-- Prove2me | solution 1 for RamanujanNested.rollUp_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:57:49.199811+00:00
-- url     : https://prove2.me/submissions/0546156f-4068-49f7-a830-3600198938a5

module
public import Definitions.hex_20.hex_47.Def_RamanujanNested_Defs
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Theorems.hex_b8.hex_63.Thm_RamanujanNested_rStar_nonneg
public import Theorems.hex_ba.hex_d7.Thm_RamanujanNested_rStar_sq
public import Theorems.hex_bc.hex_36.Thm_RamanujanNested_rollUp_succ


set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {A T : ℝ} (hA : 0 ≤ A) (hT0 : 0 ≤ T) (hTA : T ≤ rStar A) :
    ∀ (d : ℕ) (a : ℕ → ℝ), (∀ k, a k ≤ A) →
      0 ≤ rollUp a T d ∧ rollUp a T d ≤ rStar A := by
  intro d
  induction d with
  | zero => intro a _; exact ⟨hT0, hTA⟩
  | succ n ih =>
    intro a ha_le
    have hshift_le : ∀ k, (fun k => a (k + 1)) k ≤ A := fun k => ha_le (k + 1)
    obtain ⟨hlo, hhi⟩ := ih (fun k => a (k + 1)) hshift_le
    have ha1_le : a 1 ≤ A := ha_le 1
    have hrStar_nonneg : 0 ≤ rStar A := rStar_nonneg hA
    set inner := rollUp (fun k => a (k + 1)) T n with hinner_def
    have hradicand_le : 1 + a 1 * inner ≤ (rStar A) ^ 2 := by
      have hmul : a 1 * inner ≤ A * rStar A :=
        mul_le_mul ha1_le hhi hlo hA
      have hsq := rStar_sq A
      linarith
    rw [rollUp_succ]
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    calc Real.sqrt (1 + a 1 * inner)
        ≤ Real.sqrt ((rStar A) ^ 2) := Real.sqrt_le_sqrt hradicand_le
      _ = rStar A := Real.sqrt_sq hrStar_nonneg
end RamanujanNested
