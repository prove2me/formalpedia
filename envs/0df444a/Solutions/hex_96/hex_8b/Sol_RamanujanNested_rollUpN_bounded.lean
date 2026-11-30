-- Prove2me | solution 1 for RamanujanNested.rollUpN_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:54:49.521281+00:00
-- url     : https://prove2.me/submissions/e742489b-e80b-4bc4-a57f-9d4aa46eef1d

module
public import Definitions.hex_20.hex_47.Def_RamanujanNested_Defs
public import Mathlib
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Theorems.hex_f8.hex_be.Thm_RamanujanNested_rollUpN_succ

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {n : ℕ} {A r : ℝ} (hA : 0 ≤ A)
    (hceil : (1 + A * r) ^ (1 / (n : ℝ)) ≤ r) :
    ∀ (d : ℕ) (T : ℝ) (a : ℕ → ℝ), 0 ≤ T → T ≤ r → (∀ k, 0 ≤ a k) → (∀ k, a k ≤ A) →
      0 ≤ rollUpN n a T d ∧ rollUpN n a T d ≤ r := by
  intro d
  induction d with
  | zero => intro T _ hT0' hTr _ _; exact ⟨hT0', hTr⟩
  | succ m ih =>
    intro T a hT0' hTr ha_nonneg ha_le
    have hshift_nonneg : ∀ k, 0 ≤ (fun k => a (k + 1)) k := fun k => ha_nonneg (k + 1)
    have hshift_le : ∀ k, (fun k => a (k + 1)) k ≤ A := fun k => ha_le (k + 1)
    obtain ⟨hlo, hhi⟩ := ih T (fun k => a (k + 1)) hT0' hTr hshift_nonneg hshift_le
    have ha1_nonneg : 0 ≤ a 1 := ha_nonneg 1
    have ha1_le : a 1 ≤ A := ha_le 1
    set inner := rollUpN n (fun k => a (k + 1)) T m with hinner_def
    have hradicand_nonneg : 0 ≤ 1 + a 1 * inner :=
      add_nonneg zero_le_one (mul_nonneg ha1_nonneg hlo)
    have hradicand_le : 1 + a 1 * inner ≤ 1 + A * r := by
      have hmul : a 1 * inner ≤ A * r := mul_le_mul ha1_le hhi hlo hA
      linarith
    rw [rollUpN_succ]
    refine ⟨Real.rpow_nonneg hradicand_nonneg _, ?_⟩
    calc (1 + a 1 * inner) ^ (1 / (n : ℝ))
        ≤ (1 + A * r) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow hradicand_nonneg hradicand_le (by positivity)
      _ ≤ r := hceil
end RamanujanNested
