-- Prove2me | solution 1 for DensityHalesJewett.density_hales_jewett_fin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:11:35.181149+00:00
-- url     : https://prove2.me/submissions/2e34abe0-ef28-4fb0-901b-1cbd66b3f6a2

module
public import Definitions.hex_6a.hex_37.Def_DensityHalesJewett_DensityIncrement
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.LinearCombination
public import Definitions.hex_ae.hex_0b.Def_DensityHalesJewett_Main
public import Theorems.hex_64.hex_41.Thm_DensityHalesJewett_dhj_two
public import Theorems.hex_77.hex_83.Thm_DensityHalesJewett_exists_density_increment_steps
public import Theorems.hex_d9.hex_f5.Thm_DensityHalesJewett_exists_density_increment_schedule
public import Theorems.hex_44.hex_ae.Thm_DensityHalesJewett_line_or_iterated_density_le_one

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open DensityHalesJewett
namespace DensityHalesJewett
theorem _root_.solution (k : ℕ) (hk : 2 ≤ k) : HasDensityHJ k := by
  induction k, hk using Nat.le_induction with
  | base => exact dhj_two
  | succ k hk hDHJ =>
      intro δ hδ
      obtain ⟨R, hR⟩ := exists_density_increment_steps hk hδ
      obtain ⟨d, _, hd, hstep⟩ := exists_density_increment_schedule k R δ
      refine ⟨d 0, ?_⟩
      intro n hn A hA
      refine (line_or_iterated_density_le_one hk hDHJ hδ d hd hstep hn A ?_).resolve_right ?_
      · exact Subspace.density_le_of_card_le (Nat.zero_lt_succ k) δ A hA
      · exact not_le_of_gt hR
end DensityHalesJewett
