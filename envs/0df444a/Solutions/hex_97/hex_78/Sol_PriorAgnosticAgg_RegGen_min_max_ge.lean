-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_min_max_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:03:15.04703+00:00
-- url     : https://prove2.me/submissions/eb374d7c-d4dd-4e99-b3e1-511302ab6bba

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_24.hex_86.Thm_PriorAgnosticAgg_RegGen_parity_ge
universe u
open PriorAgnosticAgg in
theorem solution :
    ((77 / 256 : ℝ) : EReal) ≤ RegGen.{u} (fun x₁ x₂ => min x₁ x₂) ∧
    ((77 / 256 : ℝ) : EReal) ≤ RegGen.{u} (fun x₁ x₂ => max x₁ x₂) := by
  have h0 := (RegGen_parity_ge.{u} (fun x₁ x₂ => min x₁ x₂) (5/12) (1/4) (1/12)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1
  have h1 := (RegGen_parity_ge.{u} (fun x₁ x₂ => max x₁ x₂) (1/12) (1/4) (5/12)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2
  constructor
  · convert h0 using 2; norm_num [min_def]
  · convert h1 using 2; norm_num [max_def]
