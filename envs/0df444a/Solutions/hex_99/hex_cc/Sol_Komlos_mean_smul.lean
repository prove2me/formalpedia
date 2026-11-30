-- Prove2me | solution 1 for Komlos.mean_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:28:34.109183+00:00
-- url     : https://prove2.me/submissions/3620e4d9-c45f-42f9-bd6d-4d13c09fbf43

module
public import Mathlib
public import Definitions.hex_a6.hex_4b.Def_Komlos_Distribution

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}
namespace Komlos
theorem _root_.solution [AddCommGroup E] [Module ℝ E] (c : ℝ) (P : E →₀ ℝ) :
    mean (c • P) = c • mean P := by
  simp [mean, Finsupp.sum_smul_index', Finsupp.smul_sum, mul_smul]
end Komlos
