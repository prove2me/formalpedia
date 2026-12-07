-- Prove2me | solution 2 for DedekindSubgroups.sum_pairs_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:46:10.370596+00:00
-- url     : https://prove2.me/submissions/25d7c8d7-97a2-4b9d-b273-a15030170c95

module
public import Mathlib
public import Definitions.hex_97.hex_cc.Def_DedekindSubgroups_Basic
set_option autoImplicit true
@[expose] public section
public section
open Finset
open DedekindSubgroups
theorem solution (g : ℕ → ℤ) (m : ℕ) :
    ∑ y ∈ range m, ∑ _x ∈ range y, g y = ∑ y ∈ range m, (y : ℤ) * g y := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
