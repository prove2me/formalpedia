-- Prove2me | solution 1 for Komlos.overlap_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:41:04.197251+00:00
-- url     : https://prove2.me/submissions/b4a399db-ad97-4d66-8e1d-e96b7795e68d

module
public import Definitions.hex_c8.hex_f4.Def_Komlos_Translation
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Theorems.hex_be.hex_b5.Thm_Komlos_mass_eq_sum
public import Theorems.hex_22.hex_c2.Thm_Komlos_support_inf_subset


set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}
namespace Komlos
theorem _root_.solution {P Q : E →₀ ℝ} {s : Finset E} (hP : P.support ⊆ s) (hQ : Q.support ⊆ s) :
    overlap P Q = ∑ x ∈ s, min (P x) (Q x) := by
  rw [overlap, mass_eq_sum (support_inf_subset hP hQ)]
  congr
end Komlos
