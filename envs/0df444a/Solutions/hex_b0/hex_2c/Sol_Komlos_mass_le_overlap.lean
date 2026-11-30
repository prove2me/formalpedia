-- Prove2me | solution 1 for Komlos.mass_le_overlap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:56:25.116349+00:00
-- url     : https://prove2.me/submissions/082e5752-e089-4dde-8d93-503b7b62c54e

module
public import Definitions.hex_c8.hex_f4.Def_Komlos_Translation
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Theorems.hex_84.hex_10.Thm_Komlos_mass_mono


set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}
namespace Komlos
theorem _root_.solution {P Q R : E →₀ ℝ} (hP : R ≤ P) (hQ : R ≤ Q) : mass R ≤ overlap P Q :=
  mass_mono (le_inf hP hQ)
end Komlos
