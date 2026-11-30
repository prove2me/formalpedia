-- Prove2me | solution 1 for ShannonColouring.triangle_colourable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T17:02:21.728722+00:00
-- url     : https://prove2.me/submissions/f50372f4-399d-491a-abf2-7371d0b2295c

module
public import Definitions.hex_b9.hex_ac.Def_ShannonColouring_Shannon
public import Definitions.hex_85.hex_93.Def_ShannonColouring_Sharp
public import Definitions.hex_4a.hex_af.Def_ShannonColouring_Sanity
public import Theorems.hex_89.hex_68.Thm_ShannonColouring_triangle_loopless
public import Theorems.hex_da.hex_66.Thm_ShannonColouring_triangle_degree_le
public import Theorems.hex_a2.hex_a8.Thm_ShannonColouring_shannon


set_option autoImplicit true
@[expose] public section
public section
open ShannonColouring
namespace ShannonColouring
theorem _root_.solution : ∃ c : Fin 3 → Fin 3, IsProperEdgeColouring triangle c :=
  shannon triangle triangle_loopless 2 triangle_degree_le
end ShannonColouring
