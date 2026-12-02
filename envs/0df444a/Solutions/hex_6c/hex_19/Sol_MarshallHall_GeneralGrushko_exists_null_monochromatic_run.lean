-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.exists_null_monochromatic_run
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:23:03.530168+00:00
-- url     : https://prove2.me/submissions/575dac3d-4bb1-48fe-85a8-a93f3b3c3c51

import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Mathlib.Data.List.SplitBy
import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Theorems.hex_c8.hex_2e.Thm_MarshallHall_GeneralGrushko_binaryRuns_ne_nil
import Theorems.hex_b3.hex_75.Thm_MarshallHall_GeneralGrushko_binaryRuns_isChain
import Theorems.hex_14.hex_29.Thm_MarshallHall_GeneralGrushko_exists_null_binary_run

set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution (u : List (Sum G H))
    (hu : u ≠ []) (hprod : factorWordProd (G := G) (H := H) u = 1) :
    ∃ v ∈ binaryRuns (G := G) (H := H) u, v ≠ [] ∧
      v.IsChain (fun a b => binarySumIndex (G := G) (H := H) a =
        binarySumIndex (G := G) (H := H) b) ∧
      factorWordProd (G := G) (H := H) v = 1 := by
  obtain ⟨v, hv, hvprod⟩ := exists_null_binary_run (G := G) (H := H) u hu hprod
  refine ⟨v, hv, binaryRuns_ne_nil hv, binaryRuns_isChain hv, hvprod⟩
end MarshallHall.GeneralGrushko
