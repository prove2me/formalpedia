-- Prove2me | solution 1 for Research.not_eventualShellSixUnorderedBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T18:32:22.860656+00:00
-- url     : https://prove2.me/submissions/306b92c0-adb9-4cca-b498-e9ec1e395ff3

module
public import Definitions.hex_51.hex_0b.Def_Research_TriangularShells
public import Definitions.hex_a3.hex_00.Def_Research_GlobalShellSix
public import Theorems.hex_64.hex_20.Thm_Research_radiusSixOrdinaryOrderedPairs_eq
public import Theorems.hex_eb.hex_57.Thm_Research_obliqueBlocks_unordered_normalized_excess
public import Theorems.hex_d0.hex_b2.Thm_Research_obliqueBlocks_ordinaryOneSeparated

set_option autoImplicit true
@[expose] public section
public section
open Research
set_option maxRecDepth 100000
attribute [local instance] Research.prodLexLinearOrder
namespace Research
theorem _root_.solution :
    ¬ EventualShellSixUnorderedBound := by
  rintro ⟨N, hN⟩
  have hcard : N ≤
      Fintype.card (Fin (N + 1) × (Fin 365 × Fin 365)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith
  have hu := hN (Fin (N + 1) × (Fin 365 × Fin 365)) hcard
    (obliqueBlocks (N + 1)) (obliqueBlocks_ordinaryOneSeparated (N + 1))
  rw [radiusSixOrdinaryOrderedPairs_eq] at hu
  have hl := obliqueBlocks_unordered_normalized_excess (N + 1) (by omega)
  omega
end Research
