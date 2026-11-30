-- Prove2me | solution 1 for P2M_CliqueRemoval_regularityReduced_edges_card_aux__08829fa9b514
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:29:10.733039+00:00
-- url     : https://prove2.me/submissions/30e7e85a-2d3b-4872-b361-462b7501a455

module
public import Mathlib
public import Definitions.hex_16.hex_50.Def_StabilityLib_CliqueCounting
public import Definitions.hex_cf.hex_86.Def_StabilityLib_CliqueRemoval
public import Theorems.hex_50.hex_9e.Thm_P2M_CliqueRemoval_unreduced_edges_subset__7cb865f3cd9d

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open CliqueRemoval
variable {α : Type*} [DecidableEq α] [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
  {P : Finpartition (univ : Finset α)}
namespace CliqueRemoval
theorem _root_.solution [Nonempty α] {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hηε : η ≤ ε / 8) (hP : P.IsEquipartition)
    (hPε : P.IsUniform G η) (hP' : 4 / ε ≤ #P.parts) :
    (#G.edgeFinset - #(G.regularityReduced P η (ε / 4)).edgeFinset : ℝ)
      < ε * (card α ^ 2 : ℕ) := by
  let A := (P.nonUniforms G η).biUnion fun (U, V) ↦ U ×ˢ V
  let B := P.parts.biUnion offDiag
  let C := (P.sparsePairs G (ε / 4)).biUnion fun (U, V) ↦ G.interedges U V
  suffices h : 2 * (#G.edgeFinset - #(G.regularityReduced P η (ε / 4)).edgeFinset : ℝ)
      < 2 * ε * (card α ^ 2 : ℕ) by linarith
  calc
    _ = (#((univ ×ˢ univ).filter fun (x, y) ↦
          G.Adj x y ∧ ¬(G.regularityReduced P η (ε / 4)).Adj x y) : ℝ) := by
      rw [univ_product_univ, mul_sub, filter_and_not, cast_card_sdiff]
      · norm_cast
        rw [two_mul_card_edgeFinset, two_mul_card_edgeFinset]
      · gcongr with xy _
        exact fun hxy ↦ regularityReduced_le hxy
    _ ≤ (#(A ∪ B ∪ C) : ℝ) := by
      exact_mod_cast card_le_card (unreduced_edges_subset' (G := G) (P := P) (η := η) (δ := ε / 4))
    _ ≤ #(A ∪ B) + #C := mod_cast (card_union_le _ _)
    _ ≤ #A + #B + #C := by gcongr; exact mod_cast card_union_le _ _
    _ < 4 * η * card α ^ 2 + _ + _ := by
      gcongr; exact hP.sum_nonUniforms_lt univ_nonempty hη hPε
    _ ≤ 4 * (ε / 8) * card α ^ 2 + ε / 2 * card α ^ 2 + 4 * (ε / 4) * card α ^ 2 := by
      gcongr
      · exact hP.card_biUnion_offDiag_le hε hP'
      · exact hP.card_interedges_sparsePairs_le (G := G) (ε := ε / 4) (by positivity)
    _ = 2 * ε * (card α ^ 2 : ℕ) := by push_cast; ring
end CliqueRemoval
