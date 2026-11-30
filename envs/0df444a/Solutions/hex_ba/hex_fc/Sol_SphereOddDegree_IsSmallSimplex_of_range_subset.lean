-- Prove2me | solution 1 for SphereOddDegree.IsSmallSimplex.of_range_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:05:15.520107+00:00
-- url     : https://prove2.me/submissions/d7134763-9a2c-479b-802a-e34d1cc1e025

import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
import Definitions.hex_b5.hex_c7.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallSimplices

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
namespace SphereOddDegree
namespace IsSmallSimplex
theorem _root_.solution {X : TopCat.{0}} {𝒰 : OpenCoverData X}
    {m n : ℕ} {σ : singularSimplices X n} {τ : singularSimplices X m}
    (hσ : IsSmallSimplex 𝒰 σ)
    (h : Set.range (mvSimplexMap τ) ⊆ Set.range (mvSimplexMap σ)) :
    IsSmallSimplex 𝒰 τ := by
  obtain ⟨U, hU, hsub⟩ := hσ
  exact ⟨U, hU, h.trans hsub⟩
end IsSmallSimplex
end SphereOddDegree
