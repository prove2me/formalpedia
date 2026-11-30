-- Prove2me | solution 1 for Scott1980.Neighborhood.osum_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:01:34.037707+00:00
-- url     : https://prove2.me/submissions/08b0c42f-f947-456c-b5b4-cf1ab147b09d

import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Definitions.hex_2a.hex_84.Def_Scott1980_Neighborhood_Exercise715

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*}
open Exercise510
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  (h₀ : ∀ X, V₀.mem X → X.Nonempty) (h₁ : ∀ Y, V₁.mem Y → Y.Nonempty)
namespace Scott1980.Neighborhood
theorem _root_.solution {W : Set (Option (α ⊕ β))} :
    (osum h₀ h₁).mem W ↔ W = sumMaster V₀ V₁ ∨
      (∃ X, V₀.mem X ∧ X ≠ V₀.master ∧ W = inj₀ X) ∨
      (∃ Y, V₁.mem Y ∧ Y ≠ V₁.master ∧ W = inj₁ Y) := Iff.rfl
end Scott1980.Neighborhood
