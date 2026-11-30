-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise627.strct_incl
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T00:46:17.717515+00:00
-- url     : https://prove2.me/submissions/c54b8dde-fd36-4c5a-a452-525adfcb9a59

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_1c.hex_af.Def_Scott1980_Neighborhood_Exercise627
import Theorems.hex_bb.hex_97.Thm_Scott1980_Neighborhood_ApproximableMap_ext
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise627
variable {D₀ D₁ : NeighborhoodSystem Str}
variable {h₀ : ∀ X, D₀.mem X → X.Nonempty} {h₁ : ∀ Y, D₁.mem Y → Y.Nonempty}
variable {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem solution (φ : (strictFun V₀ V₁).Element) : strct (incl φ) = φ := by
  unfold strct incl
  have h1 : toApproxMap (toFilter (toStrictMap φ).1) = (toStrictMap φ).1 :=
    (funSpaceEquiv V₀ V₁).apply_symm_apply (toStrictMap φ).1
  rw [h1]
  have h2 : strictify (toStrictMap φ).1 = toStrictMap φ := by
    apply Subtype.ext
    apply ApproximableMap.ext
    intro X Y
    constructor
    · intro h; exact h.1
    · intro h; exact ⟨h, fun hX => (toStrictMap φ).2 (hX ▸ h)⟩
  rw [h2]
  exact (strictFunEquiv V₀ V₁).symm_apply_apply φ
