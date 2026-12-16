-- Prove2me | solution 1 for DomainMorphisms.narrowest_broader_monotone
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T18:21:15.018193+00:00
-- url     : https://prove2.me/submissions/a91c1b96-54de-4e79-84af-1b77e3c4a234

import Mathlib
import Definitions.hex_d1.hex_da.Def_DomainMorphisms_Defs
namespace DomainMorphisms
variable (S : Type) [CompleteBooleanAlgebra S]
theorem _root_.solution (DX DY : ExperimentalDomain S) (m : S → S)
    (hm : NarrowestBroader S DX DY m) :
    ∀ sX ∈ DX.carrier, ∀ sX' ∈ DX.carrier, sX ≤ sX' → m sX ≤ m sX' := by
  intro sX hX sX' hX' h
  obtain ⟨_, _, h3⟩ := hm sX hX
  obtain ⟨h1, h2, _⟩ := hm sX' hX'
  exact h3 _ h1 (h.trans h2)
end DomainMorphisms
