-- Prove2me | solution 1 for DomainMorphisms.narrowest_broader_idempotent
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T18:21:21.82816+00:00
-- url     : https://prove2.me/submissions/5e03ebe5-b4c3-4045-b976-5a5299929315

import Mathlib
import Definitions.hex_d1.hex_da.Def_DomainMorphisms_Defs
namespace DomainMorphisms
variable (S : Type) [CompleteBooleanAlgebra S]
theorem _root_.solution (D : ExperimentalDomain S) (m : S → S)
    (hm : NarrowestBroader S D D m) :
    ∀ s ∈ D.carrier, m (m s) = m s := by
  intro s hs
  have h1 := hm s hs
  have h2 := hm (m s) h1.1
  exact le_antisymm (h2.2.2 _ h1.1 le_rfl) h2.2.1
end DomainMorphisms
