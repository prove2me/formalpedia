-- Prove2me | solution 1 for GreedyUniformity.mixedSpiderArmFlip_outer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:12:29.292367+00:00
-- url     : https://prove2.me/submissions/a39b7f0f-b09a-4d9f-86f0-d362fca9f697

module
public import Definitions.hex_dd.hex_bc.Def_GreedyUniformity_MixedSpiderBiasFormula
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Definitions.hex_10.hex_e2.Def_GreedyUniformity_MixedSpiderOrderCount

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {k l : ℕ}
namespace GreedyUniformity
theorem _root_.solution
    (D : Finset (Fin k)) (i : Fin k) :
    mixedSpiderArmFlip (l := l) D (outer i) =
      if i ∈ D then inner i else outer i := rfl
end GreedyUniformity
