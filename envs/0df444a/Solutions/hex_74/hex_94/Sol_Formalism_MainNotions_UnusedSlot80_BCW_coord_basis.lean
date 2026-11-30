-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.BCW.coord_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:06:44.764546+00:00
-- url     : https://prove2.me/submissions/f98705a8-097d-4be5-a809-45b968ee63de

import Definitions.hex_f9.hex_be.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangeMapMemLattice
import Definitions.hex_e2.hex_00.Def_Formalism_SharpRestriction_LevelLetterCocycles_LengthRestrictNat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.BCW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {LL LL' O O' : Type} [Field LL] [Field LL'] [Algebra LL LL'] [CommRing O] [Algebra O LL]
  [CommRing O'] [Algebra O' LL'] [Algebra O O'] [Algebra O LL'] [IsScalarTower O O' LL']
  [IsScalarTower O LL LL'] {ι : Type} [Fintype ι]
namespace Formalism.MainNotions.UnusedSlot80.BCW
theorem _root_.solution (bL : Module.Basis ι LL LL') (i k : ι) :
    bL.coord k (bL i) = if i = k then 1 else 0 := by
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
end Formalism.MainNotions.UnusedSlot80.BCW
