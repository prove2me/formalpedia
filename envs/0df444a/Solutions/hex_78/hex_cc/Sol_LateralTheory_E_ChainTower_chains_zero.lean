-- Prove2me | solution 1 for LateralTheory.E.ChainTower.chains_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:09:24.52527+00:00
-- url     : https://prove2.me/submissions/8e9df955-9cfa-4b46-bf42-7b82455a62d6

import Definitions.hex_a7.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafLevelPf
import Definitions.hex_18.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_LeafRelPf
import Definitions.hex_a5.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_ChainTower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.E.LeafRelPf
open LateralTheory LateralTheory.E LateralTheory.E.ChainTower
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]
namespace LateralTheory.E.ChainTower
theorem _root_.solution (R : Type) [CommRing R] (U : Spc) (i : ℤ) (hi : 0 < i) : IsZero (((chains R).obj U).X i) := by
  change IsZero ((((chainsN R).obj U).extend ComplexShape.embeddingDownNat).X i)
  apply HomologicalComplex.isZero_extend_X
  intro j hj
  have : -(j : ℤ) = i := hj
  omega
end LateralTheory.E.ChainTower
