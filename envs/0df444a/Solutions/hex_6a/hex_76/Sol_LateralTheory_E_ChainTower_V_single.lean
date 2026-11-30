-- Prove2me | solution 1 for LateralTheory.E.ChainTower.V_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:09:47.619196+00:00
-- url     : https://prove2.me/submissions/746ed5d1-a6b8-4f4f-989f-253f3ba72fec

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
theorem _root_.solution {A M : CochainComplex C ℤ} {s e : ℤ} (g : A.X s ⟶ M.X e) (n : ℤ) : V s (Cochain.single g n) :=
  fun _ _ _ hp => Cochain.single_v_eq_zero _ _ _ _ _ (by omega)
end LateralTheory.E.ChainTower
