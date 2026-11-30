-- Prove2me | solution 1 for GlobalTheory.EZ.Ext.ev_awO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:32:06.738999+00:00
-- url     : https://prove2.me/submissions/0b0aa3c6-8f68-4499-afe2-bbb14f3e7e82

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_ab.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPairPowerSumValue
import Theorems.hex_2e.hex_20.Thm_GlobalTheory_EZ_ev_map_bop


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ
universe u v
noncomputable section
open GlobalTheory GlobalTheory.EZ GlobalTheory.EZ.Ext
variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
variable (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
open GlobalTheory.EtC
variable (R : Type) [CommRing R]
namespace GlobalTheory.EZ.Ext
theorem _root_.solution (X : SimplicialObject Spc) (n a : ℕ) (ha : a ≤ n) :
    (ev ((freeBi R).obj X)).map (awO n a (n - a)) = (free R).map (awP X n a (n - a)) := by
  rw [awO, if_pos (by omega), ev_map_bop, awP]
  exact ((free R).map_comp _ _).symm
end GlobalTheory.EZ.Ext
