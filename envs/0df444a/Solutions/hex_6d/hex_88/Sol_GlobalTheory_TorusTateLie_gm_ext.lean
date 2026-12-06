-- Prove2me | solution 1 for GlobalTheory.TorusTateLie.gm_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:57:03.924518+00:00
-- url     : https://prove2.me/submissions/20b5d45f-d7ea-4334-a622-bdfc82133b14

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIsPowGrpSplitTorus
import Definitions.hex_f6.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTorusLeLieSpan
import Theorems.hex_6c.hex_7b.Thm_GlobalTheory_TorusTateLie_evalChar_gm
import Theorems.hex_1d.hex_77.Thm_GlobalTheory_GmPoints_unitOf_bijective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ChTor GlobalTheory.HTLat GlobalTheory.KernelNoTorsion GlobalTheory.HodgeTateTest GlobalTheory.PDiv GlobalTheory.SplitTorusPow
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorusTateLie
variable (C : Type) [Field C] {O : Type} [CommRing O] [Algebra O C] {X : Type} [AddCommGroup X]
namespace GlobalTheory.TorusTateLie
theorem _root_.solution (hi : Function.Injective (algebraMap O C)) {w w' : specO O O ⟶ GmO O}
    (h : evalChar C (ULift.up (1 : ℤ)) w = evalChar C (ULift.up (1 : ℤ)) w') : w = w' :=
  GmPoints.unitOf_bijective.1 (Units.ext (hi (by rw [← evalChar_gm, ← evalChar_gm, h])))
end GlobalTheory.TorusTateLie
