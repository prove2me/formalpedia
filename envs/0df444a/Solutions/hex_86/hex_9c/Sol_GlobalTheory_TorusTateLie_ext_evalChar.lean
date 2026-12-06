-- Prove2me | solution 1 for GlobalTheory.TorusTateLie.ext_evalChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:54:06.405595+00:00
-- url     : https://prove2.me/submissions/135ef33c-6254-4934-b3a3-4d1238c45e65

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIsPowGrpSplitTorus
import Definitions.hex_f6.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTorusLeLieSpan
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective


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
theorem _root_.solution (hi : Function.Injective (algebraMap O C)) {J : Type} (b : Module.Basis J ℤ X)
    {w w' : specO O O ⟶ splitTorus (Sp O) X} (h : ∀ j, evalChar C (b j) w = evalChar C (b j) w') : w = w' := by
  refine (splitTorusPointsEquiv (Sp O) X (specO O O)).injective ?_
  refine MonoidHom.toAdditiveRight.injective (AddMonoidHom.toIntLinearMap_injective (b.ext fun j => ?_))
  refine Units.ext ((Scheme.ΓSpecIso (CommRingCat.of O)).commRingCatIsoToRingEquiv.injective (hi ?_))
  exact congrArg Units.val (h j)
end GlobalTheory.TorusTateLie
