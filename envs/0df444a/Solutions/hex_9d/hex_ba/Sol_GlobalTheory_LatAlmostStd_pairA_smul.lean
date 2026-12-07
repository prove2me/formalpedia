-- Prove2me | solution 1 for GlobalTheory.LatAlmostStd.pairA_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T21:10:31.736105+00:00
-- url     : https://prove2.me/submissions/73564883-c4b3-4962-a496-5ce72ef313ce

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntSmulMemOfFg
import Definitions.hex_01.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeLocalEqIntegralAlmostAll

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair ValuativeRel NumberField Filter IsDedekindDomain
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LatAlmostStd
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.LatAlmostStd
theorem _root_.solution (c : F) (α : Af F) : pairA F 0 (c • α) = c • pairA F 0 α :=
  Prod.ext (smul_zero c).symm rfl
end GlobalTheory.LatAlmostStd
