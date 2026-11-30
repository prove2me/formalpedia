-- Prove2me | solution 1 for GlobalTheory.LvT.KerLat.roundL_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:05:02.246927+00:00
-- url     : https://prove2.me/submissions/b0c20b74-40ab-4bd4-b85d-a23a5898aaf7

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_6d.hex_13.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_NablaLTwist
import Definitions.hex_a6.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimePowSmulMemValueLatticeErase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.KerLat
open MvPolynomial Formalism.GradedWeylDivisibility
open Formalism.BasicNotions
namespace GlobalTheory.LvT.KerLat
theorem _root_.solution (R : Type) [CommRing R] (n : ℕ) (lam : DomWeight n) (g : GL (Fin n) R) :
    (fun f => roundL R n lam g f) = roundAct R n lam g := rfl
end GlobalTheory.LvT.KerLat
