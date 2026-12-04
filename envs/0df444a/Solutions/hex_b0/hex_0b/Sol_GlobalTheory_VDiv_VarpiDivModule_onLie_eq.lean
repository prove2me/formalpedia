-- Prove2me | solution 1 for GlobalTheory.VDiv.VarpiDivModule.onLie_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:39:26.646214+00:00
-- url     : https://prove2.me/submissions/181f901e-761f-4467-89e4-2b392c4c3f98

import Mathlib
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
import Definitions.hex_6e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DieuUnifDiagNotSurjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Module Matrix
open GlobalTheory GlobalTheory.VDiv
variable (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] (S : Type) [CommRing S] [Algebra O S]
open GlobalTheory.VDiv.VarpiDivModule
variable {p O S}
namespace GlobalTheory.VDiv.VarpiDivModule
theorem _root_.solution (H : VarpiDivModule p O S) (a : O) :
    H.ι.onLie a = algebraMap O S a • LinearMap.id :=
  LinearMap.ext fun x => H.lie_smul a x
end GlobalTheory.VDiv.VarpiDivModule
