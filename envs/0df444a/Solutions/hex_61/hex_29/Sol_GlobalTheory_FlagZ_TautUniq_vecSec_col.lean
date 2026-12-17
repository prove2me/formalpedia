-- Prove2me | solution 1 for GlobalTheory.FlagZ.TautUniq.vecSec_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:09:10.338561+00:00
-- url     : https://prove2.me/submissions/112ceed4-3b7e-43be-8618-c3a57c4a4316

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_7a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColSec
import Definitions.hex_35.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecSecCol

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
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.VB
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.TautUniq
variable {ι : Type} [Fintype ι] {N : ℕ}
namespace GlobalTheory.FlagZ.TautUniq
theorem _root_.solution {A : Type} [CommRing A] (y : Sp A ⟶ Sp ℤ) (g : Matrix (Fin N) (Fin N) A) (j : Fin N) :
    vecSec y (fun i => g i j) = Taut.colSec y g j := rfl
end GlobalTheory.FlagZ.TautUniq
